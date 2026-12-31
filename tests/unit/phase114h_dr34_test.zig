//! Phase 11.4h (`DR-34` `ADR-34A` & `ADR-34B`) Language, 4-Tier Parity, LSP & Regression Verification Suite
//!
//! Exercises all Phase 11.4h surface-grammar, type-system, `corex check --fix`, `corex fmt`,
//! 4-tier `--diff-backends` (`Pre-Opt MirVm`, `Post-Opt MirVm`, `--ofmt=c`, `LLVM`), `CompilerDb`
//! `.cxi` & `lowerDefHir` Early Cutoff, and `corex lsp` deliverables:
//! - `ADR-34A` compact `@attr(key=val)` and `foo(pos, key=val, loc=)` postfix punning (including
//!   `f"{compute(loc=)=:#010x}"`, nested `f#"…"#`, `SW-035` `(x: u32 := 7)` non-collision, `ADR-22B`
//!   MVS `E0420`/`E0422`/`E0401` pun visibility without false `W0202`, `E0223`/`E0265`/`E0266` 1-pass autofixes,
//!   truncated `foo(k=y :=` guard, and `W0202` `k=k` -> `k=` / `{ f: f }` -> `{ f }` folding vs. `fmt` on-save),
//! - `ADR-34B` `[T; _]`, `[[T; _]; _]`, `@soa [T; _]`, `&[u8; _] = b"…"`, `[u8; _] = b"…".*`,
//!   `[_; N] = [0_u8; _]`, generic default parameters `[T?; 4] = [.None; _]` & `&[T?; 4] = &[.None; _]`,
//!   `[TrackTag?; 4] = [.None; _]`, `[String?; 4] = [.None; _]`, single-lane `let [val; 1]` / `let [val; _]`,
//!   and `[pat; N]` / `[pat; _]` (including `N == 128 > 64` 4-block MIR loop + Maranget exhaustiveness),
//!   plus negative `E0267`, `E0444` Signature Firewall, `E0460`, `E0458`, `E0401` ragged/`.*`, `E0304`, and
//!   `.cxi` / `lowerDefHir` Early-Cutoff invalidation,
//! - Multi-module cold-open trait CodeLens, $O(1)$ linear-array MIR drop loops, `[DropTracker; 0]` single-drop,
//!   `@deprecated` / `W0413` / `W0201` punned autofixes, and ranged `textDocument/didChange` LSP resilience.
//!
//! All disk and LSP workspace fixtures execute inside isolated `.zig-cache/tmp/phase114h_*` directories.

const std = @import("std");
const corex = @import("corex");

const check_audit = corex.check_audit;
const diagnostic = corex.diagnostic;
const diff_oracle = corex.diff_oracle;
const fmt_engine = corex.fmt_engine;
const lsp_server = corex.lsp_server;
const parser = corex.parser;
const type_system = corex.type_system;
const upgrade_engine = corex.upgrade_engine;
const AstArena = corex.AstArena;
const CompilerDb = corex.CompilerDb;
const DefId = corex.DefId;
const DiagnosticCode = corex.DiagnosticCode;
const DiagnosticSink = corex.DiagnosticSink;
const FileId = corex.FileId;
const Fingerprint128 = corex.Fingerprint128;
const LosslessCstArena = corex.LosslessCstArena;
const PackageId = corex.PackageId;
const Span = corex.Span;
const StringInterner = corex.StringInterner;
const TargetSpec = corex.TargetSpec;
const TokenBuffer = corex.TokenBuffer;
const VfsSourceMap = corex.VfsSourceMap;

// ---------------------------------------- TYPES ----------------------------------------

/// Zero-based `(line, character)` LSP coordinate pair in UTF-8 byte units.
const LineChar = struct {
    /// Zero-based line index.
    line: u32,
    /// Zero-based UTF-8 byte offset within `line`.
    character: u32,
};

/// Table-driven parser 1-pass `TransactionalPatcher` autofix test case.
const ParserAutofixCase = struct {
    /// Descriptive case label printed on assertion failure.
    label: []const u8,
    /// Input `.cx` source containing retired or malformed `DR-34` syntax.
    bad_source: []const u8,
    /// Primary `DiagnosticCode` expected from `parser.parseSource`.
    expected_code: DiagnosticCode,
    /// Exact patched `.cx` output after 1-pass `TransactionalPatcher.apply` (`null` when no fix is emitted).
    expected_patched: ?[]const u8,
};

/// Table-driven negative `compile_fail` test case pairing `.cx` source with its expected diagnostic.
const CompileFailCase = struct {
    /// Descriptive case label printed on assertion failure.
    label: []const u8,
    /// Complete `.cx` module expected to fail parsing, signature firewall, type-checking, or SAST.
    source: []const u8,
    /// Expected primary `DiagnosticCode` emitted by the pipeline.
    expected_code: DiagnosticCode,
    /// Optional substring required inside the matching diagnostic's message, labels, or notes.
    expected_substr: ?[]const u8 = null,
};

/// Captured exit status and outbound JSON-RPC frame slices from an `LspSession.feedStream` turn.
const LspTranscriptOutcome = struct {
    /// Exit status returned by `LspSession.feedStream`.
    exit_code: u8,
    /// Owned raw wire bytes emitted by `LspSession`.
    raw_wire: []u8,
    /// Owned array of JSON frame slices pointing into `raw_wire`.
    frames: [][]const u8,

    /// Releases `frames` and `raw_wire` allocations.
    fn deinit(self: *LspTranscriptOutcome, allocator: std.mem.Allocator) void {
        allocator.free(self.frames);
        allocator.free(self.raw_wire);
        self.* = undefined;
    }
};

// --------------------------------------- CONSTS ----------------------------------------

/// Canonical Stage-1 `core/` and `stdlib/cx/` module path list.
const STD_CORE_MODULES = corex.query_db.STD_CORE_CANONICAL_MODULES;

/// Number of `core/` kernel files at the prefix of `STD_CORE_MODULES`.
const CORE_MODULE_COUNT: usize = 14;

/// Monotonic atomic sequence counter guaranteeing collision-free `.zig-cache/tmp/phase114h_*` folders.
var next_workspace_seq: std.atomic.Value(u32) = .init(1);

// -------------------------------------- INTERNALS --------------------------------------

// ---------------- CompilerDb & Oracle Helpers -----------------

/// Normalizes `CRLF` line endings in `raw_bytes` to `LF` so `CompilerDb` inputs remain OS-agnostic.
fn normalizeLfAlloc(allocator: std.mem.Allocator, raw_bytes: []const u8) ![]u8 {
    var out_buf = try std.ArrayList(u8).initCapacity(allocator, raw_bytes.len);
    errdefer out_buf.deinit(allocator);
    for (raw_bytes) |byte_val| {
        if (byte_val != '\r') {
            out_buf.appendAssumeCapacity(byte_val);
        }
    }
    return out_buf.toOwnedSlice(allocator);
}

/// Runs `runFourTierDiffOracle` (`Pre-Opt MirVm`, `Post-Opt MirVm`, `--ofmt=c`, `LLVM`) on `source_text`.
fn expectFourTierParity(
    allocator: std.mem.Allocator,
    io: std.Io,
    label: []const u8,
    source_text: []const u8,
) !diff_oracle.DiffOracleReport {
    var diag_sink = DiagnosticSink.init(allocator);
    defer diag_sink.deinit();
    var report = corex.runFourTierDiffOracle(
        allocator,
        source_text,
        .{ .io = io, .diagnostic_sink = &diag_sink },
    ) catch |oracle_err| {
        for (diag_sink.diagnostics.items) |diag_item| {
            std.debug.print(
                "\n[{s}] 4-tier compile failure {s}: {s}\n",
                .{ label, diag_item.code.asCodeStr(), diag_item.message },
            );
        }
        return oracle_err;
    };
    errdefer report.deinit(allocator);
    if (!report.is_all_matching) {
        std.debug.print("\n[{s}] 4-tier divergence:\n{s}\n", .{ label, report.rendered_diff_table });
    }
    try std.testing.expect(report.is_all_matching);
    return report;
}

/// Mounts `core/` + focused `stdlib/cx/str.cx` tree into `db` for `String?` / `f"…"` semantic checks.
fn mountFocusedCoreAndStrIntoDb(
    allocator: std.mem.Allocator,
    io: std.Io,
    db: *CompilerDb,
    vfs_map: *VfsSourceMap,
    base_file_id: u32,
) !void {
    var mounted_count: usize = 0;
    var mounted_fids: [CORE_MODULE_COUNT + 6]FileId = undefined;

    for (STD_CORE_MODULES[0..CORE_MODULE_COUNT], 0..) |mod_path, i| {
        const raw_bytes = try std.Io.Dir.cwd().readFileAlloc(
            io,
            mod_path,
            allocator,
            .limited(1024 * 1024),
        );
        defer allocator.free(raw_bytes);
        const norm_bytes = try normalizeLfAlloc(allocator, raw_bytes);
        defer allocator.free(norm_bytes);

        const fid = FileId.fromInt(base_file_id + @as(u32, @intCast(i)));
        mounted_fids[mounted_count] = fid;
        mounted_count += 1;
        try db.setFilePackageId(fid, .std_core);
        try db.symbol_table.markCoreKernelFile(fid);
        try db.setFilePath(fid, mod_path);
        _ = try db.setInput(fid, norm_bytes, .high);
    }

    const raw_lib = try std.Io.Dir.cwd().readFileAlloc(
        io,
        "stdlib/cx/lib.cx",
        allocator,
        .limited(1024 * 1024),
    );
    defer allocator.free(raw_lib);
    const norm_lib = try normalizeLfAlloc(allocator, raw_lib);
    defer allocator.free(norm_lib);

    const types_marker = "// ---------------------------------------- TYPES ----------------------------------------";
    const types_pos = std.mem.indexOf(u8, norm_lib, types_marker) orelse return error.InvalidCharacter;
    const trimmed_prefix =
        \\/# Focused `cx` Prelude Mount for `Phase 11.4h` `String?` & `f"…"` Verification
        \\/#
        \\/# Preserves `stdlib/cx/lib.cx` prelude traits while mounting `col`, `math`, `mem`, and `str`.
        \\
        \\use core/panic.notify_test_panic_hook;
        \\
        \\pub use core/atomic;
        \\pub use core/ffi;
        \\pub use core/runtime;
        \\pub use core/simd;
        \\pub use core/sys;
        \\
        \\pub use ./col & .{Map, Set, Vec};
        \\pub use ./math;
        \\pub use ./mem;
        \\pub use ./str & .String;
        \\
        \\
    ;
    const trimmed_lib = try std.fmt.allocPrint(allocator, "{s}{s}", .{ trimmed_prefix, norm_lib[types_pos..] });
    defer allocator.free(trimmed_lib);

    const cx_root_fid = FileId.fromInt(base_file_id + @as(u32, @intCast(mounted_count)));
    mounted_fids[mounted_count] = cx_root_fid;
    mounted_count += 1;
    try db.setFilePackageId(cx_root_fid, .std_core);
    try db.setFilePath(cx_root_fid, "stdlib/cx/lib.cx");
    _ = try db.setInput(cx_root_fid, trimmed_lib, .high);

    for ([_][]const u8{
        "stdlib/cx/col.cx",
        "stdlib/cx/math.cx",
        "stdlib/cx/mem.cx",
        "stdlib/cx/str.cx",
    }) |mod_path| {
        const raw_bytes = try std.Io.Dir.cwd().readFileAlloc(
            io,
            mod_path,
            allocator,
            .limited(4 * 1024 * 1024),
        );
        defer allocator.free(raw_bytes);
        const norm_bytes = try normalizeLfAlloc(allocator, raw_bytes);
        defer allocator.free(norm_bytes);

        const fid = FileId.fromInt(base_file_id + @as(u32, @intCast(mounted_count)));
        mounted_fids[mounted_count] = fid;
        mounted_count += 1;
        try db.setFilePackageId(fid, .std_core);
        try db.setFilePath(fid, mod_path);
        _ = try db.setInput(fid, norm_bytes, .high);
    }

    try db.registerRootModule("core", mounted_fids[0]);
    try db.registerRootModule("cx", cx_root_fid);
    try db.registerCxStdlibPreludeRoot(cx_root_fid);
    try db.discoverAndMountReachableUseGraph(mounted_fids[0..mounted_count], .{
        .io = null,
        .vfs_map = vfs_map,
        .default_durability = .high,
    });
    for (mounted_fids[0..mounted_count]) |mounted_fid| {
        _ = try db.parseCst(mounted_fid);
        _ = try db.resolveSignatures(mounted_fid);
    }
}

/// Mounts `source_text` at `rel_path` in `db` as `.root` and resolves its local `use` graph.
fn mountRootSourceIntoDb(
    db: *CompilerDb,
    vfs_map: *VfsSourceMap,
    fid: FileId,
    rel_path: []const u8,
    source_text: []const u8,
) !void {
    try db.setFilePackageId(fid, .root);
    try db.setFilePath(fid, rel_path);
    _ = try db.setInput(fid, source_text, .low);
    try db.discoverAndMountReachableUseGraph(&.{fid}, .{
        .io = null,
        .vfs_map = vfs_map,
    });
}

/// Collects parse, signature, body, HIR, `comptime`, and 4-pass SAST diagnostics on `root_fid`.
fn collectAllStagesSingleFileDiagnostics(
    db: *CompilerDb,
    root_fid: FileId,
    out_sink: *DiagnosticSink,
) !void {
    const parsed_art = try db.parseCst(root_fid);
    for (parsed_art.diagnostics.diagnostics.items) |diag_item| {
        _ = try out_sink.emit(diag_item);
    }
    _ = try db.resolveSignatures(root_fid);
    if (db.getSignatureDiagnostics(root_fid)) |sig_sink| {
        for (sig_sink.diagnostics.items) |diag_item| {
            _ = try out_sink.emit(diag_item);
        }
    }
    const item_tree = try db.extractItemTree(root_fid);
    const entry_copy = try db.allocator.dupe(corex.query_db.ItemTreeEntry, item_tree.entries);
    defer db.allocator.free(entry_copy);
    for (entry_copy) |entry| {
        _ = try db.typecheckBody(entry.def_id);
        if (db.getBodyDiagnostics(entry.def_id)) |body_sink| {
            for (body_sink.diagnostics.items) |diag_item| {
                _ = try out_sink.emit(diag_item);
            }
        }
        _ = try db.lowerDefHir(entry.def_id);
        if (db.hir_diagnostics.getPtr(entry.def_id.asInt())) |hir_sink| {
            for (hir_sink.diagnostics.items) |diag_item| {
                _ = try out_sink.emit(diag_item);
            }
        }
        _ = try db.verifySastMir(entry.def_id);
        if (db.getSastDiagnostics(entry.def_id)) |sast_sink| {
            for (sast_sink.diagnostics.items) |diag_item| {
                _ = try out_sink.emit(diag_item);
            }
        }
        if (entry.kind == .const_decl or entry.kind == .extern_block) {
            _ = db.evalComptimeDef(entry.def_id) catch {};
            if (db.getComptimeDiagnostics(entry.def_id)) |ct_sink| {
                for (ct_sink.diagnostics.items) |diag_item| {
                    _ = try out_sink.emit(diag_item);
                }
            }
        }
    }
}

/// Returns `true` when `sink` contains at least one diagnostic matching `expected_code`.
fn sinkHasCode(sink: *const DiagnosticSink, expected_code: DiagnosticCode) bool {
    for (sink.diagnostics.items) |diag_item| {
        if (diag_item.code == expected_code) return true;
    }
    return false;
}

/// Returns `true` when `sink` contains `expected_code` whose message, label, or note includes `substr`.
fn sinkHasCodeWithSubstr(
    sink: *const DiagnosticSink,
    expected_code: DiagnosticCode,
    substr: []const u8,
) bool {
    for (sink.diagnostics.items) |diag_item| {
        if (diag_item.code != expected_code) continue;
        if (std.mem.indexOf(u8, diag_item.message, substr) != null) return true;
        for (diag_item.labels) |lbl_item| {
            if (std.mem.indexOf(u8, lbl_item.label, substr) != null) return true;
        }
        for (diag_item.notes) |note_line| {
            if (std.mem.indexOf(u8, note_line, substr) != null) return true;
        }
    }
    return false;
}

/// Prints diagnostics in `sink` to `stderr` for immediate triage when an assertion fails.
fn dumpDiagnostics(label: []const u8, sink: *const DiagnosticSink) void {
    for (sink.diagnostics.items) |diag_item| {
        std.debug.print(
            "[{s}] fid={d} {d}..{d} {s}: {s}\n",
            .{
                label,
                diag_item.primary_span.file_id.asInt(),
                diag_item.primary_span.start_byte,
                diag_item.primary_span.end_byte,
                @tagName(diag_item.code),
                diag_item.message,
            },
        );
        for (diag_item.notes) |note_line| {
            std.debug.print("  note: {s}\n", .{note_line});
        }
    }
}

/// Asserts that `spec.source` mounted at `app_fid` emits `spec.expected_code` (and `spec.expected_substr`).
fn assertCompileFailOnDb(
    allocator: std.mem.Allocator,
    db: *CompilerDb,
    vfs_map: *VfsSourceMap,
    app_fid: FileId,
    spec: CompileFailCase,
) !void {
    try mountRootSourceIntoDb(db, vfs_map, app_fid, "src/neg_probe.cx", spec.source);

    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();
    try collectAllStagesSingleFileDiagnostics(db, app_fid, &sink);
    const already_matched = if (spec.expected_substr) |want_sub|
        sinkHasCodeWithSubstr(&sink, spec.expected_code, want_sub)
    else
        sinkHasCode(&sink, spec.expected_code);
    if (!already_matched) {
        try db.setExplicitLintTargetFiles(&.{app_fid});
        for ((try db.projectFileDiagnostics(app_fid)).diagnostics.items) |proj_diag| {
            _ = try sink.emit(proj_diag);
        }
    }

    if (!sinkHasCode(&sink, spec.expected_code)) {
        std.debug.print("[{s}] expected {s}, observed:\n", .{ spec.label, @tagName(spec.expected_code) });
        dumpDiagnostics(spec.label, &sink);
    }
    try std.testing.expect(sinkHasCode(&sink, spec.expected_code));

    if (spec.expected_substr) |want_sub| {
        if (!sinkHasCodeWithSubstr(&sink, spec.expected_code, want_sub)) {
            std.debug.print(
                "[{s}] expected substring `{s}` on {s}, observed:\n",
                .{ spec.label, want_sub, @tagName(spec.expected_code) },
            );
            dumpDiagnostics(spec.label, &sink);
        }
        try std.testing.expect(sinkHasCodeWithSubstr(&sink, spec.expected_code, want_sub));
    }
}

/// Asserts that `source_text` mounted at `app_fid` produces `0` errors and `0` warnings across all stages.
fn assertZeroDiagnosticsOnDb(
    allocator: std.mem.Allocator,
    db: *CompilerDb,
    vfs_map: *VfsSourceMap,
    app_fid: FileId,
    label: []const u8,
    source_text: []const u8,
) !void {
    try mountRootSourceIntoDb(db, vfs_map, app_fid, "src/pos_probe.cx", source_text);
    try db.setExplicitLintTargetFiles(&.{app_fid});

    const proj_sink = try db.projectFileDiagnostics(app_fid);
    if (proj_sink.countDiagnostics() != 0) {
        dumpDiagnostics(label, proj_sink);
    }
    try std.testing.expectEqual(@as(u32, 0), proj_sink.error_count);
    try std.testing.expectEqual(@as(usize, 0), proj_sink.countDiagnostics());

    var stage_sink = DiagnosticSink.init(allocator);
    defer stage_sink.deinit();
    try collectAllStagesSingleFileDiagnostics(db, app_fid, &stage_sink);
    if (stage_sink.diagnostics.items.len != 0) {
        dumpDiagnostics(label, &stage_sink);
    }
    try std.testing.expectEqual(@as(usize, 0), stage_sink.diagnostics.items.len);
}

// ---------------- LSP Wire & Workspace Helpers ----------------

/// Escapes `raw_text` as a JSON string literal (`"…"`) into `writer`.
fn writeEscapedJsonString(writer: *std.Io.Writer, raw_text: []const u8) !void {
    try writer.writeByte('"');
    for (raw_text) |byte_val| {
        switch (byte_val) {
            '"' => try writer.writeAll("\\\""),
            '\\' => try writer.writeAll("\\\\"),
            '\n' => try writer.writeAll("\\n"),
            '\r' => try writer.writeAll("\\r"),
            '\t' => try writer.writeAll("\\t"),
            else => {
                if (byte_val < 0x20) {
                    try writer.print("\\u{x:0>4}", .{byte_val});
                } else {
                    try writer.writeByte(byte_val);
                }
            },
        }
    }
    try writer.writeByte('"');
}

/// Appends a `Content-Length` framed JSON-RPC message onto `inbound_buf`.
fn appendLspFrame(
    allocator: std.mem.Allocator,
    inbound_buf: *std.ArrayListUnmanaged(u8),
    json_body: []const u8,
) !void {
    const header_str = try std.fmt.allocPrint(
        allocator,
        "Content-Length: {d}\r\n\r\n",
        .{json_body.len},
    );
    defer allocator.free(header_str);
    try inbound_buf.appendSlice(allocator, header_str);
    try inbound_buf.appendSlice(allocator, json_body);
}

/// Appends a `textDocument/didOpen` notification frame for `(uri_str, version_num, source_text)`.
fn appendDidOpenFrame(
    allocator: std.mem.Allocator,
    inbound_buf: *std.ArrayListUnmanaged(u8),
    uri_str: []const u8,
    version_num: i64,
    source_text: []const u8,
) !void {
    var msg_alloc = std.Io.Writer.Allocating.init(allocator);
    defer msg_alloc.deinit();
    try msg_alloc.writer.writeAll("{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{\"textDocument\":{\"uri\":");
    try writeEscapedJsonString(&msg_alloc.writer, uri_str);
    try msg_alloc.writer.print(",\"languageId\":\"corex\",\"version\":{d},\"text\":", .{version_num});
    try writeEscapedJsonString(&msg_alloc.writer, source_text);
    try msg_alloc.writer.writeAll("}}}");
    try appendLspFrame(allocator, inbound_buf, msg_alloc.written());
}

/// Appends a single-range `textDocument/didChange` notification frame onto `inbound_buf`.
fn appendRangedDidChangeFrame(
    allocator: std.mem.Allocator,
    inbound_buf: *std.ArrayListUnmanaged(u8),
    uri_str: []const u8,
    version_num: i64,
    range_start: LineChar,
    range_end: LineChar,
    replacement_text: []const u8,
) !void {
    var msg_alloc = std.Io.Writer.Allocating.init(allocator);
    defer msg_alloc.deinit();
    try msg_alloc.writer.writeAll("{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":");
    try writeEscapedJsonString(&msg_alloc.writer, uri_str);
    try msg_alloc.writer.print(
        ",\"version\":{d}}},\"contentChanges\":[{{\"range\":{{\"start\":{{\"line\":{d},\"character\":{d}}}," ++
            "\"end\":{{\"line\":{d},\"character\":{d}}}}},\"text\":",
        .{ version_num, range_start.line, range_start.character, range_end.line, range_end.character },
    );
    try writeEscapedJsonString(&msg_alloc.writer, replacement_text);
    try msg_alloc.writer.writeAll("}]}}");
    try appendLspFrame(allocator, inbound_buf, msg_alloc.written());
}

/// Parses the decimal `Content-Length` value from a raw LSP header block.
fn extractFrameContentLength(header_bytes: []const u8) ?usize {
    var line_iter = std.mem.splitSequence(u8, header_bytes, "\r\n");
    while (line_iter.next()) |header_line| {
        const prefix = "Content-Length:";
        if (header_line.len >= prefix.len and
            std.ascii.eqlIgnoreCase(header_line[0..prefix.len], prefix))
        {
            return std.fmt.parseUnsigned(
                usize,
                std.mem.trim(u8, header_line[prefix.len..], " \t"),
                10,
            ) catch null;
        }
    }
    return null;
}

/// Feeds `inbound_bytes` into `session`, asserting zero `-32603` internal errors across all frames.
fn executeSessionTranscript(
    allocator: std.mem.Allocator,
    session: *lsp_server.LspSession,
    inbound_bytes: []const u8,
) !LspTranscriptOutcome {
    var fixed_reader = std.Io.Reader.fixed(inbound_bytes);
    var out_alloc = std.Io.Writer.Allocating.init(allocator);
    defer out_alloc.deinit();

    const exit_status = try session.feedStream(&fixed_reader, &out_alloc.writer);
    const raw_copy = try allocator.dupe(u8, out_alloc.written());
    errdefer allocator.free(raw_copy);

    var frame_list: std.ArrayListUnmanaged([]const u8) = .empty;
    errdefer frame_list.deinit(allocator);

    var cursor: usize = 0;
    while (cursor < raw_copy.len) {
        const sep_pos = std.mem.indexOfPos(u8, raw_copy, cursor, "\r\n\r\n") orelse break;
        const body_len = extractFrameContentLength(raw_copy[cursor..sep_pos]) orelse break;
        const body_start = sep_pos + 4;
        if (body_start + body_len > raw_copy.len) break;
        const frame_slice = raw_copy[body_start .. body_start + body_len];
        try std.testing.expect(std.mem.indexOf(u8, frame_slice, "-32603") == null);
        try frame_list.append(allocator, frame_slice);
        cursor = body_start + body_len;
    }

    return .{
        .exit_code = exit_status,
        .raw_wire = raw_copy,
        .frames = try frame_list.toOwnedSlice(allocator),
    };
}

/// Finds the first outbound JSON frame containing `id_fragment`, or `null` when absent.
fn findFrameByIdFragment(frames: []const []const u8, id_fragment: []const u8) ?[]const u8 {
    for (frames) |frame_json| {
        if (std.mem.indexOf(u8, frame_json, id_fragment) != null) return frame_json;
    }
    return null;
}

/// Finds the most recent `textDocument/publishDiagnostics` frame targeting `target_uri`, or `null` when absent.
fn findLastPublishDiagnosticsForUri(frames: []const []const u8, target_uri: []const u8) ?[]const u8 {
    var idx: usize = frames.len;
    while (idx > 0) {
        idx -= 1;
        const frame_json = frames[idx];
        if (std.mem.indexOf(u8, frame_json, "\"method\":\"textDocument/publishDiagnostics\"") != null and
            std.mem.indexOf(u8, frame_json, target_uri) != null)
        {
            return frame_json;
        }
    }
    return null;
}

/// Converts a UTF-8 byte offset inside `text` to a zero-based UTF-8 `(line, character)` coordinate.
fn byteOffsetToUtf8LineChar(text: []const u8, byte_offset: usize) LineChar {
    var line_idx: u32 = 0;
    var col_idx: u32 = 0;
    var i: usize = 0;
    while (i < byte_offset and i < text.len) : (i += 1) {
        if (text[i] == '\n') {
            line_idx += 1;
            col_idx = 0;
        } else if (text[i] != '\r') {
            col_idx += 1;
        }
    }
    return .{ .line = line_idx, .character = col_idx };
}

/// Locates `needle` + `inner_offset` inside `haystack` as a zero-based UTF-8 `(line, character)` pair.
fn locateUtf8Offset(haystack: []const u8, needle: []const u8, inner_offset: usize) LineChar {
    return byteOffsetToUtf8LineChar(haystack, std.mem.indexOf(u8, haystack, needle).? + inner_offset);
}

/// Creates an isolated `.zig-cache/tmp/phase114h_<label>_<seq>` workspace folder on disk.
fn createTempWorkspaceDir(allocator: std.mem.Allocator, io: std.Io, label: []const u8) ![]u8 {
    const rel_dir = try std.fmt.allocPrint(
        allocator,
        ".zig-cache/tmp/phase114h_{s}_{d}",
        .{ label, next_workspace_seq.fetchAdd(1, .monotonic) },
    );
    errdefer allocator.free(rel_dir);
    std.Io.Dir.cwd().deleteTree(io, rel_dir) catch {};
    try std.Io.Dir.cwd().createDirPath(io, rel_dir);
    return rel_dir;
}

/// Writes `file_bytes` to `<workspace_dir>/<rel_path>`, creating parent directories automatically.
fn writeWorkspaceFile(
    allocator: std.mem.Allocator,
    io: std.Io,
    workspace_dir: []const u8,
    rel_path: []const u8,
    file_bytes: []const u8,
) !void {
    const full_path = try std.fmt.allocPrint(allocator, "{s}/{s}", .{ workspace_dir, rel_path });
    defer allocator.free(full_path);
    if (std.fs.path.dirname(full_path)) |parent_dir| {
        try std.Io.Dir.cwd().createDirPath(io, parent_dir);
    }
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = full_path,
        .data = file_bytes,
    });
}

/// Resolves an existing disk path to a normalized canonical `file://` URI for LSP requests.
fn resolvePathToFileUri(allocator: std.mem.Allocator, io: std.Io, disk_path: []const u8) ![]u8 {
    const real_os_path = try std.Io.Dir.cwd().realPathFileAlloc(io, disk_path, allocator);
    defer allocator.free(real_os_path);

    var norm_buf = try allocator.alloc(u8, real_os_path.len);
    defer allocator.free(norm_buf);
    for (real_os_path, 0..) |ch_byte, i| {
        norm_buf[i] = if (ch_byte == '\\') '/' else ch_byte;
    }
    if (norm_buf.len >= 2 and std.ascii.isAlphabetic(norm_buf[0]) and norm_buf[1] == ':') {
        norm_buf[0] = std.ascii.toLower(norm_buf[0]);
        return std.fmt.allocPrint(allocator, "file:///{s}", .{norm_buf});
    } else if (norm_buf.len > 0 and norm_buf[0] == '/') {
        return std.fmt.allocPrint(allocator, "file://{s}", .{norm_buf});
    }
    return std.fmt.allocPrint(allocator, "file:///{s}", .{norm_buf});
}

// ---------------------------------------- TESTS ----------------------------------------

// -------------- ADR-34A Keyword & Punning Matrix --------------

test "test_phase114h_adr34a_positive_attributes_kwargs_punning_fmt_holes_and_sw035" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] 4-tier `--diff-backends` parity across `@repr(key=val)`, `foo(pos, key=val, loc=)`,
    //     `f"{compute(loc=)=:#010x}"`, nested `f#"…"#`, and `SW-035` `(x: u32 := 7)` non-collision:
    const adr34a_four_tier_src =
        \\/# Phase 11.4h (`ADR-34A`) 4-Tier Call Kwargs, Postfix Punning, Format Holes & `SW-035` Case
        \\
        \\/| Packed C-layout header verifying built-in `@repr(C, align=8, zero_pad=true)`.
        \\@repr(C, align=8, zero_pad=true)
        \\pub struct PacketHdr {
        \\    /| Header opcode byte.
        \\    pub opcode: u8,
        \\    /| Payload word count.
        \\    pub words: u32,
        \\}
        \\
        \\/| Computes a tagged checksum accepting positional + keyword-only `loc` and `scale`.
        \\@inline(never)
        \\pub fn compute(base: u32 = 10_u32, /, *, scale: u32 = 3_u32, loc: u32): u32 {
        \\    return base * scale + loc;
        \\}
        \\
        \\/| Wraps an inner debug string with a punned `loc=` tag for nested `f#"…"#` verification.
        \\pub comptime fn wrap_tag(*, label: str, loc: u32): usize {
        \\    return label.len() + (loc as usize);
        \\}
        \\
        \\/| Formats `compute(loc=)=:#010x` at compile time without block labels.
        \\pub comptime fn render_hex_hole(loc: u32, /): str {
        \\    return f"{compute(loc=)=:#010x}\n";
        \\}
        \\
        \\/| Formats nested `f#"…"#` with punned `loc=` at both outer and inner levels.
        \\pub comptime fn render_nested_hole(loc: u32, /): str {
        \\    return f#"{wrap_tag(label=f"{compute(loc=)=}", loc=)=}\n"#;
        \\}
        \\
        \\/| Positional helper exercising `SW-035` `(seeded: u32 := 7)` non-collision in `CallPosArg`.
        \\pub fn add_pos_pair(lhs: u32, rhs: u32, /): u32 => lhs + rhs;
        \\
        \\/| Keyword helper exercising parenthesized `key=(captured: u32 := 9)` left-to-right dominance.
        \\pub fn add_kw_pair(*, first: u32, second: u32): u32 => first + second;
        \\
        \\/| Entry point verified across `Pre-Opt MirVm`, `Post-Opt MirVm`, `--ofmt=c`, and `LLVM`.
        \\pub fn main(): i32 {
        \\    let hdr = PacketHdr { opcode: 2_u8, words: 5_u32 };
        \\    let loc: u32 = 12;
        \\    let direct_pun: u32 = compute(4_u32, scale=5_u32, loc=);
        \\    let hex_hole: str = comptime render_hex_hole(12_u32);
        \\    let nested_hole: str = comptime render_nested_hole(4_u32);
        \\    _ = @sys_write(1, hex_hole);
        \\    _ = @sys_write(1, nested_hole);
        \\    let sw035_pos: u32 = add_pos_pair((seeded: u32 := 7), seeded + 5_u32);
        \\    let sw035_kw: u32 = add_kw_pair(first=(captured: u32 := 9), second=captured + 3_u32);
        \\    let total: u32 = (hdr.opcode as u32) + hdr.words + direct_pun + sw035_pos + sw035_kw;
        \\    return (total as% i32) - 79;
        \\}
    ++ "\n";

    var report = try expectFourTierParity(allocator, io, "adr34a_positive", adr34a_four_tier_src);
    defer report.deinit(allocator);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    // `2 + 5 + (4*5 + 12 = 32) + (7 + 12 = 19) + (9 + 12 = 21) = 79` -> `79 - 79 = 0`:
    try std.testing.expectEqual(@as(i64, 0), report.outcomes[0].return_scalar_i64);
    try std.testing.expectEqualStrings(
        "compute(loc=)=0x0000002a\nwrap_tag(label=f\"{compute(loc=)=}\", loc=)=20\n",
        report.outcomes[0].stdout_bytes,
    );

    // [2] Custom `@attribute_schema(targets=[.Fn, .Struct])` with `key=val` + runtime `f"…"` + `String?`:
    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);
    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    try mountFocusedCoreAndStrIntoDb(allocator, io, &db, &vfs_map, 100);

    const schema_and_runtime_fmt_src =
        \\/# Custom `@attribute_schema` `key=val` + Runtime `String.fmt` Punned Hole Verification
        \\
        \\use cx/str.String;
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\
        \\/| Declarative endpoint metadata schema verifying `@attribute_schema(targets=…)` & `@route(key=val)`.
        \\@attribute_schema(targets=[.Fn, .Struct]) @derive(Copy, Equatable, Debug)
        \\pub struct RouteAttr {
        \\    /| Mounted HTTP path prefix.
        \\    pub path: str = "/",
        \\    /| Maximum retry count.
        \\    pub retries: u32 = 1_u32,
        \\    /| Enables strict header validation.
        \\    pub strict: bool = false,
        \\}
        \\
        \\/| Service record annotated with canonical `key=val` schema arguments.
        \\@route(path="/v1/nodes", retries=4_u32, strict=true)
        \\pub struct NodeService {
        \\    /| Active worker port.
        \\    pub port: u16,
        \\}
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\
        \\/| Computes a shifted hex code from keyword-only `loc`.
        \\@route(path="/v1/code", retries=2_u32)
        \\pub fn compute_code(*, loc: u32): u32 => loc + 30_u32;
        \\
        \\/| Formats punned `compute_code(loc=)` inside runtime `String.fmt` and `[String?; 4] = [.None; _]`.
        \\pub fn render_probe(seed_loc: u32, /): usize {
        \\    let loc: u32 = seed_loc;
        \\    let rendered = String.fmt(f"{compute_code(loc=)=:#010x}");
        \\    let slots: [String?; 4] = [.None; _];
        \\    let svc = NodeService { port: 8080_u16 };
        \\    return rendered.len() + slots.len() + (svc.port as usize);
        \\}
    ++ "\n";
    try assertZeroDiagnosticsOnDb(
        allocator,
        &db,
        &vfs_map,
        FileId.fromInt(500),
        "adr34a_schema_and_runtime_fmt",
        schema_and_runtime_fmt_src,
    );
}

test "test_phase114h_adr34a_parser_autofix_matrix_and_truncated_walrus_guard" {
    const allocator = std.testing.allocator;

    const autofix_cases = [_]ParserAutofixCase{
        .{
            .label = "E0223_builtin_attr_colon_to_compact_eq",
            .bad_source = "@repr(C, align: 8, zero_pad: true)\npub struct Wire { pub tag: u8 }\n",
            .expected_code = .e0223_retired_attribute_colon,
            .expected_patched = "@repr(C, align=8, zero_pad=true)\npub struct Wire { pub tag: u8 }\n",
        },
        .{
            .label = "E0223_schema_attr_colon_to_compact_eq",
            .bad_source = "@route(path: \"/v1\", retries: 3_u32)\npub fn handle(): u32 => 1_u32;\n",
            .expected_code = .e0223_retired_attribute_colon,
            .expected_patched = "@route(path=\"/v1\", retries=3_u32)\npub fn handle(): u32 => 1_u32;\n",
        },
        .{
            .label = "E0265_attr_punning_rejected_without_fix",
            .bad_source = "@route(path=)\npub fn handle(): u32 => 1_u32;\n",
            .expected_code = .e0265_invalid_call_or_attr_kw_arg,
            .expected_patched = null,
        },
        .{
            .label = "E0265_call_colon_explicit_value_to_compact_eq",
            .bad_source = "pub fn caller(val: u32): u32 => target(1_u32, key: val);\n",
            .expected_code = .e0265_invalid_call_or_attr_kw_arg,
            .expected_patched = "pub fn caller(val: u32): u32 => target(1_u32, key=val);\n",
        },
        .{
            .label = "E0265_call_colon_same_ident_to_one_pass_pun",
            .bad_source = "pub fn caller(loc: u32): u32 => target(1_u32, loc: loc);\n",
            .expected_code = .e0265_invalid_call_or_attr_kw_arg,
            .expected_patched = "pub fn caller(loc: u32): u32 => target(1_u32, loc=);\n",
        },
        .{
            .label = "E0265_call_bare_walrus_parenthesized_in_one_pass",
            .bad_source = "pub fn caller(): u32 => target(key=captured := 5_u32);\n",
            .expected_code = .e0265_invalid_call_or_attr_kw_arg,
            .expected_patched = "pub fn caller(): u32 => target(key=(captured := 5_u32));\n",
        },
        .{
            .label = "E0266_struct_literal_eq_to_colon_and_shorthand",
            .bad_source = "pub fn make(py: i32): Point => Point { px = 1, py = py };\n",
            .expected_code = .e0266_eq_in_struct_literal_or_pattern,
            .expected_patched = "pub fn make(py: i32): Point => Point { px: 1, py };\n",
        },
        .{
            .label = "E0266_variant_literal_eq_to_colon_and_shorthand",
            .bad_source = "pub fn make(reason: str): Err => .Bad { code = 2_u32, reason = reason };\n",
            .expected_code = .e0266_eq_in_struct_literal_or_pattern,
            .expected_patched = "pub fn make(reason: str): Err => .Bad { code: 2_u32, reason };\n",
        },
        .{
            .label = "E0266_struct_pattern_eq_to_colon_and_shorthand",
            .bad_source = "pub fn read(pt: Point): i32 { let Point { px = bind_x, py = py } = pt; return bind_x + py; }\n",
            .expected_code = .e0266_eq_in_struct_literal_or_pattern,
            .expected_patched = "pub fn read(pt: Point): i32 { let Point { px: bind_x, py } = pt; return bind_x + py; }\n",
        },
    };

    var token_buf = TokenBuffer.init(allocator);
    defer token_buf.deinit();
    var cst_arena = LosslessCstArena.init(allocator);
    defer cst_arena.deinit();
    var ast_arena = AstArena.init(allocator);
    defer ast_arena.deinit();
    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();
    var interner = try StringInterner.init(allocator);
    defer interner.deinit();

    for (autofix_cases, 0..) |test_case, i| {
        sink.resetRetainingCapacity();
        const fid = FileId.fromInt(@intCast(700 + i));
        _ = try parser.parseSource(
            test_case.bad_source,
            fid,
            &token_buf,
            &cst_arena,
            &ast_arena,
            &sink,
            &interner,
        );
        try std.testing.expect(sinkHasCode(&sink, test_case.expected_code));

        var all_fixes: std.ArrayListUnmanaged(diagnostic.SuggestedFix) = .empty;
        defer all_fixes.deinit(allocator);
        for (sink.asSlice()) |diag_item| {
            try std.testing.expectEqual(test_case.expected_code, diag_item.code);
            for (diag_item.suggestions) |sug_item| {
                try std.testing.expectEqual(
                    diagnostic.FixApplicability.machine_applicable,
                    sug_item.applicability,
                );
                try all_fixes.append(allocator, sug_item);
            }
        }

        if (test_case.expected_patched) |want_patched| {
            try std.testing.expect(all_fixes.items.len > 0);
            const outcome = try diagnostic.TransactionalPatcher.apply(
                allocator,
                test_case.bad_source,
                fid,
                all_fixes.items,
                &interner,
            );
            defer allocator.free(outcome.patched_source);
            try std.testing.expectEqualStrings(want_patched, outcome.patched_source);
        } else {
            try std.testing.expectEqual(@as(usize, 0), all_fixes.items.len);
        }
    }

    // Truncated `foo(k=y :=` and `foo(k=y := )` MUST NOT emit a broken `"(y :=")` wrap autofix:
    for ([_][]const u8{
        "pub fn broken(): u32 { return foo(key=captured :=",
        "pub fn broken(): u32 { return foo(key=captured := ); }\n",
        "@route(key=captured :=\npub fn broken(): u32 => 0_u32;\n",
    }, 0..) |truncated_src, idx| {
        sink.resetRetainingCapacity();
        _ = try parser.parseSource(
            truncated_src,
            FileId.fromInt(@intCast(750 + idx)),
            &token_buf,
            &cst_arena,
            &ast_arena,
            &sink,
            &interner,
        );
        try std.testing.expect(sinkHasCode(&sink, .e0265_invalid_call_or_attr_kw_arg));
        for (sink.asSlice()) |diag_item| {
            if (diag_item.code == .e0265_invalid_call_or_attr_kw_arg) {
                try std.testing.expectEqual(@as(usize, 0), diag_item.suggestions.len);
            }
        }
    }
}

test "test_phase114h_adr34a_mvs_pun_visibility_w0202_folding_and_fmt_save_preservation" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] `ADR-22B` MVS visibility on punned `consume(buf=)` (`E0420` `buf=own buf` fix) & `mutate(buf=)` (`E0401` `buf=&mut buf`):
    {
        const own_pun_src =
            \\pub struct Payload {
            \\    pub tag: i64,
            \\}
            \\impl Payload {
            \\    pub fn drop(&mut self) {
            \\        @drop_trace(self.tag);
            \\    }
            \\}
            \\pub fn consume(*, buf: own Payload): i64 => buf.tag;
            \\pub fn bad_caller(): i64 {
            \\    let buf = Payload { tag: 9 };
            \\    return consume(buf=);
            \\}
        ++ "\n";
        var check_own = try type_system.typecheckSource(allocator, FileId.fromInt(801), own_pun_src);
        defer check_own.deinit();
        try std.testing.expect(sinkHasCode(&check_own.diagnostics, .e0420_missing_call_site_own));

        var found_own_fix = false;
        for (check_own.diagnostics.asSlice()) |diag_item| {
            if (diag_item.code == .e0420_missing_call_site_own and diag_item.suggestions.len > 0) {
                const patched = try diagnostic.TransactionalPatcher.apply(
                    allocator,
                    own_pun_src,
                    FileId.fromInt(801),
                    diag_item.suggestions,
                    &check_own.interner,
                );
                defer allocator.free(patched.patched_source);
                try std.testing.expect(
                    std.mem.indexOf(u8, patched.patched_source, "consume(buf=own buf)") != null,
                );
                found_own_fix = true;
            }
        }
        try std.testing.expect(found_own_fix);

        const mut_pun_src =
            \\pub fn mutate(*, buf: &mut u32) {
            \\    buf.* += 1_u32;
            \\}
            \\pub fn bad_mut_caller(): u32 {
            \\    var buf: u32 = 4;
            \\    mutate(buf=);
            \\    return buf;
            \\}
        ++ "\n";
        var check_mut = try type_system.typecheckSource(allocator, FileId.fromInt(802), mut_pun_src);
        defer check_mut.deinit();
        try std.testing.expect(
            sinkHasCodeWithSubstr(&check_mut.diagnostics, .e0401_type_mismatch, "&mut u32"),
        );
    }

    // [2] `corex fmt` normalizes `k = v` -> `k=v` and `k =` -> `k=`, while preserving explicit `k=k` & `{ f: f }` on save:
    {
        const unformatted_src =
            \\/# Formatter On-Save Spacing vs. Token Preservation Probe
            \\
            \\/| Pair coordinate record.
            \\pub struct Pair {
            \\    /| First coordinate.
            \\    pub alpha: u32,
            \\    /| Second coordinate.
            \\    pub beta: u32,
            \\}
            \\
            \\/| Callee accepting keyword arguments.
            \\pub fn target(*, alpha: u32, beta: u32, gamma: u32): u32 => alpha + beta + gamma;
            \\
            \\/| Preserves `alpha=alpha` and `{ alpha: alpha }` on `corex fmt` while tightening `=` spacing.
            \\pub fn exercise(alpha: u32, beta: u32, /): Pair {
            \\    let sum = target(alpha = alpha, beta = , gamma = 9_u32);
            \\    return Pair { alpha: alpha, beta: sum + beta };
            \\}
        ++ "\n";

        var fmt_pass1 = try fmt_engine.formatSource(allocator, unformatted_src, FileId.fromInt(803));
        defer fmt_pass1.deinit(allocator);
        try std.testing.expect(!fmt_pass1.has_syntax_errors);
        try std.testing.expect(fmt_pass1.is_changed);
        try std.testing.expect(
            std.mem.indexOf(
                u8,
                fmt_pass1.formatted_text,
                "target(alpha=alpha, beta=, gamma=9_u32)",
            ) != null,
        );
        try std.testing.expect(
            std.mem.indexOf(
                u8,
                fmt_pass1.formatted_text,
                "Pair { alpha: alpha, beta: sum + beta }",
            ) != null,
        );

        var fmt_pass2 = try fmt_engine.formatSource(
            allocator,
            fmt_pass1.formatted_text,
            FileId.fromInt(803),
        );
        defer fmt_pass2.deinit(allocator);
        try std.testing.expect(!fmt_pass2.is_changed);
    }

    // [3] `W0202` (`RuleId 13`) folds `k=k` -> `k=` and `{ f: f }` -> `{ f }` on `check --fix`,
    //     while skipping `/` positional-only parameters and interior comments (`k /* c */ = k` & `k // c\n = k`):
    {
        // Positional-only `/` parameter named call emits `E0428` and `0` `W0202` punning warnings:
        const pos_only_src =
            \\pub fn pos_only_fn(item: u32, /): u32 => item;
            \\pub fn caller(item: u32, /): u32 => pos_only_fn(item=item);
        ++ "\n";
        var pos_only_res = try type_system.typecheckSource(allocator, FileId.fromInt(804), pos_only_src);
        defer pos_only_res.deinit();
        try std.testing.expect(sinkHasCode(&pos_only_res.diagnostics, .e0428_named_arg_for_positional_only));
        try std.testing.expect(!sinkHasCode(&pos_only_res.diagnostics, .w0202_non_idiomatic_construct));

        // Block-comment `k /* c */ = k` (alongside `E0118`) skips `W0202` pun folding completely:
        const block_comment_kw_src =
            \\pub fn take_kw(*, loc: u32): u32 => loc;
            \\pub fn caller(loc: u32, /): u32 => take_kw(loc /* keep */ = loc);
        ++ "\n";
        var block_comment_res = try type_system.typecheckSource(
            allocator,
            FileId.fromInt(805),
            block_comment_kw_src,
        );
        defer block_comment_res.deinit();
        try std.testing.expect(!sinkHasCode(&block_comment_res.diagnostics, .w0202_non_idiomatic_construct));

        // `applyCheckFixesOnDb` folds `loc=loc` -> `loc=` and `{ alpha: alpha }` -> `{ alpha }`,
        // while preserving `commented // keep\n = commented` untouched:
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);

        const w0202_src =
            \\/# `W0202` Keyword Argument & Struct Field Shorthand Folding Fixture
            \\
            \\/| Two-field record.
            \\pub struct Pair {
            \\    /| First value.
            \\    pub alpha: u32,
            \\    /| Second value.
            \\    pub beta: u32,
            \\}
            \\
            \\/| Callee taking keyword-only parameters.
            \\pub fn combine(*, loc: u32, commented: u32): u32 => loc + commented;
            \\
            \\/| Exercises 1-pass `W0202` folding and comment-preservation skip.
            \\pub fn build_pair(loc: u32, commented: u32, alpha: u32, /): Pair {
            \\    let beta = combine(
            \\        loc=loc,
            \\        commented // keep trivia
            \\        = commented,
            \\    );
            \\    return Pair { alpha: alpha, beta };
            \\}
        ++ "\n";
        const fid = try vfs_map.setOverlay("src/w0202_pun.cx", w0202_src, .root);
        try db.setPackageSourceRoot(.root, "src");
        try mountRootSourceIntoDb(&db, &vfs_map, fid, "src/w0202_pun.cx", w0202_src);
        try db.setExplicitLintTargetFiles(&.{fid});

        const pre_sink = try db.projectFileDiagnostics(fid);
        try std.testing.expectEqual(@as(u32, 0), pre_sink.error_count);
        try std.testing.expect(sinkHasCode(pre_sink, .w0202_non_idiomatic_construct));

        var fix_report = try check_audit.applyCheckFixesOnDb(allocator, &db, .{
            .vfs = &vfs_map,
            .is_writing_to_disk = false,
            .candidate_files = &.{fid},
        });
        defer fix_report.deinit(allocator);
        try std.testing.expect(!fix_report.is_rolled_back);
        try std.testing.expectEqual(@as(u32, 2), fix_report.applied_fix_count);
        try std.testing.expect(fix_report.pass_count <= 2);

        const fixed_src = try db.getSourceText(fid);
        try std.testing.expect(std.mem.indexOf(u8, fixed_src, "loc=,") != null);
        try std.testing.expect(std.mem.indexOf(u8, fixed_src, "// keep trivia") != null);
        try std.testing.expect(std.mem.indexOf(u8, fixed_src, "Pair { alpha, beta }") != null);

        const post_sink = try db.projectFileDiagnostics(fid);
        try std.testing.expectEqual(@as(u32, 0), post_sink.error_count);
        try std.testing.expectEqual(@as(u32, 0), post_sink.warning_count);
    }
}

// --------------- ADR-34B Array & Pattern Matrix ---------------

test "test_phase114h_adr34b_four_tier_inferred_arrays_repeats_soa_and_128_lane_patterns" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const adr34b_four_tier_src =
        \\/# Phase 11.4h (`ADR-34B`) 4-Tier `[T; _]`, `[_; N]`, `[val; _]`, `@soa [T; _]` & `N == 128` Repeat Patterns
        \\
        \\pub const LUT: [u32; _] = [10_u32, 20_u32, 30_u32];
        \\pub const MAT: [[u8; _]; _] = [[1_u8, 2_u8], [3_u8, 4_u8]];
        \\pub const BYTES: &[u8; _] = b"corex";
        \\pub const ARR: [u8; _] = b"corex".*;
        \\
        \\pub trait Drop {
        \\    fn drop(&mut self);
        \\}
        \\
        \\pub struct TrackedNote {
        \\    pub code: i64,
        \\}
        \\
        \\impl Drop for TrackedNote {
        \\    pub fn drop(&mut self) {
        \\        @drop_trace(self.code);
        \\    }
        \\}
        \\
        \\pub struct Point {
        \\    pub px: i32,
        \\    pub py: i32,
        \\}
        \\
        \\pub fn classify_fixed8(buf: &[u8; 8], /): i32 {
        \\    return match buf.* {
        \\        [0_u8; 8] => 11,
        \\        [7_u8; _] => 22,
        \\        _ => 33,
        \\    };
        \\}
        \\
        \\pub fn classify_slice(view: &[u8], /): i32 {
        \\    return match view {
        \\        [b'c'; 3] => 40,
        \\        [b'x'; 2] => 50,
        \\        _ => 60,
        \\    };
        \\}
        \\
        \\pub fn classify_block128(block: &[u8; 128], /): i32 {
        \\    return match block.* {
        \\        [0_u8; 128] => 100,
        \\        [0xAA_u8; _] => 200,
        \\        _ => 300,
        \\    };
        \\}
        \\
        \\pub fn main(): i32 {
        \\    let pts: @soa [Point; _] = [Point { px: 3, py: 4 }, Point { px: 5, py: 6 }];
        \\    let zero_buf: [_; 8] = [0_u8; _];
        \\    let sevens_buf: [u8; 8] = [7_u8; _];
        \\    var mixed_buf: [u8; 8] = [7_u8; _];
        \\    mixed_buf[7] = 9_u8;
        \\
        \\    var slots: [TrackedNote?; 4] = [.None; _];
        \\    slots[1] = .Some(TrackedNote { code: 77 });
        \\
        \\    let zero128: [u8; 128] = [0_u8; _];
        \\    let aa128: [u8; 128] = [0xAA_u8; _];
        \\    var tail_diff128: [u8; 128] = [0xAA_u8; _];
        \\    tail_diff128[127] = 0xBB_u8;
        \\
        \\    let lut_sum: i32 = (LUT[0] + LUT[1] + LUT[2]) as% i32;
        \\    let mat_sum: i32 = (MAT[0][0] + MAT[0][1] + MAT[1][0] + MAT[1][1]) as i32;
        \\    let bytes_score: i32 = (BYTES.len() as% i32) + (ARR[0] as i32) - (BYTES[0] as i32);
        \\    let soa_sum: i32 = pts[0].px + pts[0].py + pts[1].px + pts[1].py;
        \\    let pat8_sum: i32 = classify_fixed8(&zero_buf) + classify_fixed8(&sevens_buf) + classify_fixed8(&mixed_buf);
        \\    let slice_triple: [u8; 3] = [b'c'; _];
        \\    let pat_slice_sum: i32 = classify_slice(&slice_triple) + classify_slice(BYTES);
        \\    let pat128_sum: i32 = classify_block128(&zero128) + classify_block128(&aa128) + classify_block128(&tail_diff128);
        \\    let opt_count: i32 = if slots[0] is .None and slots[1] is .Some(_) => 4 else 0;
        \\    return lut_sum + mat_sum + bytes_score + soa_sum + pat8_sum + pat_slice_sum + pat128_sum + opt_count;
        \\}
    ++ "\n";

    var report = try expectFourTierParity(allocator, io, "adr34b_four_tier", adr34b_four_tier_src);
    defer report.deinit(allocator);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    // `lut_sum(60) + mat_sum(10) + bytes_score(5) + soa_sum(18) + pat8_sum(11+22+33=66) +`
    // `pat_slice_sum(40+60=100) + pat128_sum(100+200+300=600) + opt_count(4) = 863`:
    try std.testing.expectEqual(@as(i64, 863), report.outcomes[0].return_scalar_i64);
    try std.testing.expectEqualSlices(i64, &[_]i64{77}, report.outcomes[0].drop_trace);
}

test "test_phase114h_adr34b_negative_matrix_e0267_autofix_and_cxi_early_cutoff" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] `E0267` on `[u8; 4, 8]` and `[0_u8; 4, 8]` with 1-pass `[[u8; 8]; 4]` / `[[0_u8; 8]; 4]` autofix:
    {
        var token_buf = TokenBuffer.init(allocator);
        defer token_buf.deinit();
        var cst_arena = LosslessCstArena.init(allocator);
        defer cst_arena.deinit();
        var ast_arena = AstArena.init(allocator);
        defer ast_arena.deinit();
        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        var interner = try StringInterner.init(allocator);
        defer interner.deinit();

        const multidim_cases = [_]ParserAutofixCase{
            .{
                .label = "E0267_multidim_type_to_nested_array",
                .bad_source = "pub fn take_grid(grid: &[u8; 4, 8]): usize => grid.len();\n",
                .expected_code = .e0267_multidim_array_comma_len,
                .expected_patched = "pub fn take_grid(grid: &[[u8; 8]; 4]): usize => grid.len();\n",
            },
            .{
                .label = "E0267_multidim_repeat_expr_to_nested_repeat",
                .bad_source = "pub fn make_grid(): [[u8; 8]; 4] => [0_u8; 4, 8];\n",
                .expected_code = .e0267_multidim_array_comma_len,
                .expected_patched = "pub fn make_grid(): [[u8; 8]; 4] => [[0_u8; 8]; 4];\n",
            },
        };

        for (multidim_cases, 0..) |case_item, idx| {
            sink.resetRetainingCapacity();
            const fid = FileId.fromInt(@intCast(850 + idx));
            _ = try parser.parseSource(
                case_item.bad_source,
                fid,
                &token_buf,
                &cst_arena,
                &ast_arena,
                &sink,
                &interner,
            );
            try std.testing.expectEqual(@as(usize, 1), sink.countDiagnostics());
            try std.testing.expectEqual(case_item.expected_code, sink.asSlice()[0].code);
            const patched = try diagnostic.TransactionalPatcher.apply(
                allocator,
                case_item.bad_source,
                fid,
                sink.asSlice()[0].suggestions,
                &interner,
            );
            defer allocator.free(patched.patched_source);
            try std.testing.expectEqualStrings(case_item.expected_patched.?, patched.patched_source);
        }
    }

    // [2] Negative compile-fail matrix (`E0444` Signature Firewall x9, `E0460`, `E0458`, `E0415`, `E0401`, `E0304`):
    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);
    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);

    const negative_cases = [_]CompileFailCase{
        .{
            .label = "E0444_fn_param_array_len_hole",
            .source = "pub fn bad_param(blk: &[u8; _]): usize => blk.len();\n",
            .expected_code = .e0444_reified_or_hole_in_item_signature,
        },
        .{
            .label = "E0444_fn_return_array_len_hole",
            .source = "pub fn bad_ret(): [u8; _] => [1_u8, 2_u8];\n",
            .expected_code = .e0444_reified_or_hole_in_item_signature,
        },
        .{
            .label = "E0444_struct_field_array_len_hole",
            .source = "pub struct BadStruct { pub data: [u8; _] }\n",
            .expected_code = .e0444_reified_or_hole_in_item_signature,
        },
        .{
            .label = "E0444_enum_variant_type_hole",
            .source = "pub enum BadEnum { Payload([_; 4]), Empty }\n",
            .expected_code = .e0444_reified_or_hole_in_item_signature,
        },
        .{
            .label = "E0444_union_field_array_len_hole",
            .source = "pub union BadUnion { pub bytes: [u8; _], pub word: u32 }\n",
            .expected_code = .e0444_reified_or_hole_in_item_signature,
        },
        .{
            .label = "E0444_bit_field_backing_array_len_hole",
            .source = "pub bit_field BadBf: [u8; _] { pub flag: bool, _: 7 }\n",
            .expected_code = .e0444_reified_or_hole_in_item_signature,
        },
        .{
            .label = "E0444_trait_method_signature_hole",
            .source = "pub trait BadTrait { fn encode(&self, out: &mut [u8; _]): usize; }\n",
            .expected_code = .e0444_reified_or_hole_in_item_signature,
        },
        .{
            .label = "E0444_extern_fn_signature_hole",
            .source = "extern \"C\" { fn c_digest(ptr: *[u8; _]): i32; }\n",
            .expected_code = .e0444_reified_or_hole_in_item_signature,
        },
        .{
            .label = "E0444_pub_type_alias_hole",
            .source = "pub type BadPubAlias = [u32; _];\n",
            .expected_code = .e0444_reified_or_hole_in_item_signature,
        },
        .{
            .label = "E0444_private_type_alias_hole",
            .source = "type BadPrivAlias = [u32; _];\npub fn noop() {}\n",
            .expected_code = .e0444_reified_or_hole_in_item_signature,
        },
        .{
            .label = "E0460_unconstrained_both_array_len_holes",
            .source = "pub fn bad(): usize { let arr: [u8; _] = [0_u8; _]; return arr.len(); }\n",
            .expected_code = .e0460_unconstrained_inferred_array_or_type_hole,
        },
        .{
            .label = "E0460_unconstrained_empty_array_elem_and_len_holes",
            .source = "pub fn bad(): usize { let empty: [_; _] = []; return empty.len(); }\n",
            .expected_code = .e0460_unconstrained_inferred_array_or_type_hole,
        },
        .{
            .label = "E0460_unconstrained_synthesized_repeat_hole",
            .source = "pub fn bad(): usize { let bare = [0_u8; _]; return bare.len(); }\n",
            .expected_code = .e0460_unconstrained_inferred_array_or_type_hole,
        },
        .{
            .label = "E0458_repeat_pat_infer_hole_against_unsized_slice",
            .source = "pub fn bad(view: &[u8]): bool => match view { [0_u8; _] => true, _ => false };\n",
            .expected_code = .e0458_invalid_range_rest_or_repeat_pattern,
        },
        .{
            .label = "E0458_repeat_pat_binding_count_zero",
            .source = "pub fn bad(empty: [u8; 0]): u8 => match empty { [bound_v; 0] => 0_u8 };\n",
            .expected_code = .e0458_invalid_range_rest_or_repeat_pattern,
        },
        .{
            .label = "E0458_repeat_pat_nested_binding_count_four",
            .source = "pub fn bad(arr: [u32?; 4]): u32 => match arr { [.Some(bound_v); 4] => bound_v, _ => 0_u32 };\n",
            .expected_code = .e0458_invalid_range_rest_or_repeat_pattern,
        },
        .{
            .label = "E0415_non_exhaustive_128_lane_repeat_match",
            .source = "pub fn bad(blk: [u8; 128]): i32 => match blk { [0_u8; 128] => 1 };\n",
            .expected_code = .e0415_non_exhaustive_match,
        },
        .{
            .label = "E0401_ragged_2d_inferred_array_rows",
            .source = "pub const RAGGED: [[u8; _]; _] = [[1_u8, 2_u8], [3_u8, 4_u8, 5_u8]];\n",
            .expected_code = .e0401_type_mismatch,
        },
        .{
            .label = "E0401_byte_string_assigned_to_value_array_without_deref",
            .source = "pub const BAD_BYTES: [u8; _] = b\"hi\";\n",
            .expected_code = .e0401_type_mismatch,
            .expected_substr = ".*",
        },
        .{
            .label = "E0304_linear_value_in_zero_repeat_expression",
            .source =
            \\@linear
            \\pub struct Lease { pub fd: i32 }
            \\pub fn bad_leak(): usize {
            \\    let empty: [Lease; 0] = [Lease { fd: 3 }; 0];
            \\    return empty.len();
            \\}
            ++ "\n",
            .expected_code = .e0304_resource_or_memory_leak,
        },
    };

    for (negative_cases, 0..) |neg_case, idx| {
        try assertCompileFailOnDb(
            allocator,
            &db,
            &vfs_map,
            FileId.fromInt(@intCast(900 + idx)),
            neg_case,
        );
    }

    // [3] `CompilerDb` `ItemTree` / `.cxi` Early-Cutoff invalidation when `pub const LUT: [u32; _]` grows `[1, 2]` -> `[1, 2, 3]`:
    {
        var cxi_db = try CompilerDb.init(allocator);
        defer cxi_db.deinit();
        const pkg_dep = PackageId.fromInt(2);
        const lut_fid = FileId.fromInt(960);
        const app_fid = FileId.fromInt(961);

        const lut_v1 =
            "pub const LUT: [u32; _] = [1_u32, 2_u32];\n" ++
            "pub const FIXED: [u32; 2] = [1_u32, 2_u32];\n";
        const lut_v2 =
            "pub const LUT: [u32; _] = [1_u32, 2_u32, 3_u32];\n" ++
            "pub const FIXED: [u32; 2] = [9_u32, 8_u32];\n";
        const app_src = "use lut_pkg.LUT;\npub const COUNT: usize = LUT.len();\n";

        try cxi_db.setFilePackageId(lut_fid, pkg_dep);
        try cxi_db.setFilePath(lut_fid, "dep/src/lib.cx");
        _ = try cxi_db.setInput(lut_fid, lut_v1, .medium);
        try cxi_db.registerRootModule("lut_pkg", lut_fid);
        try cxi_db.registerPackageRootFile(pkg_dep, lut_fid);

        try cxi_db.setFilePackageId(app_fid, .root);
        try cxi_db.setFilePath(app_fid, "src/main.cx");
        _ = try cxi_db.setInput(app_fid, app_src, .low);

        const tree_v1 = try cxi_db.extractItemTree(lut_fid);
        const lut_sig_fp_v1 = tree_v1.entries[0].signature_fingerprint;
        const fixed_sig_fp_v1 = tree_v1.entries[1].signature_fingerprint;
        var cxi_v1 = try cxi_db.computePackageCxiSummary(allocator, pkg_dep, &.{lut_fid});
        defer cxi_v1.deinit(allocator);
        const count_v1 = try cxi_db.evalComptimeDef(DefId.init(app_fid, 1));
        try std.testing.expect(!count_v1.has_errors);
        try std.testing.expectEqual(@as(i128, 2), count_v1.value.int_val);

        _ = try cxi_db.setInput(lut_fid, lut_v2, .medium);
        const tree_v2 = try cxi_db.extractItemTree(lut_fid);
        var cxi_v2 = try cxi_db.computePackageCxiSummary(allocator, pkg_dep, &.{lut_fid});
        defer cxi_v2.deinit(allocator);
        const count_v2 = try cxi_db.evalComptimeDef(DefId.init(app_fid, 1));
        try std.testing.expect(!count_v2.has_errors);
        try std.testing.expectEqual(@as(i128, 3), count_v2.value.int_val);
        try std.testing.expect(!Fingerprint128.eql(lut_sig_fp_v1, tree_v2.entries[0].signature_fingerprint));
        try std.testing.expect(Fingerprint128.eql(fixed_sig_fp_v1, tree_v2.entries[1].signature_fingerprint));
        try std.testing.expect(!std.mem.eql(u8, &cxi_v1.cxi_blake3, &cxi_v2.cxi_blake3));
    }
}

// ------------ Edge-Case & Integration Regressions -------------

test "test_phase114h_cold_open_trait_codelens_rehash_across_24_modules" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ws_dir = try createTempWorkspaceDir(allocator, io, "cold_codelens");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"cold-codelens\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n" ++
            "[lsp]\ncode-lens-test-bench = true\n",
    );

    // Build `src/lib.cx` declaring `pub trait Digestible` and importing `24` cold sibling modules:
    var lib_buf: std.ArrayListUnmanaged(u8) = .empty;
    defer lib_buf.deinit(allocator);
    try lib_buf.appendSlice(allocator, "/# Cold-Open Trait CodeLens Rehash Stress Root\n\n");

    const sibling_count: usize = 24;
    for (0..sibling_count) |mod_idx| {
        const use_line = try std.fmt.allocPrint(allocator, "pub use ./mod_{d:0>2};\n", .{mod_idx});
        defer allocator.free(use_line);
        try lib_buf.appendSlice(allocator, use_line);

        const mod_rel = try std.fmt.allocPrint(allocator, "src/mod_{d:0>2}.cx", .{mod_idx});
        defer allocator.free(mod_rel);
        const mod_src = try std.fmt.allocPrint(
            allocator,
            "/# Cold Sibling Module #{d}\n\n" ++
                "use ./lib.Digestible;\n\n" ++
                "// ---------------------------------------- TYPES ----------------------------------------\n\n" ++
                "/| Implementor record #{d}.\n" ++
                "pub struct Node{d:0>2} {{\n" ++
                "    /| Tag payload.\n" ++
                "    pub tag: u64,\n" ++
                "}}\n\n" ++
                "// ------------------------------------- PUBLIC API --------------------------------------\n\n" ++
                "impl Digestible for Node{d:0>2} {{\n" ++
                "    /| Computes tag digest.\n" ++
                "    pub fn digest(&self): u64 => self.tag + {d}_u64;\n" ++
                "}}\n",
            .{ mod_idx, mod_idx, mod_idx, mod_idx, mod_idx },
        );
        defer allocator.free(mod_src);
        try writeWorkspaceFile(allocator, io, ws_dir, mod_rel, mod_src);
    }

    try lib_buf.appendSlice(
        allocator,
        "\n// ---------------------------------------- TYPES ----------------------------------------\n\n" ++
            "/| Trait whose implementations span 24 unparsed sibling modules.\n" ++
            "pub trait Digestible {\n" ++
            "    /| Returns a 64-bit digest.\n" ++
            "    fn digest(&self): u64;\n" ++
            "}\n",
    );
    try writeWorkspaceFile(allocator, io, ws_dir, "src/lib.cx", lib_buf.items);

    const ws_uri = try resolvePathToFileUri(allocator, io, ws_dir);
    defer allocator.free(ws_uri);
    const lib_disk = try std.fmt.allocPrint(allocator, "{s}/src/lib.cx", .{ws_dir});
    defer allocator.free(lib_disk);
    const lib_uri = try resolvePathToFileUri(allocator, io, lib_disk);
    defer allocator.free(lib_uri);

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{});
    defer session.deinit();
    session.bindInternalPointers();

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);
    {
        const init_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
                "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-8\"]}}}}}}}}",
            .{ws_uri},
        );
        defer allocator.free(init_req);
        try appendLspFrame(allocator, &inbound, init_req);
    }
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    // Open ONLY `src/lib.cx` (keeping all 24 sibling modules cold/unopened when `codeLens` fires):
    try appendDidOpenFrame(allocator, &inbound, lib_uri, 1, lib_buf.items);
    {
        const lens_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":40,\"method\":\"textDocument/codeLens\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{lib_uri},
        );
        defer allocator.free(lens_req);
        try appendLspFrame(allocator, &inbound, lens_req);
    }

    var outcome = try executeSessionTranscript(allocator, &session, inbound.items);
    defer outcome.deinit(allocator);

    const lens_frame = findFrameByIdFragment(outcome.frames, "\"id\":40").?;
    if (std.mem.indexOf(u8, lens_frame, "\"title\":\"24 implementations\"") == null) {
        std.debug.print("[cold_open_codelens] unexpected codeLens response:\n{s}\n", .{lens_frame});
    }
    try std.testing.expect(std.mem.indexOf(u8, lens_frame, "\"title\":\"24 implementations\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, lens_frame, "\"command\":\"corex.peekLocations\"") != null);
}

test "test_phase114h_linear_unpack_1m_o1_mir_blocks_and_100_lane_runtime_drops" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] Compile-time $O(1)$ MIR basic-block bound (`< 32` blocks, `0` OOM/hang) on `1_000_000` lanes:
    {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setTargetSpec(TargetSpec.host());

        const fid = FileId.fromInt(1100);
        const million_src =
            \\pub struct DropBox {
            \\    pub id: i64,
            \\}
            \\impl DropBox {
            \\    pub fn drop(&mut self) {
            \\        @drop_trace(self.id);
            \\    }
            \\}
            \\@linear
            \\pub struct HugeLinearPack {
            \\    pub token: i64,
            \\    pub slots: [DropBox; 1_000_000],
            \\}
            \\pub fn unpack_repeat(pack: own HugeLinearPack): i64 {
            \\    let HugeLinearPack { token, slots: [_; _] } = pack;
            \\    return token;
            \\}
            \\pub fn unpack_rest(pack: own HugeLinearPack): i64 {
            \\    let HugeLinearPack { token, slots: [..] } = pack;
            \\    return token;
            \\}
        ++ "\n";
        _ = try db.setInput(fid, million_src, .low);
        const tree = try db.extractItemTree(fid);

        var verified_fn_count: usize = 0;
        for (tree.entries) |entry| {
            if (entry.kind != .fn_decl) continue;
            const mir_body = (try db.buildDefMir(entry.def_id)).?;
            try std.testing.expect(mir_body.blocks.items.len < 32);
            const sast_res = try db.verifySastMir(entry.def_id);
            try std.testing.expect(sast_res.is_verified_sound);
            verified_fn_count += 1;
        }
        try std.testing.expectEqual(@as(usize, 2), verified_fn_count);
    }

    // [2] 4-tier runtime execution with `100 > 64` elements drops every element once across `[_; _]` & `[..]`:
    const runtime_100_src =
        \\/# 4-Tier Runtime Drop Loop Verification (`100 > 64` Elements)
        \\pub trait Drop {
        \\    fn drop(&mut self);
        \\}
        \\pub struct DropBox {
        \\    pub id: i64,
        \\}
        \\impl Drop for DropBox {
        \\    pub fn drop(&mut self) {
        \\        @drop_trace(self.id);
        \\    }
        \\}
        \\@linear
        \\pub struct Batch100 {
        \\    pub token: i32,
        \\    pub slots: [DropBox?; 100],
        \\}
        \\pub fn consume_repeat(pack: own Batch100): i32 {
        \\    let Batch100 { token, slots: [_; _] } = pack;
        \\    return token;
        \\}
        \\pub fn consume_rest(pack: own Batch100): i32 {
        \\    let Batch100 { token, slots: [..] } = pack;
        \\    return token;
        \\}
        \\pub fn make_populated(token_val: i32, base_id: i64): Batch100 {
        \\    var pack = Batch100 { token: token_val, slots: [.None; _] };
        \\    var i: usize = 0;
        \\    while i < 100 {
        \\        pack.slots[i] = .Some(DropBox { id: base_id + (i as% i64) });
        \\        i += 1;
        \\    }
        \\    return pack;
        \\}
        \\pub fn main(): i32 {
        \\    let first_tok = consume_repeat(own make_populated(15, 1000));
        \\    let second_tok = consume_rest(own make_populated(27, 2000));
        \\    return first_tok + second_tok;
        \\}
    ++ "\n";

    var report = try expectFourTierParity(allocator, io, "linear_drop_loop_100", runtime_100_src);
    defer report.deinit(allocator);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    try std.testing.expectEqual(@as(i64, 42), report.outcomes[0].return_scalar_i64);
    try std.testing.expectEqual(@as(usize, 200), report.outcomes[0].drop_trace.len);
    try std.testing.expectEqual(@as(i64, 1000), report.outcomes[0].drop_trace[0]);
    try std.testing.expectEqual(@as(i64, 1099), report.outcomes[0].drop_trace[99]);
    try std.testing.expectEqual(@as(i64, 2000), report.outcomes[0].drop_trace[100]);
    try std.testing.expectEqual(@as(i64, 2099), report.outcomes[0].drop_trace[199]);
}

test "test_phase114h_zero_repeat_place_and_discard_runs_drop_once" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const zero_repeat_src =
        \\/# `[DropTracker { … }; 0]` Place, Borrow & Discard Single-Drop Verification
        \\pub trait Drop {
        \\    fn drop(&mut self);
        \\}
        \\pub struct DropTracker {
        \\    pub id: i64,
        \\}
        \\impl Drop for DropTracker {
        \\    pub fn drop(&mut self) {
        \\        @drop_trace(self.id);
        \\    }
        \\}
        \\pub fn inspect_borrowed(empty_ref: &[DropTracker; 0]): usize => empty_ref.len();
        \\pub fn main(): i32 {
        \\    let direct_len: usize = [DropTracker { id: 101 }; 0].len();
        \\    let ref_call_len: usize = inspect_borrowed(&[DropTracker { id: 202 }; 0]);
        \\    let bound_ref: &[DropTracker; 0] = &[DropTracker { id: 303 }; 0];
        \\    let bound_len: usize = bound_ref.len();
        \\    _ = [DropTracker { id: 404 }; 0];
        \\    return (direct_len + ref_call_len + bound_len) as% i32;
        \\}
    ++ "\n";

    var report = try expectFourTierParity(allocator, io, "zero_repeat_drop", zero_repeat_src);
    defer report.deinit(allocator);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    try std.testing.expectEqual(@as(i64, 0), report.outcomes[0].return_scalar_i64);
    try std.testing.expectEqualSlices(
        i64,
        &[_]i64{ 101, 202, 303, 404 },
        report.outcomes[0].drop_trace,
    );
}

test "test_phase114h_autofix_and_array_walrus_scoping_regressions" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] `@deprecated(…, upgrade="use_port($0.port)")` on punned `use_cfg(cfg=)` -> `use_port(cfg.port)`:
    {
        const deprecated_pun_src =
            \\/# Deprecated Upgrade Template Expansion on Punned `use_cfg(cfg=)`
            \\
            \\/| Endpoint configuration.
            \\@derive(Copy)
            \\pub struct Cfg {
            \\    /| Active TCP port.
            \\    pub port: u16,
            \\}
            \\
            \\/| Replacement port consumer.
            \\pub fn use_port(port: u16, /): u16 => port;
            \\
            \\/| Deprecated wrapper forwarding `$0.port`.
            \\@deprecated(since="0.1.0", reason="pass port directly", upgrade="use_port($0.port)")
            \\pub fn use_cfg(*, cfg: Cfg): u16 => use_port(cfg.port);
            \\
            \\/| Caller passing punned `cfg=` (`$0` must expand to `cfg`, never `cfg=`).
            \\pub fn caller(cfg: Cfg, /): u16 => use_cfg(cfg=);
        ++ "\n";

        var upg_res = try upgrade_engine.upgradeSource(
            allocator,
            deprecated_pun_src,
            FileId.fromInt(1201),
            .{},
        );
        defer upg_res.deinit(allocator);
        try std.testing.expect(
            std.mem.indexOf(u8, upg_res.upgraded_source, "use_port(cfg.port)") != null,
        );
        try std.testing.expect(
            std.mem.indexOf(u8, upg_res.upgraded_source, "cfg=.port") == null,
        );

        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        const fid = try vfs_map.setOverlay("src/dep_pun.cx", deprecated_pun_src, .root);
        try db.setPackageSourceRoot(.root, "src");
        try mountRootSourceIntoDb(&db, &vfs_map, fid, "src/dep_pun.cx", deprecated_pun_src);
        try db.setExplicitLintTargetFiles(&.{fid});

        var fix_rep = try check_audit.applyCheckFixesOnDb(allocator, &db, .{
            .vfs = &vfs_map,
            .is_writing_to_disk = false,
            .candidate_files = &.{fid},
        });
        defer fix_rep.deinit(allocator);
        try std.testing.expect(!fix_rep.is_rolled_back);
        const fixed_dep = try db.getSourceText(fid);
        try std.testing.expect(std.mem.indexOf(u8, fixed_dep, "use_port(cfg.port)") != null);
        try std.testing.expect(std.mem.indexOf(u8, fixed_dep, "cfg=.port") == null);
    }

    // [2] `W0413` (`pass-by-value`) autofix on `sink(val=)` and `Wrap { val }` -> `sink(val=&val)` & `Wrap { val: &val }`:
    {
        const pass_by_val_src =
            \\/# `W0413` Pass-By-Value Autofix on Punned `sink(val=)` & Shorthand `Wrap { val }`
            \\
            \\/| Borrowed value wrapper.
            \\pub struct Wrap {
            \\    /| Shared reference field.
            \\    pub val: &u32,
            \\}
            \\
            \\/| External reference consumer keeping `&u32` ABI.
            \\@expect(W0413, reason="keep reference ABI boundary for forwarding test")
            \\pub fn sink(*, val: &u32): u32 => val.*;
            \\
            \\/| Private helper triggering `W0413` on `val: &u32`.
            \\fn relay(val: &u32, /): u32 {
            \\    let wrapped = Wrap { val };
            \\    return sink(val=) + wrapped.val.*;
            \\}
            \\
            \\/| Public caller invoking `relay`.
            \\pub fn entry(seed: u32, /): u32 => relay(&seed);
        ++ "\n";

        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setTargetSpec(TargetSpec.X86_64_LINUX_GNU);
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        const fid = try vfs_map.setOverlay("src/pass_by_val.cx", pass_by_val_src, .root);
        try db.setPackageSourceRoot(.root, "src");
        try mountRootSourceIntoDb(&db, &vfs_map, fid, "src/pass_by_val.cx", pass_by_val_src);
        try db.setExplicitLintTargetFiles(&.{fid});

        const pre_sink = try db.projectFileDiagnostics(fid);
        try std.testing.expect(sinkHasCode(pre_sink, .w0413_trivially_copy_pass_by_ref));

        var fix_rep = try check_audit.applyCheckFixesOnDb(allocator, &db, .{
            .vfs = &vfs_map,
            .is_writing_to_disk = false,
            .candidate_files = &.{fid},
        });
        defer fix_rep.deinit(allocator);
        try std.testing.expect(!fix_rep.is_rolled_back);

        const fixed_pbv = try db.getSourceText(fid);
        try std.testing.expect(std.mem.indexOf(u8, fixed_pbv, "fn relay(val: u32, /): u32") != null);
        try std.testing.expect(std.mem.indexOf(u8, fixed_pbv, "Wrap { val: &val }") != null);
        try std.testing.expect(std.mem.indexOf(u8, fixed_pbv, "sink(val=&val)") != null);

        const post_sink = try db.projectFileDiagnostics(fid);
        try std.testing.expectEqual(@as(u32, 0), post_sink.error_count);
        try std.testing.expectEqual(@as(u32, 0), post_sink.warning_count);
    }

    // [3] `W0201` (`non-canonical-case`) autofix on recursive `walk(depth - 1, badParam=)` & `f"{walk(0, badParam=)}"`:
    {
        const camel_param_src =
            \\/# `W0201` Recursive Punned Parameter Rename in AST & `f"…"` Holes
            \\
            \\/| Recursive walker with non-canonical camelCase parameter name.
            \\comptime fn walk(depth: u32, /, *, badParam: u32): u32 {
            \\    if depth == 0_u32 {
            \\        return badParam;
            \\    }
            \\    let hole_str: str = f"{walk(0_u32, badParam=)}";
            \\    return walk(depth - 1_u32, badParam=) + (hole_str.len() as% u32);
            \\}
            \\
            \\/| Entry point invoking `walk`.
            \\pub fn run_walk(): u32 => comptime walk(1_u32, badParam=5_u32);
        ++ "\n";

        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        const fid = try vfs_map.setOverlay("src/camel_pun.cx", camel_param_src, .root);
        try db.setPackageSourceRoot(.root, "src");
        try mountRootSourceIntoDb(&db, &vfs_map, fid, "src/camel_pun.cx", camel_param_src);
        try db.setExplicitLintTargetFiles(&.{fid});

        const pre_sink = try db.projectFileDiagnostics(fid);
        try std.testing.expect(sinkHasCode(pre_sink, .w0201_non_canonical_identifier_case));

        var fix_rep = try check_audit.applyCheckFixesOnDb(allocator, &db, .{
            .vfs = &vfs_map,
            .is_writing_to_disk = false,
            .candidate_files = &.{fid},
        });
        defer fix_rep.deinit(allocator);
        try std.testing.expect(!fix_rep.is_rolled_back);

        const fixed_camel = try db.getSourceText(fid);
        try std.testing.expect(std.mem.indexOf(u8, fixed_camel, "badParam") == null);
        try std.testing.expect(std.mem.indexOf(u8, fixed_camel, "bad_param: u32") != null);
        try std.testing.expect(std.mem.indexOf(u8, fixed_camel, "walk(depth - 1_u32, bad_param=)") != null);
        try std.testing.expect(std.mem.indexOf(u8, fixed_camel, "f\"{walk(0_u32, bad_param=)}\"") != null);

        const post_sink = try db.projectFileDiagnostics(fid);
        try std.testing.expectEqual(@as(u32, 0), post_sink.error_count);
        try std.testing.expectEqual(@as(u32, 0), post_sink.warning_count);
    }

    // [4] `let pair: [_; 2] = [(val := 10), val + 5];` scopes `val` inside `[…]`, & `[_?; 2] = [.None, .Some(42_u32)]`:
    {
        const array_walrus_src =
            \\/# Array-Scoped `:=` & `[_?; 2] = [.None, .Some(42_u32)]` 4-Tier Verification
            \\pub fn main(): i32 {
            \\    let pair: [_; 2] = [(val := 10_i32), val + 5_i32];
            \\    let opt_arr: [_?; 2] = [.None, .Some(42_u32)];
            \\    let second_opt: i32 = match opt_arr[1] {
            \\        .Some(inner_v) => inner_v as% i32,
            \\        .None => 0,
            \\    };
            \\    let first_bonus: i32 = if opt_arr[0] is .None => 3 else 0;
            \\    return pair[0] + pair[1] + second_opt + first_bonus;
            \\}
        ++ "\n";
        var report = try expectFourTierParity(allocator, io, "array_walrus_and_opt_hole", array_walrus_src);
        defer report.deinit(allocator);
        try std.testing.expect(!report.outcomes[0].has_trapped);
        try std.testing.expectEqual(@as(i64, 70), report.outcomes[0].return_scalar_i64);

        // Verify `val` does NOT leak outside `[(val := 10_i32), val + 5_i32];`:
        const leaked_scope_src =
            \\pub fn bad_leak(): i32 {
            \\    let pair: [_; 2] = [(val := 10_i32), val + 5_i32];
            \\    return pair[0] + val;
            \\}
        ++ "\n";
        var leak_res = try type_system.typecheckSource(allocator, FileId.fromInt(1205), leaked_scope_src);
        defer leak_res.deinit();
        try std.testing.expect(sinkHasCode(&leak_res.diagnostics, .e0403_unresolved_symbol));
    }
}

test "test_phase114h_lsp_pun_eq_rename_cross_file_sig_default_and_comment_guard" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] Direct `computeKwArgRenameEdit` unit check on `foo(param= /* keep */ old_loc)` -> `param`:
    {
        var arena = corex.BumpArena.init(allocator);
        defer arena.deinit();
        const sample = "foo(param= /* keep */ old_loc)";
        const key_start: u32 = @intCast(std.mem.indexOf(u8, sample, "param").?);
        const eq_start: u32 = key_start + 5;
        const rhs_start: u32 = @intCast(std.mem.indexOf(u8, sample, "old_loc").?);
        const edit_opt = try lsp_server.computeKwArgRenameEdit(
            arena.asAllocator(),
            .{
                .file_id = FileId.fromInt(1),
                .key_span = Span.init(FileId.fromInt(1), key_start, key_start + 5),
                .eq_span = Span.init(FileId.fromInt(1), eq_start, eq_start + 1),
                .rhs_span = Span.init(FileId.fromInt(1), rhs_start, rhs_start + 7),
                .current_param_name = "param",
                .current_local_name = "old_loc",
                .flags = .{
                    .is_punned = false,
                    .is_bare_ident_rhs = true,
                    .is_non_positional_only = true,
                },
                .has_interior_comment = true,
            },
            false,
            true,
            "param",
        );
        const edit = edit_opt.?;
        // Must replace ONLY `old_loc` (`[rhs_start .. rhs_start + 7)`), preserving ` /* keep */ `!
        try std.testing.expectEqual(rhs_start, edit.start_byte);
        try std.testing.expectEqual(rhs_start + 7, edit.end_byte);
        try std.testing.expectEqualStrings("param", edit.replacement);
    }

    // [2] Live `LspSession` verification for `=` pun rename in AST & `f"…"`, cross-file signature
    //     default `Cfg.make(timeout_ms=250_u32)`, and `F2` interior-comment preservation:
    const ws_dir = try createTempWorkspaceDir(allocator, io, "pun_eq_sig_default_lsp");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"lsp-dr34-pun-rename\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );

    const cfg_cx =
        \\/# Cross-File Signature-Default Keyword Argument Callee
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\
        \\/| Connection settings record.
        \\@derive(Copy)
        \\pub struct Cfg {
        \\    /| Request timeout in milliseconds.
        \\    pub timeout_ms: u32,
        \\}
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\
        \\impl Cfg {
        \\    /| Constructs a `Cfg` from keyword-only `timeout_ms`.
        \\    pub fn make(*, timeout_ms: u32 = 100_u32): Self => Self { timeout_ms };
        \\}
    ++ "\n";

    const client_cx =
        \\/# Client Module Exercising Punned `=` Rename, Cross-File Defaults & Comment Guards
        \\
        \\use ./cfg.Cfg;
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\
        \\/| Callee invoked via punned `loc=` in AST and `f"…"` holes.
        \\pub fn trace_at(*, loc: u32): u32 => loc + 1_u32;
        \\
        \\/| Callee invoked via punned `mut_loc=` to verify `var` vs `let` dual hover prefixes.
        \\pub fn trace_mut(*, mut_loc: u32): u32 => mut_loc;
        \\
        \\/| Formats punned `trace_at(loc=)` inside an `f"…"` interpolation hole.
        \\pub comptime fn format_hole(loc: u32, /): str => f"{trace_at(loc=)}";
        \\
        \\/| Helper for interior-comment local rename preservation.
        \\pub fn use_param(*, param: u32): u32 => param;
        \\
        \\/| Cross-file signature default calling `Cfg.make(timeout_ms=250_u32)`.
        \\pub fn connect(cfg: Cfg = Cfg.make(timeout_ms=250_u32), /): u32 {
        \\    let loc: u32 = cfg.timeout_ms;
        \\    let ast_pun: u32 = trace_at(loc=);
        \\    var mut_loc: u32 = 2_u32;
        \\    mut_loc += 1_u32;
        \\    let mut_pun: u32 = trace_mut(mut_loc=);
        \\    let hole_str: str = comptime format_hole(7_u32);
        \\    let old_loc: u32 = 9_u32;
        \\    let kept: u32 = use_param(
        \\        param= // keep comment
        \\        old_loc,
        \\    );
        \\    return ast_pun + mut_pun + (hole_str.len() as% u32) + kept;
        \\}
    ++ "\n";

    try writeWorkspaceFile(allocator, io, ws_dir, "src/cfg.cx", cfg_cx);
    try writeWorkspaceFile(allocator, io, ws_dir, "src/client.cx", client_cx);

    const ws_uri = try resolvePathToFileUri(allocator, io, ws_dir);
    defer allocator.free(ws_uri);
    const cfg_disk = try std.fmt.allocPrint(allocator, "{s}/src/cfg.cx", .{ws_dir});
    defer allocator.free(cfg_disk);
    const cfg_uri = try resolvePathToFileUri(allocator, io, cfg_disk);
    defer allocator.free(cfg_uri);
    const client_disk = try std.fmt.allocPrint(allocator, "{s}/src/client.cx", .{ws_dir});
    defer allocator.free(client_disk);
    const client_uri = try resolvePathToFileUri(allocator, io, client_disk);
    defer allocator.free(client_uri);

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{});
    defer session.deinit();
    session.bindInternalPointers();

    const ast_pun_key_pos = locateUtf8Offset(client_cx, "trace_at(loc=);", "trace_at(".len + 1);
    const ast_pun_eq_pos = locateUtf8Offset(client_cx, "trace_at(loc=);", "trace_at(loc".len);
    const mut_pun_key_pos = locateUtf8Offset(client_cx, "trace_mut(mut_loc=);", "trace_mut(".len + 1);
    const hole_pun_eq_pos = locateUtf8Offset(client_cx, "f\"{trace_at(loc=)}\"", "f\"{trace_at(loc".len);
    const timeout_param_pos = locateUtf8Offset(cfg_cx, "timeout_ms: u32 = 100_u32", 3);
    const old_loc_decl_pos = locateUtf8Offset(client_cx, "let old_loc: u32", "let ".len + 2);

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);
    {
        const init_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
                "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-8\"]}}}}}}}}",
            .{ws_uri},
        );
        defer allocator.free(init_req);
        try appendLspFrame(allocator, &inbound, init_req);
    }
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    try appendDidOpenFrame(allocator, &inbound, cfg_uri, 1, cfg_cx);
    try appendDidOpenFrame(allocator, &inbound, client_uri, 1, client_cx);

    const reqs = [_][]u8{
        // `prepareRename` & `rename` directly on `=` of `trace_at(loc=);`:
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":50,\"method\":\"textDocument/prepareRename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ client_uri, ast_pun_eq_pos.line, ast_pun_eq_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":51,\"method\":\"textDocument/rename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"newName\":\"call_site\"}}}}",
            .{ client_uri, ast_pun_eq_pos.line, ast_pun_eq_pos.character },
        ),
        // `prepareRename` & `rename` directly on `=` of `f"{trace_at(loc=)}"`:
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":52,\"method\":\"textDocument/prepareRename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ client_uri, hole_pun_eq_pos.line, hole_pun_eq_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":53,\"method\":\"textDocument/rename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"newName\":\"call_site\"}}}}",
            .{ client_uri, hole_pun_eq_pos.line, hole_pun_eq_pos.character },
        ),
        // Cross-file `references` & `rename` on `Cfg.make` parameter `timeout_ms`:
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":54,\"method\":\"textDocument/references\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"context\":{{\"includeDeclaration\":false}}}}}}",
            .{ cfg_uri, timeout_param_pos.line, timeout_param_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":55,\"method\":\"textDocument/rename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"newName\":\"deadline_ms\"}}}}",
            .{ cfg_uri, timeout_param_pos.line, timeout_param_pos.character },
        ),
        // `rename` on `old_loc` -> `param` across `param= // keep comment\n old_loc`:
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":56,\"method\":\"textDocument/rename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"newName\":\"param\"}}}}",
            .{ client_uri, old_loc_decl_pos.line, old_loc_decl_pos.character },
        ),
        // Dual pun hover `let` vs `var` binding prefix regression checks:
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":57,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ client_uri, ast_pun_key_pos.line, ast_pun_key_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":58,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ client_uri, mut_pun_key_pos.line, mut_pun_key_pos.character },
        ),
    };
    defer for (reqs) |req_buf| allocator.free(req_buf);
    for (reqs) |req_buf| {
        try appendLspFrame(allocator, &inbound, req_buf);
    }

    var outcome = try executeSessionTranscript(allocator, &session, inbound.items);
    defer outcome.deinit(allocator);

    // Verify `prepareRename` & `rename` on `=` in both normal AST and `f"…"`:
    const prep_ast = findFrameByIdFragment(outcome.frames, "\"id\":50").?;
    const ren_ast = findFrameByIdFragment(outcome.frames, "\"id\":51").?;
    const prep_hole = findFrameByIdFragment(outcome.frames, "\"id\":52").?;
    const ren_hole = findFrameByIdFragment(outcome.frames, "\"id\":53").?;
    try std.testing.expect(std.mem.indexOf(u8, prep_ast, "\"placeholder\":\"loc\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, prep_hole, "\"placeholder\":\"loc\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, ren_ast, "\"newText\":\"call_site=loc\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, ren_hole, "\"newText\":\"call_site=loc\"") != null);

    // Verify cross-file signature default `Cfg.make(timeout_ms=250_u32)` hit in `references` & `rename`:
    const refs_timeout = findFrameByIdFragment(outcome.frames, "\"id\":54").?;
    const ren_timeout = findFrameByIdFragment(outcome.frames, "\"id\":55").?;
    const connect_sig_pos = locateUtf8Offset(client_cx, "pub fn connect(cfg: Cfg = Cfg.make(timeout_ms=250_u32)", 0);
    var want_line_buf: [64]u8 = undefined;
    const want_sig_line = try std.fmt.bufPrint(&want_line_buf, "\"line\":{d}", .{connect_sig_pos.line});
    try std.testing.expect(std.mem.indexOf(u8, refs_timeout, client_uri) != null);
    try std.testing.expect(std.mem.indexOf(u8, refs_timeout, want_sig_line) != null);
    try std.testing.expect(std.mem.indexOf(u8, ren_timeout, client_uri) != null);
    try std.testing.expect(std.mem.indexOf(u8, ren_timeout, want_sig_line) != null);
    try std.testing.expect(std.mem.indexOf(u8, ren_timeout, "\"newText\":\"deadline_ms\"") != null);

    // Verify `old_loc` -> `param` replaces `old_loc` on its line without deleting `// keep comment`:
    const ren_comment_guard = findFrameByIdFragment(outcome.frames, "\"id\":56").?;
    try std.testing.expect(std.mem.indexOf(u8, ren_comment_guard, "\"newText\":\"\"") == null);
    try std.testing.expect(std.mem.indexOf(u8, ren_comment_guard, "\"newText\":\"param\"") != null);

    // Verify punned dual hover renders `let loc: u32` for `let` bindings and `var mut_loc: u32` for `var` bindings:
    const let_hover = findFrameByIdFragment(outcome.frames, "\"id\":57").?;
    const var_hover = findFrameByIdFragment(outcome.frames, "\"id\":58").?;
    try std.testing.expect(std.mem.indexOf(u8, let_hover, "// local\\nlet loc: u32") != null);
    try std.testing.expect(std.mem.indexOf(u8, var_hover, "// local\\nvar mut_loc: u32") != null);
}

test "test_phase114h_stdlib_math_incremental_did_change_cutoff" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{ .is_internal_core = true });
    defer session.deinit();
    session.bindInternalPointers();

    const math_src = try std.Io.Dir.cwd().readFileAlloc(
        io,
        "stdlib/cx/math.cx",
        allocator,
        .limited(4 * 1024 * 1024),
    );
    defer allocator.free(math_src);
    const needle = "fn ln_f64(x: f64, /): f64 {";
    const needle_idx = std.mem.indexOf(u8, math_src, needle).?;
    const broken_src = try std.fmt.allocPrint(
        allocator,
        "{s}fn ln_f64(x, /): f64 {{{s}",
        .{ math_src[0..needle_idx], math_src[needle_idx + needle.len ..] },
    );
    defer allocator.free(broken_src);

    const root_uri = try resolvePathToFileUri(allocator, io, ".");
    defer allocator.free(root_uri);
    const math_uri = try resolvePathToFileUri(allocator, io, "stdlib/cx/math.cx");
    defer allocator.free(math_uri);

    const sendFrameAndCollect = struct {
        fn run(
            alloc: std.mem.Allocator,
            sess: *lsp_server.LspSession,
            json_body: []const u8,
        ) !LspTranscriptOutcome {
            var frame_buf: std.ArrayListUnmanaged(u8) = .empty;
            defer frame_buf.deinit(alloc);
            try appendLspFrame(alloc, &frame_buf, json_body);
            return executeSessionTranscript(alloc, sess, frame_buf.items);
        }
    }.run;

    const buildFullDidChangeJson = struct {
        fn build(
            alloc: std.mem.Allocator,
            uri_str: []const u8,
            ver_num: i64,
            src_text: []const u8,
        ) ![]u8 {
            var msg_alloc = std.Io.Writer.Allocating.init(alloc);
            errdefer msg_alloc.deinit();
            try msg_alloc.writer.writeAll(
                "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":",
            );
            try writeEscapedJsonString(&msg_alloc.writer, uri_str);
            try msg_alloc.writer.print(",\"version\":{d}}},\"contentChanges\":[{{\"text\":", .{ver_num});
            try writeEscapedJsonString(&msg_alloc.writer, src_text);
            try msg_alloc.writer.writeAll("}]}}");
            return msg_alloc.toOwnedSlice();
        }
    }.build;

    const init_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
            "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-16\"]}}}}}}}}",
        .{root_uri},
    );
    defer allocator.free(init_req);
    {
        var init_out = try sendFrameAndCollect(allocator, &session, init_req);
        defer init_out.deinit(allocator);
        var ready_out = try sendFrameAndCollect(
            allocator,
            &session,
            "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}",
        );
        defer ready_out.deinit(allocator);
    }

    // [1] Cold `didOpen` of `stdlib/cx/math.cx` publishes `0` diagnostics without sweeping 43 sibling stdlib bodies:
    {
        var open_buf: std.ArrayListUnmanaged(u8) = .empty;
        defer open_buf.deinit(allocator);
        try appendDidOpenFrame(allocator, &open_buf, math_uri, 1, math_src);
        var open_out = try executeSessionTranscript(allocator, &session, open_buf.items);
        defer open_out.deinit(allocator);
        try std.testing.expectEqual(@as(usize, 1), open_out.frames.len);
        try std.testing.expect(std.mem.indexOf(u8, open_out.frames[0], "\"diagnostics\":[]") != null);
        try std.testing.expect(
            session.db.telemetry.stage_executions[@intFromEnum(corex.query_db.QueryStage.typecheck_body)] < 350,
        );
    }

    // [2] Identical full-document `didChange` (`range == null`) is a zero-query no-op:
    {
        const pre_rev = session.db.current_revision;
        const noop_v2 = try buildFullDidChangeJson(allocator, math_uri, 2, math_src);
        defer allocator.free(noop_v2);
        var noop_out = try sendFrameAndCollect(allocator, &session, noop_v2);
        defer noop_out.deinit(allocator);
        try std.testing.expectEqual(pre_rev, session.db.current_revision);
    }

    // [3] Full-document `didChange` break (`fn ln_f64(x, /)`) synthesizes `EditRange` and avoids 43-sibling body sweep:
    {
        const pre_tc = session.db.telemetry.stage_executions[@intFromEnum(corex.query_db.QueryStage.typecheck_body)];
        const break_v3 = try buildFullDidChangeJson(allocator, math_uri, 3, broken_src);
        defer allocator.free(break_v3);
        var break_out = try sendFrameAndCollect(allocator, &session, break_v3);
        defer break_out.deinit(allocator);
        try std.testing.expectEqual(@as(usize, 1), break_out.frames.len);
        try std.testing.expect(std.mem.indexOf(u8, break_out.frames[0], "\"diagnostics\":[]") == null);
        const post_tc = session.db.telemetry.stage_executions[@intFromEnum(corex.query_db.QueryStage.typecheck_body)];
        try std.testing.expect((post_tc - pre_tc) < 350);
    }

    // [4] Full-document `didChange` restore (`fn ln_f64(x: f64, /)`) clears diagnostics back to `0` without sibling sweep:
    {
        const pre_tc = session.db.telemetry.stage_executions[@intFromEnum(corex.query_db.QueryStage.typecheck_body)];
        const restore_v4 = try buildFullDidChangeJson(allocator, math_uri, 4, math_src);
        defer allocator.free(restore_v4);
        var restore_out = try sendFrameAndCollect(allocator, &session, restore_v4);
        defer restore_out.deinit(allocator);
        try std.testing.expectEqual(@as(usize, 1), restore_out.frames.len);
        try std.testing.expect(std.mem.indexOf(u8, restore_out.frames[0], "\"diagnostics\":[]") != null);
        const post_tc = session.db.telemetry.stage_executions[@intFromEnum(corex.query_db.QueryStage.typecheck_body)];
        try std.testing.expect((post_tc - pre_tc) < 350);
    }
}

test "test_phase114h_single_lane_repeat_pattern_binding_without_false_e0234" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const single_lane_src =
        \\/# Single-Element Repeat Pattern Binding Verification (`let [val; 1]` & `let [val; _]`)
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\
        \\/| Unpacks a 1-element array via explicit repeat count `let [val; 1] = one;`.
        \\pub fn unpack_explicit(one: [i32; 1], /): i32 {
        \\    let [val; 1] = one;
        \\    return val;
        \\}
        \\
        \\/| Unpacks a 1-element array via inferred repeat count `let [val; _] = one;`.
        \\pub fn unpack_inferred(one: [i32; 1], /): i32 {
        \\    let [val; _] = one;
        \\    return val;
        \\}
        \\
        \\/| Unpacks a 1-element optional array via `match` `[.Some(val); _]`.
        \\pub fn unpack_opt(one: [i32?; 1], /): i32 => match one {
        \\    [.Some(val); _] => val,
        \\    [.None; 1] => 0,
        \\};
        \\
        \\/| Entry point verified across `CompilerDb` lints and all 4 execution tiers.
        \\pub fn main(): i32 {
        \\    return unpack_explicit([19_i32]) + unpack_inferred([23_i32]) + unpack_opt([.Some(8_i32)]);
        \\}
    ++ "\n";

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);
    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    try assertZeroDiagnosticsOnDb(
        allocator,
        &db,
        &vfs_map,
        FileId.fromInt(1300),
        "single_lane_repeat_pat",
        single_lane_src,
    );

    var report = try expectFourTierParity(allocator, io, "single_lane_repeat_pat", single_lane_src);
    defer report.deinit(allocator);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    try std.testing.expectEqual(@as(i64, 50), report.outcomes[0].return_scalar_i64);
}

test "test_phase114h_own_and_out_param_violations_suppress_false_w0202_pun_lint" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const own_missing_src =
        \\/# Missing `own` Call-Site Modifier Must Not Emit False `W0202` `buf=` Pun Lint
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\
        \\/| Non-`Copy` buffer record requiring explicit `own` transfer.
        \\pub struct Buffer {
        \\    /| Byte capacity.
        \\    pub cap: usize,
        \\}
        \\
        \\impl Buffer {
        \\    /| Releases `Buffer` resources so `Buffer` is non-`Copy`.
        \\    pub fn drop(&mut self) {
        \\        @drop_trace(self.cap as% i64);
        \\    }
        \\}
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\
        \\/| Consumes `buf` by value.
        \\pub fn push_buf(*, buf: own Buffer): usize => buf.cap;
        \\
        \\/| Omits `own` on `push_buf(buf=buf)` (`E0420` expected, `0` `W0202`).
        \\pub fn bad_own_caller(): usize {
        \\    let buf = Buffer { cap: 64_usize };
        \\    return push_buf(buf=buf);
        \\}
    ++ "\n";

    const out_missing_src =
        \\/# Missing `&out` Call-Site Modifier Must Not Emit False `W0202` `buf=` Pun Lint
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\
        \\/| Writes into an out-parameter slot.
        \\pub fn read_into(*, buf: &out u32) {
        \\    buf.* = 99_u32;
        \\}
        \\
        \\/| Omits `&out` on `read_into(buf=buf)` (`E0422` expected, `0` `W0202`).
        \\pub fn bad_out_caller(): u32 {
        \\    var buf: u32 = 0_u32;
        \\    read_into(buf=buf);
        \\    return buf;
        \\}
    ++ "\n";

    var tc_own = try type_system.typecheckSource(allocator, FileId.fromInt(1310), own_missing_src);
    defer tc_own.deinit();
    try std.testing.expect(sinkHasCode(&tc_own.diagnostics, .e0420_missing_call_site_own));
    try std.testing.expect(!sinkHasCode(&tc_own.diagnostics, .w0202_non_idiomatic_construct));

    var tc_out = try type_system.typecheckSource(allocator, FileId.fromInt(1311), out_missing_src);
    defer tc_out.deinit();
    try std.testing.expect(sinkHasCode(&tc_out.diagnostics, .e0422_out_param_contract_violation));
    try std.testing.expect(!sinkHasCode(&tc_out.diagnostics, .w0202_non_idiomatic_construct));

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    try db.setPackageSourceRoot(.root, "src");

    const own_fid = try vfs_map.setOverlay("src/own_no_w0202.cx", own_missing_src, .root);
    try mountRootSourceIntoDb(&db, &vfs_map, own_fid, "src/own_no_w0202.cx", own_missing_src);
    const out_fid = try vfs_map.setOverlay("src/out_no_w0202.cx", out_missing_src, .root);
    try mountRootSourceIntoDb(&db, &vfs_map, out_fid, "src/out_no_w0202.cx", out_missing_src);
    try db.setExplicitLintTargetFiles(&.{ own_fid, out_fid });

    const own_proj = try db.projectFileDiagnostics(own_fid);
    try std.testing.expect(sinkHasCode(own_proj, .e0420_missing_call_site_own));
    try std.testing.expect(!sinkHasCode(own_proj, .w0202_non_idiomatic_construct));

    const out_proj = try db.projectFileDiagnostics(out_fid);
    try std.testing.expect(sinkHasCode(out_proj, .e0422_out_param_contract_violation));
    try std.testing.expect(!sinkHasCode(out_proj, .w0202_non_idiomatic_construct));
}

test "test_phase114h_generic_default_param_inferred_array_repeat_val_and_ref" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const generic_default_src =
        \\/# Generic Default Parameters with Inferred-Length `[.None; _]` & `&[.None; _]`
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\
        \\/| Non-`Copy` slot payload exercising non-trivial `[T?; 4] = [.None; _]` instantiation.
        \\pub struct SlotItem {
        \\    /| Payload tag.
        \\    pub code: i32,
        \\}
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\
        \\/| Counts populated lanes in a by-value `[T?; 4] = [.None; _]` default parameter.
        \\pub fn init[T](slots: [T?; 4] = [.None; _]): i32 {
        \\    var count: i32 = 0;
        \\    var i: usize = 0;
        \\    while i < 4 {
        \\        if slots[i] is .Some(_) {
        \\            count += 1;
        \\        }
        \\        i += 1;
        \\    }
        \\    return count;
        \\}
        \\
        \\/| Counts populated lanes in a borrowed `&[T?; 4] = &[.None; _]` default parameter.
        \\pub fn init_ref[T](slots: &[T?; 4] = &[.None; _]): i32 {
        \\    var count: i32 = 0;
        \\    var i: usize = 0;
        \\    while i < 4 {
        \\        if slots[i] is .Some(_) {
        \\            count += 1;
        \\        }
        \\        i += 1;
        \\    }
        \\    return count;
        \\}
        \\
        \\/| Exercises omitted defaults and explicit arguments across scalar and non-`Copy` `T`.
        \\pub fn main(): i32 {
        \\    let empty_u32: i32 = init[u32]();
        \\    let empty_item: i32 = init[SlotItem]();
        \\    let empty_ref_u64: i32 = init_ref[u64]();
        \\    let empty_ref_item: i32 = init_ref[SlotItem]();
        \\    let custom_arr: [u32?; 4] = [.Some(10_u32), .None, .Some(20_u32), .None];
        \\    let filled_val: i32 = init[u32](slots=[.None, .Some(7_u32), .None, .None]);
        \\    let filled_ref: i32 = init_ref[u32](slots=&custom_arr);
        \\    return (empty_u32 + empty_item + empty_ref_u64 + empty_ref_item) * 100 + filled_ref * 10 + filled_val;
        \\}
    ++ "\n";

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);
    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    try assertZeroDiagnosticsOnDb(
        allocator,
        &db,
        &vfs_map,
        FileId.fromInt(1320),
        "generic_default_repeat_hole",
        generic_default_src,
    );

    var report = try expectFourTierParity(
        allocator,
        io,
        "generic_default_repeat_hole",
        generic_default_src,
    );
    defer report.deinit(allocator);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    try std.testing.expectEqual(@as(i64, 21), report.outcomes[0].return_scalar_i64);
}

test "test_phase114h_incremental_lower_def_hir_early_cutoff_on_repeat_pat_mutation" {
    const allocator = std.testing.allocator;

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());

    const fid = FileId.fromInt(1330);
    const fn_def = DefId.init(fid, 0);
    const probe_four_def = DefId.init(fid, 1);
    const probe_two_def = DefId.init(fid, 2);
    const hir_query_key = corex.QueryKey.forDef(.lower_def_hir, fn_def).asU64();

    const src_v1 =
        \\pub comptime fn classify_pat(view: &[u8], /): i32 {
        \\    return match view {
        \\        [0_u8; 4] => 40,
        \\        [0_u8; 2] => 20,
        \\        _ => 99,
        \\    };
        \\}
        \\pub const PROBE_FOUR: i32 = classify_pat(&[0_u8, 0_u8, 0_u8, 0_u8]);
        \\pub const PROBE_TWO: i32 = classify_pat(&[1_u8, 1_u8]);
    ++ "\n";

    const src_v2 =
        \\pub comptime fn classify_pat(view: &[u8], /): i32 {
        \\    return match view {
        \\        [0_u8; 8] => 40,
        \\        [0_u8; 2] => 20,
        \\        _ => 99,
        \\    };
        \\}
        \\pub const PROBE_FOUR: i32 = classify_pat(&[0_u8, 0_u8, 0_u8, 0_u8]);
        \\pub const PROBE_TWO: i32 = classify_pat(&[1_u8, 1_u8]);
    ++ "\n";

    const src_v3 =
        \\pub comptime fn classify_pat(view: &[u8], /): i32 {
        \\    return match view {
        \\        [0_u8; 8] => 40,
        \\        [1_u8; 2] => 20,
        \\        _ => 99,
        \\    };
        \\}
        \\pub const PROBE_FOUR: i32 = classify_pat(&[0_u8, 0_u8, 0_u8, 0_u8]);
        \\pub const PROBE_TWO: i32 = classify_pat(&[1_u8, 1_u8]);
    ++ "\n";

    try db.setFilePackageId(fid, .root);
    try db.setFilePath(fid, "src/hir_pat_cutoff.cx");

    // [1] Revision 1 (`[0_u8; 4]` & `[0_u8; 2]`):
    _ = try db.setInput(fid, src_v1, .low);
    _ = try db.lowerDefHir(fn_def);
    const hir_fp_v1 = db.memos.get(hir_query_key).?.output_fingerprint;
    const mir_fp_v1 = (try db.buildDefMirArtifact(fn_def)).mir_fingerprint;
    try std.testing.expectEqual(@as(i128, 40), (try db.evalComptimeDef(probe_four_def)).value.int_val);
    try std.testing.expectEqual(@as(i128, 99), (try db.evalComptimeDef(probe_two_def)).value.int_val);

    // [2] Revision 2 (`[0_u8; 4]` -> `[0_u8; 8]` repeat count change invalidates `lowerDefHir` & `buildDefMir`):
    _ = try db.setInput(fid, src_v2, .low);
    _ = try db.lowerDefHir(fn_def);
    const hir_fp_v2 = db.memos.get(hir_query_key).?.output_fingerprint;
    const mir_fp_v2 = (try db.buildDefMirArtifact(fn_def)).mir_fingerprint;
    try std.testing.expect(!Fingerprint128.eql(hir_fp_v1, hir_fp_v2));
    try std.testing.expect(!Fingerprint128.eql(mir_fp_v1, mir_fp_v2));
    try std.testing.expectEqual(@as(i128, 99), (try db.evalComptimeDef(probe_four_def)).value.int_val);
    try std.testing.expectEqual(@as(i128, 99), (try db.evalComptimeDef(probe_two_def)).value.int_val);

    // [3] Revision 3 (`[0_u8; 2]` -> `[1_u8; 2]` sub-pattern change invalidates `lowerDefHir` & `buildDefMir`):
    _ = try db.setInput(fid, src_v3, .low);
    _ = try db.lowerDefHir(fn_def);
    const hir_fp_v3 = db.memos.get(hir_query_key).?.output_fingerprint;
    const mir_fp_v3 = (try db.buildDefMirArtifact(fn_def)).mir_fingerprint;
    try std.testing.expect(!Fingerprint128.eql(hir_fp_v2, hir_fp_v3));
    try std.testing.expect(!Fingerprint128.eql(mir_fp_v2, mir_fp_v3));
    try std.testing.expectEqual(@as(i128, 99), (try db.evalComptimeDef(probe_four_def)).value.int_val);
    try std.testing.expectEqual(@as(i128, 20), (try db.evalComptimeDef(probe_two_def)).value.int_val);
}

test "test_phase114h_lsp_ranged_did_change_break_and_restore_dr34_resilience" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ws_dir = try createTempWorkspaceDir(allocator, io, "did_change_dr34");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"lsp-phase114h-inc\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );

    const base_cx =
        \\/# Incremental `didChange` Break-and-Restore Fixture for `DR-34` Constructs
        \\/#
        \\/# Exercises `loc=`, `[u32; _]`, `@std_cap_boundary(emits=[fs])` with `use cx/fs;`, and `f"{call(key=)}"`.
        \\
        \\use cx/fs;
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\
        \\/| Alias referencing imported filesystem module namespace.
        \\pub type ProbeFsErr = fs.FsError;
        \\
        \\// --------------------------------------- CONSTS ----------------------------------------
        \\
        \\/| Inferred-length constant lookup table edited via ranged deltas.
        \\pub const LUT_WORDS: [u32; _] = [10_u32, 20_u32, 30_u32];
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\
        \\/| Boundary helper exercising capability-atom hover alongside `cx/fs`.
        \\@std_cap_boundary(emits=[fs])
        \\pub fn boundary_step(*, loc: u32, key: u32 = 5_u32): u32 => loc + key + LUT_WORDS[0_usize];
        \\
        \\/| Formats punned keyword calls inside a compile-time interpolation hole.
        \\pub comptime fn render_step(loc: u32, key: u32, /): str => f"{boundary_step(loc=, key=)}";
        \\
        \\/| Forwards punned keyword arguments at expression and format-hole sites.
        \\pub fn run_probe(loc: u32, /): usize {
        \\    return (boundary_step(loc=) as usize) + (comptime render_step(3_u32, 7_u32)).len();
        \\}
    ++ "\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/lib.cx", base_cx);

    const ws_uri = try resolvePathToFileUri(allocator, io, ws_dir);
    defer allocator.free(ws_uri);
    const lib_disk = try std.fmt.allocPrint(allocator, "{s}/src/lib.cx", .{ws_dir});
    defer allocator.free(lib_disk);
    const lib_uri = try resolvePathToFileUri(allocator, io, lib_disk);
    defer allocator.free(lib_uri);

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{ .is_internal_core = true });
    defer session.deinit();
    session.bindInternalPointers();

    const fs_cap_pos = locateUtf8Offset(
        base_cx,
        "\n@std_cap_boundary(emits=[fs])",
        "\n@std_cap_boundary(emits=[".len,
    );
    const hole_key_eq_pos = locateUtf8Offset(
        base_cx,
        "f\"{boundary_step(loc=, key=)}\"",
        "f\"{boundary_step(loc=, key=".len,
    );

    // [1] Open clean v1 baseline and confirm `0` diagnostics, `@std_cap_boundary(emits=[fs])` hover, and `=` hole trigger:
    var open_turn: std.ArrayListUnmanaged(u8) = .empty;
    defer open_turn.deinit(allocator);
    {
        const init_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
                "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-8\"]}}}}}}}}",
            .{ws_uri},
        );
        defer allocator.free(init_req);
        try appendLspFrame(allocator, &open_turn, init_req);
    }
    try appendLspFrame(allocator, &open_turn, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    try appendDidOpenFrame(allocator, &open_turn, lib_uri, 1, base_cx);
    {
        const cap_hover_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ lib_uri, fs_cap_pos.line, fs_cap_pos.character },
        );
        defer allocator.free(cap_hover_req);
        try appendLspFrame(allocator, &open_turn, cap_hover_req);

        const hole_comp_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/completion\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"context\":{{\"triggerKind\":2,\"triggerCharacter\":\"=\"}}}}}}",
            .{ lib_uri, hole_key_eq_pos.line, hole_key_eq_pos.character },
        );
        defer allocator.free(hole_comp_req);
        try appendLspFrame(allocator, &open_turn, hole_comp_req);
    }

    var out_open = try executeSessionTranscript(allocator, &session, open_turn.items);
    defer out_open.deinit(allocator);
    const open_pub_diag = findLastPublishDiagnosticsForUri(out_open.frames, lib_uri).?;
    if (std.mem.indexOf(u8, open_pub_diag, "\"diagnostics\":[]") == null) {
        std.debug.print("unexpected clean v1 diagnostics:\n{s}\n", .{open_pub_diag});
    }
    try std.testing.expect(std.mem.indexOf(u8, open_pub_diag, "\"diagnostics\":[]") != null);

    const open_cap_hover = findFrameByIdFragment(out_open.frames, "\"id\":2").?;
    try std.testing.expect(std.mem.indexOf(u8, open_cap_hover, "\"result\":null") == null);
    try std.testing.expect(std.mem.indexOf(u8, open_cap_hover, "fs") != null);
    try std.testing.expect(findFrameByIdFragment(out_open.frames, "\"id\":3") != null);

    // [2] Ranged break-and-restore across `boundary_step(loc=)` -> `loc:` and `[u32; _]` -> `[u32; ]`:
    const RangedCycle = struct {
        needle: []const u8,
        broken_replacement: []const u8,
    };
    const cycles = [_]RangedCycle{
        .{
            .needle = "boundary_step(loc=)",
            .broken_replacement = "boundary_step(loc:)",
        },
        .{
            .needle = "LUT_WORDS: [u32; _]",
            .broken_replacement = "LUT_WORDS: [u32; ]",
        },
    };

    var doc_ver: i64 = 2;
    for (cycles, 0..) |cycle, cycle_idx| {
        const start_pos = locateUtf8Offset(base_cx, cycle.needle, 0);
        const end_pos = locateUtf8Offset(base_cx, cycle.needle, cycle.needle.len);
        const broken_end_pos = LineChar{
            .line = start_pos.line,
            .character = start_pos.character + @as(u32, @intCast(cycle.broken_replacement.len)),
        };

        var break_turn: std.ArrayListUnmanaged(u8) = .empty;
        defer break_turn.deinit(allocator);
        try appendRangedDidChangeFrame(
            allocator,
            &break_turn,
            lib_uri,
            doc_ver,
            start_pos,
            end_pos,
            cycle.broken_replacement,
        );
        doc_ver += 1;

        const base_id = 100 + @as(u32, @intCast(cycle_idx * 10));
        const break_reqs = [_][]u8{
            try std.fmt.allocPrint(
                allocator,
                "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/semanticTokens/full\"," ++
                    "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
                .{ base_id, lib_uri },
            ),
            try std.fmt.allocPrint(
                allocator,
                "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/hover\",\"params\":{{" ++
                    "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
                .{ base_id + 1, lib_uri, fs_cap_pos.line, fs_cap_pos.character },
            ),
            try std.fmt.allocPrint(
                allocator,
                "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/completion\",\"params\":{{" ++
                    "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                    "\"context\":{{\"triggerKind\":2,\"triggerCharacter\":\"=\"}}}}}}",
                .{ base_id + 2, lib_uri, hole_key_eq_pos.line, hole_key_eq_pos.character },
            ),
        };
        defer for (break_reqs) |req_buf| allocator.free(req_buf);
        for (break_reqs) |req_buf| {
            try appendLspFrame(allocator, &break_turn, req_buf);
        }

        var out_break = try executeSessionTranscript(allocator, &session, break_turn.items);
        defer out_break.deinit(allocator);
        const broken_pub = findLastPublishDiagnosticsForUri(out_break.frames, lib_uri).?;
        try std.testing.expect(std.mem.indexOf(u8, broken_pub, "\"diagnostics\":[]") == null);

        var id_buf: [24]u8 = undefined;
        try std.testing.expect(
            findFrameByIdFragment(out_break.frames, try std.fmt.bufPrint(&id_buf, "\"id\":{d}", .{base_id})) != null,
        );
        try std.testing.expect(
            findFrameByIdFragment(out_break.frames, try std.fmt.bufPrint(&id_buf, "\"id\":{d}", .{base_id + 1})) != null,
        );
        try std.testing.expect(
            findFrameByIdFragment(out_break.frames, try std.fmt.bufPrint(&id_buf, "\"id\":{d}", .{base_id + 2})) != null,
        );

        var restore_turn: std.ArrayListUnmanaged(u8) = .empty;
        defer restore_turn.deinit(allocator);
        try appendRangedDidChangeFrame(
            allocator,
            &restore_turn,
            lib_uri,
            doc_ver,
            start_pos,
            broken_end_pos,
            cycle.needle,
        );
        doc_ver += 1;

        var out_restore = try executeSessionTranscript(allocator, &session, restore_turn.items);
        defer out_restore.deinit(allocator);
        const restored_pub = findLastPublishDiagnosticsForUri(out_restore.frames, lib_uri).?;
        if (std.mem.indexOf(u8, restored_pub, "\"diagnostics\":[]") == null) {
            std.debug.print("unexpected post-restore diagnostics:\n{s}\n", .{restored_pub});
        }
        try std.testing.expect(std.mem.indexOf(u8, restored_pub, "\"diagnostics\":[]") != null);
    }
}
