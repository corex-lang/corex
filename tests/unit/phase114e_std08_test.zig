//! Phase 11.4e (`STD-08`, `SW-034`, `SW-005`) End-to-End Verification, LSP Color & Footprint Suite
//!
//! Exercises all Phase 11.4e deliverables across `stdlib/cx/{color,ansi,cli,io,str,fs,serde,test,time}.cx`
//! and Stage 0 (`stage0/src/{type_system,hir,mir,mir_vm,codegen_c,codegen_llvm,query_db,lsp_server}.zig`):
//! - Deterministic Stage-0 compiler regressions (`comptime`-param specialization isolation, loop labels,
//!   depth caps, `f"…"` hole default/keyword arguments, `impl` associated `const` folding, `Styled[T]` /
//!   `Hyperlink[T]` `FmtSpec` forwarding, and `AttrArgValue.aggregate_vals` incremental side-table cloning),
//! - Negative `compile_fail` checks (`Color.hex` / `Style.ul_hex` `E0510`, `@secret` `Styled[T]` `E0431`,
//!   `@linear` guard leaks `E0304`, `@cli_command` `-nt` cluster collision & invalid `short_alias` `E0510`,
//!   recursive `comptime`-param depth `E0508`, and `SW-034` retired duplicate API removal `E0403`/`E0415`),
//! - `corex lsp` `textDocument/documentColor` & `textDocument/colorPresentation` across all `13` canonical
//!   `cx/color` and `cx/ansi` constructors (both top-level AST calls and inside `f"…"` interpolation holes),
//! - 4-tier `--diff-backends` (`Pre-Opt MirVm`, `Post-Opt MirVm`, `--ofmt=c`, `LLVM`) parity across `--dev`
//!   and `--release`, `--sim` determinism, the full `7,304,484`-day (`-9999-01-01..=9999-12-31`) Neri–Schneider
//!   EAF calendar bijection, and the `< 10 KB` (`< 10,240 B`) freestanding `wasm32` zero-import `.wasm` gate.
//!
//! All temporary workspace directories live inside `.zig-cache/phase114e_tmp_*` and clean up via `defer`.

const std = @import("std");
const builtin = @import("builtin");
const corex = @import("corex");

const FileId = corex.FileId;
const CompilerDb = corex.CompilerDb;
const DiagnosticSink = corex.DiagnosticSink;
const DiagnosticCode = corex.DiagnosticCode;
const TargetSpec = corex.TargetSpec;
const VfsSourceMap = corex.VfsSourceMap;
const lsp_server = corex.lsp_server;
const router = corex.router;

// ---------------------------------------- TYPES ----------------------------------------

/// Mounted `FileId` handles for all `55` `STD_CORE_CANONICAL_MODULES` (`core/` + `stdlib/cx/`).
const MountedStdBundle = struct {
    /// Fixed storage for the `55` canonical `core/` and `stdlib/cx/` `FileId`s.
    storage: [STD_CORE_MODULES.len]FileId = undefined,
    /// Active mounted module count (`55`).
    count: usize = 0,

    /// Returns the active slice of mounted `FileId`s for `extra_file_ids`.
    fn asSlice(self: *const MountedStdBundle) []const FileId {
        return self.storage[0..self.count];
    }
};

/// Table-driven negative `compile_fail` test case pairing a `.cx` source snippet with its expected diagnostic.
const CompileFailCase = struct {
    /// Descriptive case identifier printed on assertion failure.
    label: []const u8,
    /// Complete `.cx` module expected to fail compilation or SAST verification.
    source: []const u8,
    /// Expected primary `DiagnosticCode` emitted by `TypeChecker`, `HirLowerer`, or `MirSast`.
    expected_code: DiagnosticCode,
};

/// Captured exit status and outbound JSON-RPC frame payloads from an `LspSession` turn.
const LspTranscriptOutcome = struct {
    /// Process exit status returned by `LspSession.feedStream`.
    exit_code: u8,
    /// Owned raw wire bytes written by the server.
    raw_wire: []u8,
    /// Owned array of slices into `raw_wire` representing each outbound JSON frame body.
    frames: [][]const u8,

    /// Releases `frames` and `raw_wire` buffers.
    fn deinit(self: *LspTranscriptOutcome, allocator: std.mem.Allocator) void {
        allocator.free(self.frames);
        allocator.free(self.raw_wire);
        self.* = undefined;
    }
};

// --------------------------------------- CONSTS ----------------------------------------

/// Canonical Stage-1 `core/` (`0..14`) and `stdlib/cx/` (`14..55`) module paths (`55` files).
const STD_CORE_MODULES = corex.query_db.STD_CORE_CANONICAL_MODULES;

/// Number of `core/` kernel files at the prefix of `STD_CORE_MODULES`.
const CORE_MODULE_COUNT: usize = 14;

/// Monotonic atomic counter guaranteeing collision-free `.zig-cache/phase114e_tmp_*` directories.
var next_tmp_seq: std.atomic.Value(u32) = .init(1);

// -------------------------------------- INTERNALS --------------------------------------

/// Normalizes CRLF line endings in `raw_bytes` to LF so `CompilerDb` inputs stay OS-agnostic.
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

/// Mounts all `55` canonical `core/` + `stdlib/cx/` files into `db` with `.std_core` privileges.
fn mountStdCoreAndCxIntoDb(
    allocator: std.mem.Allocator,
    io: std.Io,
    db: *CompilerDb,
    vfs_map: *VfsSourceMap,
    base_file_id: u32,
) !MountedStdBundle {
    var bundle: MountedStdBundle = .{};
    for (STD_CORE_MODULES, 0..) |mod_path, i| {
        const raw_bytes = try std.Io.Dir.cwd().readFileAlloc(
            io,
            mod_path,
            allocator,
            .limited(4 * 1024 * 1024),
        );
        defer allocator.free(raw_bytes);
        const norm_bytes = try normalizeLfAlloc(allocator, raw_bytes);
        defer allocator.free(norm_bytes);

        const fid = FileId.fromInt(base_file_id + @as(u32, @intCast(i)));
        bundle.storage[i] = fid;
        try db.setFilePackageId(fid, .std_core);
        if (i < CORE_MODULE_COUNT) {
            try db.symbol_table.markCoreKernelFile(fid);
        }
        try db.setFilePath(fid, mod_path);
        _ = try db.setInput(fid, norm_bytes, .high);
    }

    const cx_root_fid = bundle.storage[CORE_MODULE_COUNT];
    try db.registerRootModule("core", bundle.storage[0]);
    try db.registerRootModule("cx", cx_root_fid);
    try db.registerCxStdlibPreludeRoot(cx_root_fid);

    bundle.count = STD_CORE_MODULES.len;
    try db.discoverAndMountReachableUseGraph(bundle.asSlice(), .{
        .io = null,
        .vfs_map = vfs_map,
        .default_durability = .high,
    });
    for (bundle.asSlice()) |mounted_fid| {
        _ = try db.parseCst(mounted_fid);
        _ = try db.resolveSignatures(mounted_fid);
    }
    return bundle;
}

/// Mounts a virtual `.cx` source buffer at `rel_path` into `db` as `.root` and resolves its `use` graph.
fn mountUserSourceIntoDb(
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

/// Collects parse, signature, body, HIR, `comptime`, and 4-pass SAST diagnostics across `root_fid` + active defs.
fn collectReachableAndActiveDiagnostics(
    allocator: std.mem.Allocator,
    db: *CompilerDb,
    root_fid: FileId,
    extra_files: []const FileId,
    out_sink: *DiagnosticSink,
) !void {
    const parsed = try db.parseCst(root_fid);
    for (parsed.diagnostics.diagnostics.items) |diag_item| {
        _ = try out_sink.emit(diag_item);
    }
    _ = try db.resolveSignatures(root_fid);
    if (db.getSignatureDiagnostics(root_fid)) |sig_sink| {
        for (sig_sink.diagnostics.items) |diag_item| {
            _ = try out_sink.emit(diag_item);
        }
    }
    const tree = try db.extractItemTree(root_fid);
    const entry_copy = try db.allocator.dupe(corex.query_db.ItemTreeEntry, tree.entries);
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

    var reach_list: std.ArrayListUnmanaged(FileId) = .empty;
    defer reach_list.deinit(allocator);
    try db.collectReachableModuleFiles(root_fid, extra_files, &reach_list);

    var active_defs: std.ArrayListUnmanaged(corex.DefId) = .empty;
    defer active_defs.deinit(allocator);
    try db.collectActiveModuleDefIds(allocator, &.{root_fid}, reach_list.items, &active_defs);

    for (active_defs.items) |def_id| {
        if (def_id.fileId() == root_fid) continue;
        _ = try db.typecheckBody(def_id);
        if (db.getBodyDiagnostics(def_id)) |body_sink| {
            for (body_sink.diagnostics.items) |diag_item| {
                _ = try out_sink.emit(diag_item);
            }
        }
        _ = try db.lowerDefHir(def_id);
        if (db.hir_diagnostics.getPtr(def_id.asInt())) |hir_sink| {
            for (hir_sink.diagnostics.items) |diag_item| {
                _ = try out_sink.emit(diag_item);
            }
        }
        _ = try db.verifySastMir(def_id);
        if (db.getSastDiagnostics(def_id)) |sast_sink| {
            for (sast_sink.diagnostics.items) |diag_item| {
                _ = try out_sink.emit(diag_item);
            }
        }
    }
}

/// Returns `true` if `sink` contains at least one diagnostic matching `expected_code`.
fn sinkHasCode(sink: *const DiagnosticSink, expected_code: DiagnosticCode) bool {
    for (sink.diagnostics.items) |diag_item| {
        if (diag_item.code == expected_code) return true;
    }
    return false;
}

/// Prints unexpected diagnostics in `sink` to `stderr` for immediate failure triage.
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
    }
}

/// Verifies `source_text` under `--sast-strict` (`0` diagnostics) and across all 6 backend/opt combinations.
fn assertFourTierDevAndReleasePass(
    allocator: std.mem.Allocator,
    io: std.Io,
    label: []const u8,
    source_text: []const u8,
) !void {
    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);

    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    db.setVfsSourceMap(&vfs_map);

    const std_bundle = try mountStdCoreAndCxIntoDb(allocator, io, &db, &vfs_map, 1);
    const app_fid = FileId.fromInt(200);
    try mountUserSourceIntoDb(&db, &vfs_map, app_fid, "src/main.cx", source_text);

    var check_sink = DiagnosticSink.init(allocator);
    defer check_sink.deinit();
    try collectReachableAndActiveDiagnostics(allocator, &db, app_fid, std_bundle.asSlice(), &check_sink);
    if (check_sink.diagnostics.items.len > 0) {
        dumpDiagnostics(label, &check_sink);
    }
    try std.testing.expectEqual(@as(usize, 0), check_sink.diagnostics.items.len);

    // [1] 4-tier oracle (`MirVm --dev`, `MirVm --release`, `--ofmt=c --dev`, and `LLVM --release`):
    var opt_sink = DiagnosticSink.init(allocator);
    defer opt_sink.deinit();
    var report = corex.runFourTierDiffOracleOnDb(allocator, &db, app_fid, .{
        .io = io,
        .vfs_source_map = &vfs_map,
        .extra_file_ids = std_bundle.asSlice(),
        .comptime_step_limit = 50_000_000,
        .diagnostic_sink = &opt_sink,
    }) catch |oracle_err| {
        if (opt_sink.diagnostics.items.len > 0) dumpDiagnostics(label, &opt_sink);
        return oracle_err;
    };
    defer report.deinit(allocator);
    if (!report.is_all_matching) {
        std.debug.print("[{s}] 4-tier divergence:\n{s}\n", .{ label, report.rendered_diff_table });
    }
    try std.testing.expect(report.is_all_matching);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    try std.testing.expectEqual(@as(i32, 0), report.outcomes[0].exit_code);
    try std.testing.expectEqual(@as(i64, 0), report.outcomes[0].return_scalar_i64);

    // [2] Compile and execute remaining 2 native modes (`--ofmt=c --release` and `LLVM --dev` `.debug_o0`):
    const tmp_dir = try createIsolatedTmpDir(allocator, io, label);
    defer cleanupIsolatedTmpDir(allocator, io, tmp_dir);
    var env_map = try initIsolatedEnvMap(allocator, io, tmp_dir);
    defer env_map.deinit();

    const exe_ext = if (builtin.os.tag == .windows) ".exe" else "";
    const c99_rel_exe = try std.fmt.allocPrint(allocator, "{s}/c99_rel{s}", .{ tmp_dir, exe_ext });
    defer allocator.free(c99_rel_exe);
    const llvm_dev_exe = try std.fmt.allocPrint(allocator, "{s}/llvm_dev{s}", .{ tmp_dir, exe_ext });
    defer allocator.free(llvm_dev_exe);

    var native_sink = DiagnosticSink.init(allocator);
    defer native_sink.deinit();

    var c99_rel_art = db.compileModuleArtifact(
        app_fid,
        .{
            .tier_a_c99 = .{
                .target = TargetSpec.host(),
                .is_release_mode = true,
                .has_line_directives = false,
            },
        },
        .{
            .artifact_kind = .executable,
            .output_path = c99_rel_exe,
            .extra_file_ids = std_bundle.asSlice(),
            .io = io,
            .diagnostic_sink = &native_sink,
        },
    ) catch |compile_err| {
        dumpDiagnostics(label, &native_sink);
        return compile_err;
    };
    defer c99_rel_art.deinit(allocator);

    var llvm_dev_art = db.compileModuleArtifact(
        app_fid,
        .{
            .tier_b_llvm = .{
                .target = TargetSpec.host(),
                .opt_level = .debug_o0,
                .is_release_mode = false,
            },
        },
        .{
            .artifact_kind = .executable,
            .output_path = llvm_dev_exe,
            .extra_file_ids = std_bundle.asSlice(),
            .io = io,
            .diagnostic_sink = &native_sink,
        },
    ) catch |compile_err| {
        dumpDiagnostics(label, &native_sink);
        return compile_err;
    };
    defer llvm_dev_art.deinit(allocator);

    for ([_][]const u8{ c99_rel_exe, llvm_dev_exe }) |bin_path| {
        const run_res = try std.process.run(allocator, io, .{
            .argv = &.{bin_path},
            .environ_map = &env_map,
        });
        defer allocator.free(run_res.stdout);
        defer allocator.free(run_res.stderr);
        try std.testing.expect(run_res.term == .exited);
        try std.testing.expectEqual(@as(u8, 0), run_res.term.exited);
    }
}

/// Creates a fresh isolated `.zig-cache/phase114e_tmp_<label>_<seq>` directory on disk.
fn createIsolatedTmpDir(allocator: std.mem.Allocator, io: std.Io, label: []const u8) ![]u8 {
    const dir_path = try std.fmt.allocPrint(
        allocator,
        ".zig-cache/phase114e_tmp_{s}_{d}",
        .{ label, next_tmp_seq.fetchAdd(1, .monotonic) },
    );
    errdefer allocator.free(dir_path);
    std.Io.Dir.cwd().deleteTree(io, dir_path) catch {};
    try std.Io.Dir.cwd().createDirPath(io, dir_path);
    return dir_path;
}

/// Deletes `dir_path` recursively and frees its heap-allocated path slice.
fn cleanupIsolatedTmpDir(allocator: std.mem.Allocator, io: std.Io, dir_path: []u8) void {
    std.Io.Dir.cwd().deleteTree(io, dir_path) catch {};
    allocator.free(dir_path);
}

/// Populates an isolated `Environ.Map` rooted under `<scratch_dir>/home` so child runs never touch host `$HOME`.
fn initIsolatedEnvMap(
    allocator: std.mem.Allocator,
    io: std.Io,
    scratch_dir: []const u8,
) !std.process.Environ.Map {
    const home_dir = try std.fmt.allocPrint(allocator, "{s}/home", .{scratch_dir});
    defer allocator.free(home_dir);
    try std.Io.Dir.cwd().createDirPath(io, home_dir);

    var env_map = std.process.Environ.Map.init(allocator);
    errdefer env_map.deinit();
    try env_map.put("COREX_HOME", home_dir);
    try env_map.put("HOME", home_dir);
    try env_map.put("USERPROFILE", home_dir);
    try env_map.put("LOCALAPPDATA", home_dir);
    try env_map.put("APPDATA", home_dir);
    try env_map.put("XDG_CACHE_HOME", home_dir);
    try env_map.put("TMPDIR", home_dir);
    try env_map.put("TEMP", home_dir);
    try env_map.put("TMP", home_dir);
    if (builtin.os.tag == .windows) {
        try env_map.put("SystemRoot", "C:\\Windows");
    }
    return env_map;
}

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

/// Appends a single-range `textDocument/didChange` notification frame onto `inbound_buf`.
fn appendLspDidChangeRangeFrame(
    allocator: std.mem.Allocator,
    inbound_buf: *std.ArrayListUnmanaged(u8),
    uri: []const u8,
    version: u32,
    start_line: u32,
    start_char: u32,
    end_line: u32,
    end_char: u32,
    new_text: []const u8,
) !void {
    var msg_alloc = std.Io.Writer.Allocating.init(allocator);
    defer msg_alloc.deinit();
    try msg_alloc.writer.writeAll("{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":");
    try writeEscapedJsonString(&msg_alloc.writer, uri);
    try msg_alloc.writer.print(
        ",\"version\":{d}}},\"contentChanges\":[{{\"range\":{{\"start\":{{\"line\":{d},\"character\":{d}}}," ++
            "\"end\":{{\"line\":{d},\"character\":{d}}}}},\"text\":",
        .{ version, start_line, start_char, end_line, end_char },
    );
    try writeEscapedJsonString(&msg_alloc.writer, new_text);
    try msg_alloc.writer.writeAll("}]}");
    try msg_alloc.writer.writeByte('}');
    try appendLspFrame(allocator, inbound_buf, msg_alloc.written());
}

/// Appends a `Content-Length` framed JSON-RPC message onto `inbound_buf`.
fn appendLspFrame(
    allocator: std.mem.Allocator,
    inbound_buf: *std.ArrayListUnmanaged(u8),
    json_body: []const u8,
) !void {
    const header_str = try std.fmt.allocPrint(allocator, "Content-Length: {d}\r\n\r\n", .{json_body.len});
    defer allocator.free(header_str);
    try inbound_buf.appendSlice(allocator, header_str);
    try inbound_buf.appendSlice(allocator, json_body);
}

/// Feeds `inbound_wire` through `session.feedStream` and extracts each framed JSON response body.
fn runLspTranscript(
    allocator: std.mem.Allocator,
    session: *lsp_server.LspSession,
    inbound_wire: []const u8,
) !LspTranscriptOutcome {
    var in_reader = std.Io.Reader.fixed(inbound_wire);
    var out_alloc = std.Io.Writer.Allocating.init(allocator);
    errdefer out_alloc.deinit();

    const exit_code = try session.feedStream(&in_reader, &out_alloc.writer);
    const raw_wire = try out_alloc.toOwnedSlice();
    errdefer allocator.free(raw_wire);

    var frames_list: std.ArrayListUnmanaged([]const u8) = .empty;
    errdefer frames_list.deinit(allocator);

    var cursor: usize = 0;
    while (cursor < raw_wire.len) {
        const hdr_end = std.mem.indexOfPos(u8, raw_wire, cursor, "\r\n\r\n") orelse break;
        const hdr_slice = raw_wire[cursor..hdr_end];
        const cl_prefix = "Content-Length: ";
        const cl_pos = std.mem.indexOf(u8, hdr_slice, cl_prefix) orelse break;
        const cl_tail = hdr_slice[cl_pos + cl_prefix.len ..];
        const cl_line_end = std.mem.indexOfScalar(u8, cl_tail, '\r') orelse cl_tail.len;
        const body_len = try std.fmt.parseInt(usize, cl_tail[0..cl_line_end], 10);
        const body_start = hdr_end + 4;
        if (body_start + body_len > raw_wire.len) break;
        try frames_list.append(allocator, raw_wire[body_start .. body_start + body_len]);
        cursor = body_start + body_len;
    }

    return .{
        .exit_code = exit_code,
        .raw_wire = raw_wire,
        .frames = try frames_list.toOwnedSlice(allocator),
    };
}

/// Finds the outbound JSON-RPC response frame matching integer `"id":<req_id>`.
fn findResponseFrameById(frames: []const []const u8, req_id: u32) ?[]const u8 {
    var needle_buf: [32]u8 = undefined;
    const needle = std.fmt.bufPrint(&needle_buf, "\"id\":{d},", .{req_id}) catch return null;
    var needle_end_buf: [32]u8 = undefined;
    const needle_end = std.fmt.bufPrint(&needle_end_buf, "\"id\":{d}}}", .{req_id}) catch return null;
    for (frames) |frame| {
        if (std.mem.indexOf(u8, frame, needle) != null or std.mem.indexOf(u8, frame, needle_end) != null) {
            return frame;
        }
    }
    return null;
}

/// Returns `true` if `wasm_bytes` contains a WebAssembly Import section (`section_id == 2`) with `> 0` entries.
fn wasmHasAnyHostImports(wasm_bytes: []const u8) bool {
    if (wasm_bytes.len < 8) return true;
    var pos: usize = 8;
    while (pos < wasm_bytes.len) {
        const sec_id = wasm_bytes[pos];
        pos += 1;
        var sec_len: usize = 0;
        var shift: u6 = 0;
        while (pos < wasm_bytes.len) {
            const byte_v = wasm_bytes[pos];
            pos += 1;
            sec_len |= (@as(usize, byte_v & 0x7F) << shift);
            if ((byte_v & 0x80) == 0) break;
            shift +|= 7;
        }
        if (sec_id == 2 and sec_len > 0 and pos < wasm_bytes.len and wasm_bytes[pos] != 0) {
            return true;
        }
        pos +|= sec_len;
    }
    return false;
}

// ---------------------------------------- TESTS ----------------------------------------

test "test_phase114e_stage0_compiler_regressions_comptime_fmt_and_assoc_const" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] 4-tier parity across all Stage-0 regressions uncovered during Phase 11.4e implementation:
    const reg_src =
        \\/# Stage-0 Phase 11.4e Compiler Regression Probe
        \\/#
        \\/# Verifies `comptime`-parameter specialization isolation, `^label` loop preservation, `f"…"` hole
        \\/# default/keyword arguments, `impl` associated `const` folding, chained `S.BR.*` static constants,
        \\/# and `Styled[T]` / `Hyperlink[T]` outer `FmtSpec` forwarding across all 4 execution tiers.
        \\
        \\use cx/ansi.{S, Style, TermCaps, format_string};
        \\use cx/color.Color;
        \\use cx/str.{String, format_into, plural};
        \\use cx/time.{CivilDate, Duration};
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Nominal wrapper testing associated `impl` `const` folding inside and outside `f"…"` holes.
        \\@derive(Copy, Equatable, Debug)
        \\struct MeterBox {
        \\    /| Millimeter count.
        \\    mm: i64,
        \\}
        \\
        \\/| Bitfield testing `hirSubtreeRefsOuterNonTempLocal` `.bitfield_zero` handling.
        \\bit_field RegFlags: u8 {
        \\    /| Low bit flag.
        \\    ready: u8[1],
        \\    /| Reserved padding bits.
        \\    rest: u8[7],
        \\}
        \\
        \\// -------------------------------------- INTERNALS --------------------------------------
        \\/| Inner `comptime fn` called from `outer_ct` with an outer `comptime` parameter.
        \\comptime fn inner_ct(comptime tag: str, /): usize => tag.len() * 2_usize;
        \\
        \\/| Outer `comptime fn` forwarding its `comptime` parameter to `inner_ct`.
        \\comptime fn outer_ct(comptime tag: str, /): usize => inner_ct(tag) + 3_usize;
        \\
        \\/| Callee with a `comptime` parameter, runtime closure/string/bitfield args, and conflicting local name `acc`.
        \\fn apply_with_ct_prefix(
        \\    comptime prefix: str,
        \\    runtime_label: str,
        \\    flags: RegFlags,
        \\    mapper: fn(i32): i32,
        \\    seed: i32,
        \\    /,
        \\): usize {
        \\    var acc: usize = prefix.len() + runtime_label.len() + (flags.ready as usize);
        \\    if prefix == "hi" {
        \\        acc += ((mapper(seed) as isize) as% usize);
        \\    }
        \\    return acc;
        \\}
        \\
        \\/| Self-recursive `comptime`-parameter function verifying `comptime_param_spec_cache` fixed-point reuse.
        \\fn sum_countdown(comptime n: u32, base: u32, /): u32 {
        \\    if n == 0_u32 {
        \\        return base;
        \\    }
        \\    return n + sum_countdown(n - 1_u32, base);
        \\}
        \\
        \\/| Same-file helper with positional, default, and keyword-only default parameters called inside `f"…"` holes.
        \\fn fmt_item_tag(id: u32, label: str = "item", /, *, bracket: bool = true): u32 {
        \\    let bonus: u32 = if bracket => 100_u32 else 0_u32;
        \\    return id + (label.len() as% u32) + bonus;
        \\}
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\impl MeterBox {
        \\    /| Associated zero constant inside `impl` block.
        \\    pub const ZERO: MeterBox = MeterBox { mm: 0_i64 };
        \\    /| Associated kilometer constant inside `impl` block.
        \\    pub const KM: MeterBox = MeterBox { mm: 1_000_000_i64 };
        \\}
        \\
        \\// ---------------------------------------- MAIN -----------------------------------------
        \\pub fn main(): i32 {
        \\    // [1] `comptime fn` calling `comptime fn` with outer `comptime` parameter:
        \\    if (comptime outer_ct("corex")) != 13_usize { return 1; }
        \\
        \\    // [2] Caller-local `acc` isolation + `^outer` loop label preservation across Path-II specialization:
        \\    var acc = 10_i32;
        \\    var total = 0_usize;
        \\    let zero_flags = RegFlags { ready: 1_u8, .. };
        \\    ^outer while acc < 14_i32 {
        \\        acc += 1_i32;
        \\        let dyn_s = String.fmt(f"v={acc}");
        \\        total += apply_with_ct_prefix("hi", dyn_s.as_str(), zero_flags, |x: i32|: i32 => x + 1_i32, acc);
        \\        if acc == 12_i32 {
        \\            continue ^outer;
        \\        }
        \\        if acc == 13_i32 {
        \\            break ^outer;
        \\        }
        \\    }
        \\    if acc != 13_i32 or total == 0_usize { return 2; }
        \\
        \\    // [3] Recursive `comptime`-param specialization cache (`3 + 2 + 1 + 10 == 16`):
        \\    if sum_countdown(3_u32, 10_u32) != 16_u32 { return 3; }
        \\
        \\    // [4] Chained static `const` (`S.BR.RED`, `S.BG.BR.BLUE`) & `impl` associated `const` (`Duration.MAX`):
        \\    let br_style: Style = S.BR.RED | S.BG.BR.BLUE;
        \\    if br_style == Style.PLAIN { return 4; }
        \\    if Duration.ZERO.as_nanos() != 0_u64 { return 5; }
        \\    if Duration.MAX.as_secs() == 0_u64 { return 6; }
        \\    if CivilDate.MAX.year != 32_767_i16 { return 7; }
        \\    if MeterBox.ZERO.mm != 0_i64 or MeterBox.KM.mm != 1_000_000_i64 { return 8; }
        \\    var m_buf: [u8; 64] = [0_u8; 64];
        \\    if (format_into(&mut m_buf, f"{MeterBox.KM.mm}") catch "") != "1000000" { return 9; }
        \\
        \\    // [5] Same-file and cross-file default/keyword calls inside `f"…"` holes:
        \\    if (format_into(&mut m_buf, f"{fmt_item_tag(5_u32)}") catch "") != "109" { return 10; }
        \\    if (format_into(&mut m_buf, f"{fmt_item_tag(5_u32, "ab", bracket: false)}") catch "") != "7" { return 11; }
        \\    if (format_into(&mut m_buf, f"{plural(1, "byte")}") catch "") != "1 byte" { return 12; }
        \\    if (format_into(&mut m_buf, f"{plural(2, "entry", include_count: false)}") catch "") != "entries" {
        \\        return 13;
        \\    }
        \\
        \\    // [6] `Styled[T]` & `Hyperlink[T]` outer `FmtSpec` forwarding (`:08.2f`, `:#06x`, `:04b`, `:?`):
        \\    let flt_s = format_string(f"{(S.BR.BLUE | S.BOLD)(12.5_f64):08.2f}", caps: TermCaps.FULL);
        \\    if flt_s.as_str() != "\x1b[1;94m00012.50\x1b[22;39m" { return 14; }
        \\    let hex_s = format_string(f"{S.CYAN(0x2a_u32):#06x}", caps: TermCaps.FULL);
        \\    if hex_s.as_str() != "\x1b[36m0x002a\x1b[39m" { return 15; }
        \\    let link_bin = format_string(f"{S.link("https://corex.dev", 5_u8):04b}", caps: TermCaps.FULL);
        \\    if not link_bin.as_str().contains("0101") { return 16; }
        \\    let dbg_box = format_string(f"{S.GREEN(MeterBox { mm: 42_i64 }):?}", caps: TermCaps.FULL);
        \\    if not dbg_box.as_str().contains("MeterBox") or not dbg_box.as_str().contains("42") { return 17; }
        \\    if Color.hex("#369").to_u24() != 0x336699_u32 { return 18; }
        \\    return 0;
        \\}
    ++ "\n";
    try assertFourTierDevAndReleasePass(allocator, io, "phase114e_stage0_regressions", reg_src);

    // [2] Verify `CompilerDb.getDefSideTables` deep-clones `AttrArgValue.aggregate_vals` across body edits:
    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    db.setVfsSourceMap(&vfs_map);

    const std_bundle = try mountStdCoreAndCxIntoDb(allocator, io, &db, &vfs_map, 1);
    const attr_fid = FileId.fromInt(210);
    const attr_src_v1 =
        \\/# Incremental `@cli_command` `AttrArgValue.aggregate_vals` Side-Table Stability Probe
        \\/#
        \\/# Verifies `getDefSideTables` deep-clones slice-of-tuples `examples` / `choices` across edits.
        \\
        \\use cx/cli;
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Command schema carrying `examples` tuple aggregates and `choices` string slices.
        \\@derive(Copy, Equatable)
        \\@cli_command(name: "agg-probe", version: "0.1.0", about: "Probe {cmd}", examples: &[
        \\    ("{cmd} --mode=fast", "Fast mode"),
        \\],)
        \\struct AggProbeCli {
        \\    /| Execution mode restricted to `choices`.
        \\    @arg(long: "mode", value_name: "MODE", help: "Mode", choices: &["fast", "safe"])
        \\    mode: str = "fast",
        \\}
        \\
        \\// ---------------------------------------- MAIN -----------------------------------------
        \\pub fn main(): i32 {
        \\    let argv: [str; 2] = ["agg-probe", "--mode=safe"];
        \\    return if cli.parse_from_slice[AggProbeCli](&argv) is .Ok(_) => 0 else 1;
        \\}
    ++ "\n";
    try mountUserSourceIntoDb(&db, &vfs_map, attr_fid, "src/agg_probe.cx", attr_src_v1);
    var sink1 = DiagnosticSink.init(allocator);
    defer sink1.deinit();
    try collectReachableAndActiveDiagnostics(allocator, &db, attr_fid, &.{}, &sink1);
    if (sink1.diagnostics.items.len > 0) dumpDiagnostics("attr_v1", &sink1);
    try std.testing.expectEqual(@as(usize, 0), sink1.diagnostics.items.len);

    const attr_src_v2 =
        \\/# Incremental `@cli_command` `AttrArgValue.aggregate_vals` Side-Table Stability Probe
        \\/#
        \\/# Verifies `getDefSideTables` deep-clones slice-of-tuples `examples` / `choices` across edits.
        \\
        \\use cx/cli;
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Command schema carrying `examples` tuple aggregates and `choices` string slices.
        \\@derive(Copy, Equatable)
        \\@cli_command(name: "agg-probe", version: "0.1.0", about: "Probe {cmd}", examples: &[
        \\    ("{cmd} --mode=fast", "Fast mode"),
        \\],)
        \\struct AggProbeCli {
        \\    /| Execution mode restricted to `choices`.
        \\    @arg(long: "mode", value_name: "MODE", help: "Mode", choices: &["fast", "safe"])
        \\    mode: str = "fast",
        \\}
        \\
        \\// ---------------------------------------- MAIN -----------------------------------------
        \\pub fn main(): i32 {
        \\    let argv: [str; 2] = ["agg-probe", "--mode=fast"];
        \\    return if cli.parse_from_slice[AggProbeCli](&argv) is .Ok(_) => 0 else 2;
        \\}
    ++ "\n";
    _ = try db.setInput(attr_fid, attr_src_v2, .low);
    var sink2 = DiagnosticSink.init(allocator);
    defer sink2.deinit();
    try collectReachableAndActiveDiagnostics(allocator, &db, attr_fid, &.{}, &sink2);
    if (sink2.diagnostics.items.len > 0) dumpDiagnostics("attr_v2", &sink2);
    try std.testing.expectEqual(@as(usize, 0), sink2.diagnostics.items.len);

    // [3] `@cfg(test) use` Pass-1 & signature invalidation when `setExplicitLintTargetFiles` expands `.std_core` targets:
    var serde_fid: FileId = .none;
    var toml_fid: FileId = .none;
    for (STD_CORE_MODULES, 0..) |mod_path, idx| {
        if (std.mem.eql(u8, mod_path, "stdlib/cx/serde.cx")) serde_fid = std_bundle.storage[idx];
        if (std.mem.eql(u8, mod_path, "stdlib/cx/serde/toml.cx")) toml_fid = std_bundle.storage[idx];
    }
    try std.testing.expect(!serde_fid.isNone() and !toml_fid.isNone());
    db.setIncludeTests(true);
    try db.setExplicitLintTargetFiles(&.{toml_fid});
    _ = try db.resolveSignatures(serde_fid);
    try db.setExplicitLintTargetFiles(&.{ toml_fid, serde_fid });
    try db.discoverAndMountReachableUseGraph(&.{ toml_fid, serde_fid }, .{
        .io = null,
        .vfs_map = &vfs_map,
        .default_durability = .high,
    });
    try std.testing.expectEqual(@as(u32, 0), (try db.projectFileDiagnostics(serde_fid)).error_count);

    // [4] `.std_core` `HirLowerer.findTopLevelDefAstNode` ordinal parity when a `test` precedes `@cfg` twin `fn`s:
    const std_cfg_fid = FileId.fromInt(920);
    const std_cfg_src =
        \\/# `.std_core` Test-Ordinal `@cfg` Twin Function Lowering Regression Probe
        \\
        \\test "preceding test shifts subsequent item ordinal" {
        \\    assert(true);
        \\}
        \\
        \\/| Active Windows `@cfg` twin helper.
        \\@cfg(target.os == "windows")
        \\fn probe_cfg_twin(): i32 => 42;
        \\
        \\/| Active non-Windows `@cfg` twin helper.
        \\@cfg(target.os != "windows")
        \\fn probe_cfg_twin(): i32 => 42;
        \\
        \\test "calls cfg twin after preceding test" {
        \\    assert(probe_cfg_twin() == 42);
        \\}
    ++ "\n";
    try db.setFilePackageId(std_cfg_fid, .std_core);
    try db.setFilePath(std_cfg_fid, "stdlib/cx/probe_cfg_twin.cx");
    _ = try db.setInput(std_cfg_fid, std_cfg_src, .low);
    try db.setExplicitLintTargetFiles(&.{std_cfg_fid});
    _ = try db.resolveSignatures(std_cfg_fid);
    const std_cfg_tree = try db.extractItemTree(std_cfg_fid);
    var lowered_twin_bodies: usize = 0;
    for (std_cfg_tree.entries) |entry| {
        if (entry.kind == .fn_decl and std.mem.eql(u8, entry.name_text, "probe_cfg_twin")) {
            lowered_twin_bodies += (try db.buildDefMirArtifact(entry.def_id)).bundle.bodies.items.len;
        }
    }
    try std.testing.expectEqual(@as(usize, 1), lowered_twin_bodies);
}

test "test_phase114e_compile_fail_comptime_hex_linear_guards_cli_collisions_and_sw034_retirements" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const cases = [_]CompileFailCase{
        .{
            .label = "invalid_comptime_color_hex_e0510",
            .expected_code = .e0510_compile_assertion_failed,
            .source =
            \\use cx/color.Color;
            \\pub fn main(): i32 {
            \\    let bad = Color.hex("#ZZZ");
            \\    return bad.red as i32;
            \\}
            ++ "\n",
        },
        .{
            .label = "invalid_runtime_receiver_style_ul_hex_e0510",
            .expected_code = .e0510_compile_assertion_failed,
            .source =
            \\use cx/ansi.{S, Style, TermCaps, format_string};
            \\pub fn apply_bad_ul(base: Style, /): Style => base.ul_hex("#12345");
            \\pub fn main(): i32 {
            \\    let st = apply_bad_ul(S.BOLD);
            \\    return if st == Style.PLAIN => 1 else 0;
            \\}
            ++ "\n",
        },
        .{
            .label = "styled_secret_display_bypass_rejected_e0431",
            .expected_code = .e0431_invalid_format_specifier,
            .source =
            \\use cx/ansi.S;
            \\use cx/str.String;
            \\@secret
            \\struct ApiToken(u64);
            \\pub fn main(): i32 {
            \\    let tok = ApiToken(0xDEAD_BEEF_u64);
            \\    let leaked = String.fmt(f"{S.RED(tok)}");
            \\    return leaked.len() as% i32;
            \\}
            ++ "\n",
        },
        .{
            .label = "linear_cursor_hide_guard_leak_e0304",
            .expected_code = .e0304_resource_or_memory_leak,
            .source =
            \\use cx/ansi.{Term, TermCaps};
            \\use cx/io.{SliceWriter, Writer};
            \\pub fn main(): i32 {
            \\    var buf: [u8; 32] = [0_u8; 32];
            \\    var sw = SliceWriter.new(&mut buf);
            \\    let out: Writer = sw.as_writer();
            \\    if Term.hide_cursor(out, caps: TermCaps.FULL) is .Ok(guard) {
            \\        _ = &guard;
            \\    }
            \\    return 0;
            \\}
            ++ "\n",
        },
        .{
            .label = "linear_progress_bar_guard_leak_e0304",
            .expected_code = .e0304_resource_or_memory_leak,
            .source =
            \\use cx/ansi.TermCaps;
            \\use cx/cli.ProgressBarGuard;
            \\pub fn main(): i32 {
            \\    let pb = ProgressBarGuard.start(10_u64, message: "Work", caps: .Some(TermCaps.NONE));
            \\    _ = &pb;
            \\    return 0;
            \\}
            ++ "\n",
        },
        .{
            .label = "cli_short_alias_cluster_collision_e0510",
            .expected_code = .e0510_compile_assertion_failed,
            .source =
            \\use cx/cli;
            \\@cli_command(name: "collide", version: "0.1.0", about: "Collision probe")
            \\struct CollideOpts {
            \\    @flag(short: 'n', long: "dry-run", help: "Dry run")
            \\    dry_run: bool = false,
            \\    @flag(short: 't', long: "trace", help: "Trace")
            \\    trace: bool = false,
            \\    @flag(short_alias: "nt", long: "no-trace", help: "Collides with -n + -t cluster")
            \\    no_trace: bool = false,
            \\}
            \\pub fn main(): i32 {
            \\    let argv: [str; 1] = ["collide"];
            \\    return if (cli.parse_from_slice[CollideOpts](&argv) is .Ok(_)) => 0 else 1;
            \\}
            ++ "\n",
        },
        .{
            .label = "cli_short_alias_digit_leading_e0510",
            .expected_code = .e0510_compile_assertion_failed,
            .source =
            \\use cx/cli;
            \\@cli_command(name: "bad-alias", version: "0.1.0", about: "Digit alias probe")
            \\struct BadAliasOpts {
            \\    @flag(short_alias: "42", long: "forty-two", help: "Ambiguous with negative -42")
            \\    forty_two: bool = false,
            \\}
            \\pub fn main(): i32 {
            \\    let argv: [str; 1] = ["bad-alias"];
            \\    return if (cli.parse_from_slice[BadAliasOpts](&argv) is .Ok(_)) => 0 else 1;
            \\}
            ++ "\n",
        },
        .{
            .label = "unbounded_comptime_param_recursion_depth_e0508",
            .expected_code = .e0508_comptime_resource_limit_exceeded,
            .source =
            \\fn runaway_ct(comptime depth: u32, runtime_x: u32, /): u32 {
            \\    return runtime_x + runaway_ct(depth + 1_u32, runtime_x);
            \\}
            \\pub fn main(): i32 => runaway_ct(0_u32, 1_u32) as% i32;
            ++ "\n",
        },
        .{
            .label = "retired_json_to_string_pretty_removed",
            .expected_code = .e0403_unresolved_symbol,
            .source =
            \\use cx/serde/json;
            \\pub fn main(): i32 {
            \\    _ = json.to_string_pretty(&42_i32);
            \\    return 0;
            \\}
            ++ "\n",
        },
        .{
            .label = "retired_str_eq_ascii_ignore_case_removed",
            .expected_code = .e0403_unresolved_symbol,
            .source =
            \\use cx/str;
            \\pub fn main(): i32 {
            \\    return if str.eq_ascii_ignore_case("a", "A") => 0 else 1;
            \\}
            ++ "\n",
        },
        .{
            .label = "retired_sim_run_with_seed_removed",
            .expected_code = .e0403_unresolved_symbol,
            .source =
            \\use cx/test/sim;
            \\pub fn main(): i32 {
            \\    _ = sim.run_with_seed(1_u64, || {});
            \\    return 0;
            \\}
            ++ "\n",
        },
        .{
            .label = "retired_file_open_with_removed",
            .expected_code = .e0403_unresolved_symbol,
            .source =
            \\use cx/fs.{File, OpenOptions};
            \\pub fn main(): i32 {
            \\    _ = File.open_with("a.txt", OpenOptions.read_only());
            \\    return 0;
            \\}
            ++ "\n",
        },
    };

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setSastStrict(true);

    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    db.setVfsSourceMap(&vfs_map);

    const std_bundle = try mountStdCoreAndCxIntoDb(allocator, io, &db, &vfs_map, 1);

    for (cases, 0..) |case_item, case_idx| {
        const fid = FileId.fromInt(300 + @as(u32, @intCast(case_idx)));
        var path_buf: [64]u8 = undefined;
        try mountUserSourceIntoDb(
            &db,
            &vfs_map,
            fid,
            try std.fmt.bufPrint(&path_buf, "src/fail_{d}.cx", .{case_idx}),
            case_item.source,
        );

        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        try collectReachableAndActiveDiagnostics(allocator, &db, fid, std_bundle.asSlice(), &sink);

        const matched = sinkHasCode(&sink, case_item.expected_code);
        if (!matched) {
            std.debug.print("Missing expected {s} on case '{s}':\n", .{
                @tagName(case_item.expected_code),
                case_item.label,
            });
            dumpDiagnostics(case_item.label, &sink);
        }
        try std.testing.expect(matched);
    }
}

test "test_phase114e_regressions_compile_fail_and_soundness" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] Positive 6-way 4-tier execution (`S.BOLD(&heap_str)`, `&S.BOLD(42)`, closure `&x`, `CMD_ATTR.examples`):
    const soundness_pos_src =
        \\/# Phase 11.4e Soundness & 4-Tier Positive Regressions
        \\/#
        \\/# Verifies `S.BOLD(&heap_str)` and `&S.BOLD(42)` formatting, closure `&x` reference capture
        \\/# without dangling stack-parameter UAF, and `CMD_ATTR.examples` `.rodata` slice returns.
        \\
        \\use cx/ansi.{S, TermCaps, format_string};
        \\use cx/cli & .CliCommandAttr;
        \\use cx/color.Color as PaletteColor;
        \\use cx/io.println;
        \\use cx/str.String;
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Schema fixture carrying static `.rodata` `examples` tuple slices.
        \\@derive(Copy, Equatable)
        \\@cli_command(name: "ex-tool", version: "0.1.0", about: "Examples probe", examples: &[
        \\    ("{cmd} --fast", "Fast execution"),
        \\    ("{cmd} --check", "Dry-run check"),
        \\],)
        \\struct ExampleRefCli {
        \\    /| Check mode switch.
        \\    @flag(long: "check", help: "Check mode")
        \\    check: bool = false,
        \\    /| Fast mode switch.
        \\    @flag(long: "fast", help: "Fast mode")
        \\    fast: bool = false,
        \\}
        \\
        \\// --------------------------------------- CONSTS ----------------------------------------
        \\/| Comptime-extracted `CliCommandAttr` constant holding `.rodata` `examples`.
        \\const CMD_ATTR: CliCommandAttr = comptime (
        \\    @type_info[ExampleRefCli]().get_attr[CliCommandAttr]()
        \\        orelse CliCommandAttr { name: "fallback", .. }
        \\);
        \\
        \\// -------------------------------------- INTERNALS --------------------------------------
        \\/| Overwrites call-stack scratch words between closure return and `&i32` dereference.
        \\@inline(never)
        \\fn scrub_stack_frame(seed: i64, /): i64 {
        \\    let scratch: [i64; 8] = [
        \\        seed ^ 0x1111_2222_3333_4444_i64,
        \\        seed +% 0x5555_6666_7777_8888_i64,
        \\        0x7FFF_EEEE_DDDD_CCCC_i64,
        \\        0x1234_5678_9ABC_DEF0_i64,
        \\        seed,
        \\        seed -% 17_i64,
        \\        99_999_i64,
        \\        -77_777_i64,
        \\    ];
        \\    return scratch[0_usize] ^ scratch[7_usize];
        \\}
        \\
        \\/| Returns `CMD_ATTR.examples` directly without triggering false-positive `E0306`.
        \\fn const_cmd_examples(): &[(str, str)] => CMD_ATTR.examples;
        \\
        \\/| Returns `(comptime …).examples` from a local comptime binding without false-positive `E0306`.
        \\fn local_comptime_examples(): &[(str, str)] {
        \\    let local_attr: CliCommandAttr = comptime (
        \\        @type_info[ExampleRefCli]().get_attr[CliCommandAttr]()
        \\            orelse CliCommandAttr { name: "fallback", .. }
        \\    );
        \\    return local_attr.examples;
        \\}
        \\
        \\// ---------------------------------------- MAIN -----------------------------------------
        \\pub fn main(): i32 {
        \\    let heap_str = String.from_str("heap-borrowed");
        \\    let styled_heap = format_string(f"{S.BOLD(&heap_str)}", caps: TermCaps.FULL);
        \\    if styled_heap.as_str() != "\x1b[1mheap-borrowed\x1b[22m" or heap_str.len() != 13_usize {
        \\        return 1;
        \\    }
        \\    let r_styled = &S.BOLD(42_i32);
        \\    if format_string(f"{r_styled}", caps: TermCaps.FULL).as_str() != "\x1b[1m42\x1b[22m" {
        \\        return 2;
        \\    }
        \\    println(f"{r_styled}");
        \\
        \\    let outer_x = 42_i32;
        \\    let borrow_x = ||: &i32 => &outer_x;
        \\    let ref_x: &i32 = borrow_x();
        \\    if scrub_stack_frame(ref_x.* as i64) == 0_i64 {
        \\        return 3;
        \\    }
        \\    if ref_x.* != 42_i32 or borrow_x().* != 42_i32 or PaletteColor.rgb(10, 20, 30).red != 10_u8 {
        \\        return 4;
        \\    }
        \\
        \\    let ex_a: &[(str, str)] = const_cmd_examples();
        \\    let ex_b: &[(str, str)] = local_comptime_examples();
        \\    if ex_a.len() != 2_usize or ex_b.len() != 2_usize {
        \\        return 5;
        \\    }
        \\    if ex_a.get_copy(0_usize) is .Some((cmd_ex, desc_ex)) {
        \\        if cmd_ex != "{cmd} --fast" or desc_ex != "Fast execution" {
        \\            return 6;
        \\        }
        \\    } else {
        \\        return 7;
        \\    }
        \\    return 0;
        \\}
    ++ "\n";
    try assertFourTierDevAndReleasePass(allocator, io, "phase114e_soundness_pos", soundness_pos_src);

    // [2] Negative compile-fail soundness and `@cli_command` v2 casing/length checks:
    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setSastStrict(true);

    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    db.setVfsSourceMap(&vfs_map);

    const std_bundle = try mountStdCoreAndCxIntoDb(allocator, io, &db, &vfs_map, 1);

    const strict_fail_cases = [_]CompileFailCase{
        .{
            .label = "generic_bare_value_non_copy_string_e0421",
            .expected_code = .e0421_non_copy_value_parameter,
            .source =
            \\use cx/str.String;
            \\fn id_val[T](val: T, /): T => val;
            \\pub fn main(): i32 {
            \\    let heap_str = String.from_str("non-copy");
            \\    return id_val(heap_str).len() as% i32;
            \\}
            ++ "\n",
        },
        .{
            .label = "holder_shared_ref_mut_callable_e0305",
            .expected_code = .e0305_exclusivity_violation,
            .source =
            \\struct MutCallable {
            \\    hits: u32,
            \\}
            \\impl MutCallable {
            \\    pub fn call(&mut self): u32 {
            \\        self.hits += 1_u32;
            \\        return self.hits;
            \\    }
            \\}
            \\struct Holder {
            \\    cb: &MutCallable,
            \\}
            \\pub fn invoke_shared(target: &MutCallable, /): u32 {
            \\    var holder = Holder { cb: target };
            \\    return holder.cb();
            \\}
            \\pub fn main(): i32 => 0;
            ++ "\n",
        },
        .{
            .label = "cli_non_kebab_long_flag_e0510",
            .expected_code = .e0510_compile_assertion_failed,
            .source =
            \\use cx/cli;
            \\@cli_command(name: "bad-kebab", version: "0.1.0", about: "Non-kebab probe")
            \\struct BadKebabCli {
            \\    @flag(long: "CamelCase", help: "Must be lower-kebab-case")
            \\    camel: bool = false,
            \\}
            \\pub fn main(): i32 {
            \\    let argv: [str; 1] = ["bad-kebab"];
            \\    return if cli.parse_from_slice[BadKebabCli](&argv) is .Ok(_) => 0 else 1;
            \\}
            ++ "\n",
        },
        .{
            .label = "cli_single_letter_long_flag_e0510",
            .expected_code = .e0510_compile_assertion_failed,
            .source =
            \\use cx/cli;
            \\@cli_command(name: "bad-single-long", version: "0.1.0", about: "Single-letter long probe")
            \\struct BadSingleLongCli {
            \\    @flag(long: "x", help: "Single-letter flag must use short")
            \\    x_flag: bool = false,
            \\}
            \\pub fn main(): i32 {
            \\    let argv: [str; 1] = ["bad-single-long"];
            \\    return if cli.parse_from_slice[BadSingleLongCli](&argv) is .Ok(_) => 0 else 1;
            \\}
            ++ "\n",
        },
    };

    for (strict_fail_cases, 0..) |case_item, idx| {
        const fid = FileId.fromInt(400 + @as(u32, @intCast(idx)));
        var path_buf: [64]u8 = undefined;
        try mountUserSourceIntoDb(
            &db,
            &vfs_map,
            fid,
            try std.fmt.bufPrint(&path_buf, "src/reg_fail_{d}.cx", .{idx}),
            case_item.source,
        );
        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        try collectReachableAndActiveDiagnostics(allocator, &db, fid, std_bundle.asSlice(), &sink);
        if (!sinkHasCode(&sink, case_item.expected_code)) {
            dumpDiagnostics(case_item.label, &sink);
        }
        try std.testing.expect(sinkHasCode(&sink, case_item.expected_code));
    }

    // [3] Bare non-`Copy` `String` passed to `S.BOLD(heap_str)` is rejected (`E0421` / overload failure):
    {
        const bad_bold_fid = FileId.fromInt(420);
        try mountUserSourceIntoDb(
            &db,
            &vfs_map,
            bad_bold_fid,
            "src/bad_bold_string.cx",
            \\use cx/ansi.S;
            \\use cx/str.String;
            \\pub fn main(): i32 {
            \\    let heap_str = String.from_str("non-copy");
            \\    let bad = S.BOLD(heap_str);
            \\    return bad.value.len() as% i32;
            \\}
            ++ "\n",
        );
        var bold_sink = DiagnosticSink.init(allocator);
        defer bold_sink.deinit();
        try collectReachableAndActiveDiagnostics(allocator, &db, bad_bold_fid, std_bundle.asSlice(), &bold_sink);
        try std.testing.expect(bold_sink.hasErrors());
    }

    // [4] `&self` callable field inside misaligned `@repr(C, packed: true)` struct is rejected:
    {
        const packed_fid = FileId.fromInt(421);
        try mountUserSourceIntoDb(
            &db,
            &vfs_map,
            packed_fid,
            "src/packed_callable_field.cx",
            \\struct RefCallable {
            \\    code: u32,
            \\}
            \\impl RefCallable {
            \\    pub fn call(&self): u32 => self.code;
            \\}
            \\@repr(C, packed: true)
            \\struct PackedHolder {
            \\    tag: u8,
            \\    cb: RefCallable,
            \\}
            \\pub fn invoke_packed(holder: &PackedHolder, /): u32 => holder.cb();
            \\pub fn main(): i32 => 0;
            ++ "\n",
        );
        var packed_sink = DiagnosticSink.init(allocator);
        defer packed_sink.deinit();
        try collectReachableAndActiveDiagnostics(allocator, &db, packed_fid, std_bundle.asSlice(), &packed_sink);
        try std.testing.expect(!sinkHasCode(&packed_sink, .e0440_invalid_repr_or_inline_attribute));
        const has_packed_err = sinkHasCode(&packed_sink, .e0441_unaligned_packed_field_borrow) or
            sinkHasCode(&packed_sink, .e0312_unproven_ffi_slice_len);
        if (!has_packed_err) dumpDiagnostics("packed_callable_field", &packed_sink);
        try std.testing.expect(has_packed_err);
    }

    // [5] Nested `@attribute` array repeat `@my_attr([[[0; 4096]; 4096]; 4096])` terminates within bounded memory:
    {
        const bomb_fid = FileId.fromInt(422);
        try mountUserSourceIntoDb(
            &db,
            &vfs_map,
            bomb_fid,
            "src/attr_repeat_bomb.cx",
            \\@attribute_schema(targets: .Struct)
            \\pub struct MyAttr {
            \\    pub cube: &[[[i32; 4096]; 4096]] = &[],
            \\}
            \\@my_attr([[[0; 4096]; 4096]; 4096])
            \\pub struct BombTarget {
            \\    pub val: i32,
            \\}
            \\@unknown_attr([[[0; 4096]; 4096]; 4096])
            \\pub struct RawBombTarget {
            \\    pub val: i32,
            \\}
            \\pub fn main(): i32 => 0;
            ++ "\n",
        );
        var bomb_sink = DiagnosticSink.init(allocator);
        defer bomb_sink.deinit();
        try collectReachableAndActiveDiagnostics(allocator, &db, bomb_fid, std_bundle.asSlice(), &bomb_sink);
        for ((try db.extractItemTree(bomb_fid)).entries) |entry| {
            _ = db.getDefSideTables(entry.def_id) catch {};
        }
    }

    // [6] Nursery `&mut T` ref-capture reborrow emits `E0309` on concurrent writers while allowing concurrent readers:
    {
        const race_fid = FileId.fromInt(423);
        try mountUserSourceIntoDb(
            &db,
            &vfs_map,
            race_fid,
            "src/nursery_mut_reborrow_race.cx",
            \\use cx/async.task_group;
            \\pub async fn concurrent_writers(): i32 {
            \\    var count: i32 = 0;
            \\    return task_group(|grp| {
            \\        let first_h = grp.spawn(async { count += 1; });
            \\        let second_h = grp.spawn(async { count += 2; });
            \\        first_h.join().await;
            \\        second_h.join().await;
            \\        count
            \\    }).await;
            \\}
            ++ "\n",
        );
        var race_sink = DiagnosticSink.init(allocator);
        defer race_sink.deinit();
        try collectReachableAndActiveDiagnostics(allocator, &db, race_fid, std_bundle.asSlice(), &race_sink);
        if (!sinkHasCode(&race_sink, .e0309_concurrent_exclusivity_or_escape)) {
            dumpDiagnostics("nursery_mut_reborrow_race", &race_sink);
        }
        try std.testing.expect(sinkHasCode(&race_sink, .e0309_concurrent_exclusivity_or_escape));

        const read_fid = FileId.fromInt(424);
        try mountUserSourceIntoDb(
            &db,
            &vfs_map,
            read_fid,
            "src/nursery_shared_reborrow_ok.cx",
            \\use cx/async.task_group;
            \\pub async fn concurrent_readers(): i32 {
            \\    var count: i32 = 10;
            \\    count += 5;
            \\    return task_group(|grp| {
            \\        let first_h = grp.spawn(async { count + 1 });
            \\        let second_h = grp.spawn(async { count + 2 });
            \\        let left_v = first_h.join().await;
            \\        let right_v = second_h.join().await;
            \\        left_v + right_v
            \\    }).await;
            \\}
            ++ "\n",
        );
        var read_sink = DiagnosticSink.init(allocator);
        defer read_sink.deinit();
        try collectReachableAndActiveDiagnostics(allocator, &db, read_fid, std_bundle.asSlice(), &read_sink);
        if (read_sink.hasErrors()) dumpDiagnostics("nursery_shared_reborrow_ok", &read_sink);
        try std.testing.expect(!read_sink.hasErrors());
    }

    // [7] Concrete and generic enum variant tuple constructors accept `Move` (`String`) payloads without false `E0421`:
    {
        const variant_fid = FileId.fromInt(425);
        try mountUserSourceIntoDb(
            &db,
            &vfs_map,
            variant_fid,
            "src/enum_variant_move_payload_ok.cx",
            \\use cx/str.String;
            \\pub enum CowText {
            \\    Borrowed(str),
            \\    Owned(String),
            \\}
            \\pub enum GenericWrap[T] {
            \\    Empty,
            \\    Val(T),
            \\}
            \\pub fn build_variants(): i32 {
            \\    let cow = CowText.Owned(String.from_str("owned"));
            \\    let wrapped = GenericWrap[String].Val(String.from_str("generic"));
            \\    let a_len: usize = match cow {
            \\        .Borrowed(text) => text.len(),
            \\        .Owned(buf) => buf.len(),
            \\    };
            \\    let b_len: usize = match wrapped {
            \\        .Empty => 0,
            \\        .Val(buf) => buf.len(),
            \\    };
            \\    return (a_len + b_len) as% i32;
            \\}
            ++ "\n",
        );
        var variant_sink = DiagnosticSink.init(allocator);
        defer variant_sink.deinit();
        try collectReachableAndActiveDiagnostics(allocator, &db, variant_fid, std_bundle.asSlice(), &variant_sink);
        if (variant_sink.hasErrors()) dumpDiagnostics("enum_variant_move_payload_ok", &variant_sink);
        try std.testing.expect(!variant_sink.hasErrors());
    }
}

test "test_phase114e_toml_v11_omitted_seconds_and_utc_offset_serde" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const serde_temporal_src =
        \\/# TOML v1.1 Omitted-Second `DateTime`/`CivilTime` and `UtcOffset` Serde Verification
        \\/#
        \\/# Verifies `toml.from_str` unquoted TOML v1.1 `DateTime` (`2026-12-25 20:30Z`) and `CivilTime` (`07:32`)
        \\/# deserialization plus `json` and `toml` `UtcOffset` (`"+05:30"`, `"Z"`, `"-00:00"` -> `UTC`) round-trips.
        \\
        \\use cx/mem.Arena;
        \\use cx/serde/json;
        \\use cx/serde/toml;
        \\use cx/time.{CivilDate, CivilTime, DateTime, UtcOffset};
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Deployment schedule struct carrying typed `DateTime`, `CivilTime`, and `UtcOffset` fields.
        \\@derive(Copy, Equatable, Serialize, Deserialize)
        \\struct DeploySchedule {
        \\    /| Release window UTC timestamp (parsed from unquoted TOML v1.1 `2026-12-25 20:30Z`).
        \\    launch_at: DateTime,
        \\    /| Daily maintenance wall-clock start time (parsed from unquoted TOML v1.1 `07:32`).
        \\    daily_window: CivilTime,
        \\    /| Operator timezone offset.
        \\    tz_offset: UtcOffset,
        \\}
        \\
        \\/| Wrapper struct testing `UtcOffset` serialization and deserialization across JSON and TOML.
        \\@derive(Copy, Equatable, Serialize, Deserialize)
        \\struct OffsetEnvelope {
        \\    /| Primary offset (`+05:30`).
        \\    india: UtcOffset,
        \\    /| Canonical UTC (`Z`).
        \\    zulu: UtcOffset,
        \\    /| Signed negative zero (`-00:00` normalized to `UtcOffset.UTC`).
        \\    neg_zero: UtcOffset,
        \\}
        \\
        \\// ---------------------------------------- MAIN -----------------------------------------
        \\pub fn main(): i32 {
        \\    var arena = Arena.new();
        \\    let raw_toml = "launch_at = 2026-12-25 20:30Z\ndaily_window = 07:32\ntz_offset = \"+05:30\"\n";
        \\    let sched_res = toml.from_str[DeploySchedule](&mut arena, raw_toml);
        \\    let india_off = UtcOffset.from_hms(1_i8, 5_u8, 30_u8) catch {
        \\        (own arena).release();
        \\        return 1;
        \\    };
        \\    if sched_res is .Ok(sched) {
        \\        let exp_dt = DateTime {
        \\            date: CivilDate { year: 2026, month: 12, day: 25 },
        \\            offset: UtcOffset.UTC,
        \\            time: CivilTime { hour: 20, minute: 30, second: 0, nanosecond: 0 },
        \\        };
        \\        let exp_tm = CivilTime { hour: 7, minute: 32, second: 0, nanosecond: 0 };
        \\        if sched.launch_at != exp_dt or sched.daily_window != exp_tm or sched.tz_offset != india_off {
        \\            (own arena).release();
        \\            return 2;
        \\        }
        \\    } else {
        \\        (own arena).release();
        \\        return 3;
        \\    }
        \\
        \\    let raw_json = "{\"india\":\"+05:30\",\"zulu\":\"Z\",\"neg_zero\":\"-00:00\"}";
        \\    let j_env = json.from_str[OffsetEnvelope](&mut arena, raw_json) catch {
        \\        (own arena).release();
        \\        return 4;
        \\    };
        \\    if j_env.india != india_off or j_env.zulu != UtcOffset.UTC or j_env.neg_zero != UtcOffset.UTC {
        \\        (own arena).release();
        \\        return 5;
        \\    }
        \\    let j_encoded = json.to_string(&j_env) catch {
        \\        (own arena).release();
        \\        return 6;
        \\    };
        \\    let j_round = json.from_str[OffsetEnvelope](&mut arena, j_encoded.as_str()) catch {
        \\        (own arena).release();
        \\        return 7;
        \\    };
        \\    if j_round != j_env {
        \\        (own arena).release();
        \\        return 8;
        \\    }
        \\
        \\    let raw_off_toml = "india = \"+05:30\"\nzulu = \"Z\"\nneg_zero = \"-00:00\"\n";
        \\    let t_env = toml.from_str[OffsetEnvelope](&mut arena, raw_off_toml) catch {
        \\        (own arena).release();
        \\        return 9;
        \\    };
        \\    if t_env != j_env {
        \\        (own arena).release();
        \\        return 10;
        \\    }
        \\    let t_encoded = toml.to_string(&t_env) catch {
        \\        (own arena).release();
        \\        return 11;
        \\    };
        \\    let t_round = toml.from_str[OffsetEnvelope](&mut arena, t_encoded.as_str()) catch {
        \\        (own arena).release();
        \\        return 12;
        \\    };
        \\    (own arena).release();
        \\    return if t_round == j_env => 0 else 13;
        \\}
    ++ "\n";

    try assertFourTierDevAndReleasePass(allocator, io, "phase114e_toml_v11_temporal_serde", serde_temporal_src);
}

test "test_phase114e_lsp_document_color_and_color_presentation_all_13_ctors_and_interps" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const tmp_dir = try createIsolatedTmpDir(allocator, io, "lsp_colors");
    defer {
        std.Io.Dir.cwd().deleteTree(io, tmp_dir) catch {};
        allocator.free(tmp_dir);
    }

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{});
    defer session.deinit();
    session.bindInternalPointers();

    const doc_uri = "file:///workspace/src/colors_showcase.cx";
    const doc_src =
        \\/# LSP Color Swatch & Picker Presentation Fixture
        \\/#
        \\/# Exercises all `13` canonical `cx/color` and `cx/ansi` constructors, `f"…"` holes, and non-matches.
        \\
        \\use cx/ansi.{S, Style, TermColor};
        \\use cx/color.Color;
        \\use cx/str.String;
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| User-defined shadow type that must NEVER produce false color swatches.
        \\struct FakeColor {}
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\impl FakeColor {
        \\    /| Unrelated user `hex` helper returning `usize`.
        \\    pub fn hex(raw: str, /): usize => raw.len();
        \\}
        \\
        \\pub fn demo_swatches(dyn_hex: str, /): usize {
        \\    let c1 = Color.hex("#369");
        \\    let c2 = Color.parse_hex("#11223380") catch Color.BLACK;
        \\    let c3 = Color.rgb(255_u8, 128_u8, 0_u8);
        \\    let c4 = Color.rgba(16_u8, 32_u8, 64_u8, 128_u8);
        \\    let c5 = Color.from_u24(0xABCDEF_u32);
        \\    let t1 = TermColor.hex(r"#445566");
        \\    let t2 = TermColor.rgb(10_u8, 20_u8, 30_u8);
        \\    let s1: Style = S.hex("#778899");
        \\    let s2: Style = S.rgb(40_u8, 50_u8, 60_u8);
        \\    let s3: Style = S.BG.hex("#AABBCC");
        \\    let s4: Style = S.BG.rgb(70_u8, 80_u8, 90_u8);
        \\    let s5: Style = s1.ul_hex("#DDEEFF");
        \\    let s6: Style = s2.ul_rgb(100_u8, 110_u8, 120_u8);
        \\    // λ multi-byte prefix + `f"…"` interpolation hole color constructors:
        \\    let interp = String.fmt(f"λ {S.BG.hex("#13579B")("OK")} {Color.rgb(1_u8, 2_u8, 3_u8)}");
        \\    // Non-matches (`dyn_hex` runtime var + `FakeColor.hex`):
        \\    _ = Color.parse_hex(dyn_hex);
        \\    let fake_n = FakeColor.hex("#FF0000");
        \\    return (c1.red as usize) + (c2.alpha as usize) + (c3.red as usize) + (c4.alpha as usize)
        \\        + (c5.blue as usize) + (if t1 == t2 => 1_usize else 0_usize)
        \\        + (if (s3 | s4 | s5 | s6) == Style.PLAIN => 0_usize else 1_usize)
        \\        + interp.len() + fake_n;
        \\}
    ++ "\n";

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);

    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":" ++
            "{\"processId\":null,\"rootUri\":\"file:///workspace\",\"capabilities\":{}}}",
    );
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");

    // `didOpen`:
    {
        var open_msg = std.Io.Writer.Allocating.init(allocator);
        defer open_msg.deinit();
        try open_msg.writer.writeAll("{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{\"textDocument\":{\"uri\":");
        try writeEscapedJsonString(&open_msg.writer, doc_uri);
        try open_msg.writer.writeAll(",\"languageId\":\"corex\",\"version\":1,\"text\":");
        try writeEscapedJsonString(&open_msg.writer, doc_src);
        try open_msg.writer.writeAll("}}}");
        try appendLspFrame(allocator, &inbound, open_msg.written());
    }

    // Request `textDocument/documentColor` (`id = 2`):
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/documentColor\"," ++
            "\"params\":{\"textDocument\":{\"uri\":\"file:///workspace/src/colors_showcase.cx\"}}}",
    );

    // Request `textDocument/colorPresentation` Case A on `Color.parse_hex("#11223380")` (`line 20`, alpha = 0.5 -> `#33669980`):
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/colorPresentation\",\"params\":" ++
            "{\"textDocument\":{\"uri\":\"file:///workspace/src/colors_showcase.cx\"}," ++
            "\"color\":{\"red\":0.2,\"green\":0.4,\"blue\":0.6,\"alpha\":0.5}," ++
            "\"range\":{\"start\":{\"line\":20,\"character\":29},\"end\":{\"line\":20,\"character\":40}}}}",
    );

    // Request `textDocument/colorPresentation` Case A on `S.BG.hex("#13579B")` inside `f"…"` hole (`line 33`, no alpha -> `"#FF0080"`):
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/colorPresentation\",\"params\":" ++
            "{\"textDocument\":{\"uri\":\"file:///workspace/src/colors_showcase.cx\"}," ++
            "\"color\":{\"red\":1.0,\"green\":0.0,\"blue\":0.5,\"alpha\":0.25}," ++
            "\"range\":{\"start\":{\"line\":33,\"character\":42},\"end\":{\"line\":33,\"character\":51}}}}",
    );

    // Request `textDocument/colorPresentation` Case B on `Color.rgb(255_u8, 128_u8, 0_u8)` (`line 21`, alpha = 0.5 -> `rgba(…)` + `hex(…)`):
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/colorPresentation\",\"params\":" ++
            "{\"textDocument\":{\"uri\":\"file:///workspace/src/colors_showcase.cx\"}," ++
            "\"color\":{\"red\":0.2,\"green\":0.4,\"blue\":0.6,\"alpha\":0.5}," ++
            "\"range\":{\"start\":{\"line\":21,\"character\":19},\"end\":{\"line\":21,\"character\":44}}}}",
    );

    // Request `textDocument/hover` on `S.hex("#778899")` (`line 26`, `character 23` -> `comptime literal: str` + `@no_panic`):
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"textDocument/hover\",\"params\":" ++
            "{\"textDocument\":{\"uri\":\"file:///workspace/src/colors_showcase.cx\"}," ++
            "\"position\":{\"line\":26,\"character\":23}}}",
    );

    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var outcome = try runLspTranscript(allocator, &session, inbound.items);
    defer outcome.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), outcome.exit_code);

    // [1] `initialize` advertises `"colorProvider":true`:
    const init_frame = findResponseFrameById(outcome.frames, 1) orelse return error.TestUnexpectedResult;
    try std.testing.expect(std.mem.indexOf(u8, init_frame, "\"colorProvider\":true") != null);

    // [2] `documentColor` returns exactly `15` swatches (`13` top-level constructors + `2` inside `f"…"` holes, `0` false matches):
    const colors_frame = findResponseFrameById(outcome.frames, 2) orelse return error.TestUnexpectedResult;
    var swatch_count: usize = 0;
    var search_pos: usize = 0;
    while (std.mem.indexOfPos(u8, colors_frame, search_pos, "\"alpha\":")) |hit_pos| {
        swatch_count += 1;
        search_pos = hit_pos + 8;
    }
    if (swatch_count != 15) {
        std.debug.print("Unexpected documentColor payload ({d} swatches):\n{s}\n", .{ swatch_count, colors_frame });
    }
    try std.testing.expectEqual(@as(usize, 15), swatch_count);

    // [3] `colorPresentation` Case A on `Color.parse_hex` preserves alpha (`80`) and shorthand `#369`:
    const pres_color_frame = findResponseFrameById(outcome.frames, 3) orelse return error.TestUnexpectedResult;
    try std.testing.expect(std.mem.indexOf(u8, pres_color_frame, "#33669980") != null);

    // [4] `colorPresentation` Case A on `S.BG.hex` inside `f"…"` hole omits alpha (`"#FF0080"`):
    const pres_interp_frame = findResponseFrameById(outcome.frames, 4) orelse return error.TestUnexpectedResult;
    try std.testing.expect(std.mem.indexOf(u8, pres_interp_frame, "\\\"#FF0080\\\"") != null);

    // [5] `colorPresentation` Case B on `Color.rgb(…)` preserves `_u8` suffixes and offers `hex("#33669980")`:
    const pres_call_frame = findResponseFrameById(outcome.frames, 5) orelse return error.TestUnexpectedResult;
    try std.testing.expect(
        std.mem.indexOf(u8, pres_call_frame, "rgba(51_u8, 102_u8, 153_u8, 128_u8)") != null or
            std.mem.indexOf(u8, pres_call_frame, "rgba(51, 102, 153, 128)") != null,
    );
    try std.testing.expect(std.mem.indexOf(u8, pres_call_frame, "hex(\\\"#33669980\\\")") != null);

    // [6] `hover` on `S.hex` renders `comptime literal: str` and `@no_panic` (`0` false `may panic` badges):
    const hover_hex_frame = findResponseFrameById(outcome.frames, 6) orelse return error.TestUnexpectedResult;
    try std.testing.expect(std.mem.indexOf(u8, hover_hex_frame, "comptime literal: str") != null);
    try std.testing.expect(std.mem.indexOf(u8, hover_hex_frame, "may panic") == null);
}

test "test_phase114e_lsp_color_aliases_field_defaults_struct_literals_and_didchange_resilience" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{});
    defer session.deinit();
    session.bindInternalPointers();

    const doc_uri = "file:///workspace/src/colors_resilience.cx";
    const doc_src =
        \\/# LSP Color Alias, Field-Default, Struct-Literal & `didChange` Resilience Fixture
        \\/#
        \\/# Exercises `Color.rgb (…)`, `use cx/ansi.S as AnsiS`, struct field defaults, and `Color { … }`.
        \\
        \\use cx/ansi.S as AnsiS;
        \\use cx/color.Color;
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Theme configuration carrying a `Color.hex` field-default expression (`getFileSideTables`).
        \\pub struct ThemeSpec {
        \\    /| Default accent color swatch.
        \\    pub accent: Color = Color.hex("#6677FF"),
        \\}
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\/| Exercises whitespace-before-paren `_u8` calls, import aliases, and `Color` struct literals.
        \\pub fn build_palette(): usize {
        \\    let spaced = Color.rgb (255_u8, 128_u8, 0_u8);
        \\    let aliased = AnsiS.rgb(10, 20, 30);
        \\    let lit = Color { red: 51_u8, green: 102_u8, blue: 153_u8, .. };
        \\    let spec = ThemeSpec { .. };
        \\    let styled = aliased(42_usize);
        \\    return (spaced.red as usize) + styled.value
        \\        + (lit.blue as usize) + (spec.accent.red as usize);
        \\}
    ++ "\n";

    // [1] Turn 1: `initialize`, `initialized`, `didOpen`, and `documentColor` (`id = 2`):
    var turn1_in: std.ArrayListUnmanaged(u8) = .empty;
    defer turn1_in.deinit(allocator);
    try appendLspFrame(
        allocator,
        &turn1_in,
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":" ++
            "{\"processId\":null,\"rootUri\":\"file:///workspace\",\"capabilities\":{}}}",
    );
    try appendLspFrame(allocator, &turn1_in, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    {
        var open_msg = std.Io.Writer.Allocating.init(allocator);
        defer open_msg.deinit();
        try open_msg.writer.writeAll("{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{\"textDocument\":{\"uri\":");
        try writeEscapedJsonString(&open_msg.writer, doc_uri);
        try open_msg.writer.writeAll(",\"languageId\":\"corex\",\"version\":1,\"text\":");
        try writeEscapedJsonString(&open_msg.writer, doc_src);
        try open_msg.writer.writeAll("}}}");
        try appendLspFrame(allocator, &turn1_in, open_msg.written());
    }
    try appendLspFrame(
        allocator,
        &turn1_in,
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/documentColor\"," ++
            "\"params\":{\"textDocument\":{\"uri\":\"file:///workspace/src/colors_resilience.cx\"}}}",
    );

    var turn1_out = try runLspTranscript(allocator, &session, turn1_in.items);
    defer turn1_out.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), turn1_out.exit_code);

    const colors_t1 = findResponseFrameById(turn1_out.frames, 2) orelse return error.TestUnexpectedResult;
    var parsed_t1 = try std.json.parseFromSlice(std.json.Value, allocator, colors_t1, .{});
    defer parsed_t1.deinit();
    const swatch_arr = parsed_t1.value.object.get("result").?.array.items;
    if (swatch_arr.len != 4) {
        std.debug.print("Expected 4 swatches in colors_resilience.cx, got {d}:\n{s}\n", .{ swatch_arr.len, colors_t1 });
    }
    try std.testing.expectEqual(@as(usize, 4), swatch_arr.len);

    // Locate each swatch's reported `range` by its RGB signature so `colorPresentation` tests exact spans:
    var spaced_range: ?std.json.Value = null;
    var aliased_range: ?std.json.Value = null;
    var lit_range: ?std.json.Value = null;
    var default_range: ?std.json.Value = null;
    for (swatch_arr) |sw_val| {
        const col_obj = sw_val.object.get("color").?.object;
        const r_val: f64 = switch (col_obj.get("red").?) {
            .float => |flt| flt,
            .integer => |int_v| @floatFromInt(int_v),
            else => -1.0,
        };
        const b_val: f64 = switch (col_obj.get("blue").?) {
            .float => |flt| flt,
            .integer => |int_v| @floatFromInt(int_v),
            else => -1.0,
        };
        const rng_val = sw_val.object.get("range").?;
        if (r_val > 0.95 and b_val < 0.05) {
            spaced_range = rng_val;
        } else if (r_val < 0.06 and b_val < 0.15) {
            aliased_range = rng_val;
        } else if (r_val > 0.18 and r_val < 0.22 and b_val > 0.58 and b_val < 0.62) {
            lit_range = rng_val;
        } else if (r_val > 0.38 and r_val < 0.42 and b_val > 0.95) {
            default_range = rng_val;
        }
    }
    try std.testing.expect(spaced_range != null and aliased_range != null and lit_range != null and default_range != null);

    // [2] Turn 2: `colorPresentation` on `Color.rgb (255_u8, …)` (`id=3`), `make_rgb(…)` (`id=4`), & `Color { … }` (`id=5`):
    var turn2_in: std.ArrayListUnmanaged(u8) = .empty;
    defer turn2_in.deinit(allocator);
    for ([_]struct { id: u32, rng: std.json.Value }{
        .{ .id = 3, .rng = spaced_range.? },
        .{ .id = 4, .rng = aliased_range.? },
        .{ .id = 5, .rng = lit_range.? },
    }) |req_spec| {
        const start_obj = req_spec.rng.object.get("start").?.object;
        const end_obj = req_spec.rng.object.get("end").?.object;
        var req_alloc = std.Io.Writer.Allocating.init(allocator);
        defer req_alloc.deinit();
        try req_alloc.writer.print(
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/colorPresentation\",\"params\":" ++
                "{{\"textDocument\":{{\"uri\":\"file:///workspace/src/colors_resilience.cx\"}}," ++
                "\"color\":{{\"red\":0.2,\"green\":0.4,\"blue\":0.6,\"alpha\":1.0}}," ++
                "\"range\":{{\"start\":{{\"line\":{d},\"character\":{d}}},\"end\":{{\"line\":{d},\"character\":{d}}}}}}}}}",
            .{
                req_spec.id,
                start_obj.get("line").?.integer,
                start_obj.get("character").?.integer,
                end_obj.get("line").?.integer,
                end_obj.get("character").?.integer,
            },
        );
        try appendLspFrame(allocator, &turn2_in, req_alloc.written());
    }

    var turn2_out = try runLspTranscript(allocator, &session, turn2_in.items);
    defer turn2_out.deinit(allocator);
    const pres_spaced = findResponseFrameById(turn2_out.frames, 3) orelse return error.TestUnexpectedResult;
    try std.testing.expect(std.mem.indexOf(u8, pres_spaced, "51_u8, 102_u8, 153_u8") != null);
    const pres_alias = findResponseFrameById(turn2_out.frames, 4) orelse return error.TestUnexpectedResult;
    try std.testing.expect(std.mem.indexOf(u8, pres_alias, "rgb(51, 102, 153)") != null);
    const pres_struct = findResponseFrameById(turn2_out.frames, 5) orelse return error.TestUnexpectedResult;
    try std.testing.expect(
        std.mem.indexOf(u8, pres_struct, "51_u8") != null and
            std.mem.indexOf(u8, pres_struct, "153_u8") != null,
    );

    // [3] Turn 3: Ranged `didChange` breaking `line 18` (`AnsiS.rgb(10, 20, 30);` -> `AnsiS.rgb(10, @@@`) + 6 LSP queries:
    var turn3_in: std.ArrayListUnmanaged(u8) = .empty;
    defer turn3_in.deinit(allocator);
    try appendLspDidChangeRangeFrame(
        allocator,
        &turn3_in,
        doc_uri,
        2,
        18,
        18,
        18,
        40,
        "AnsiS.rgb(10, @@@",
    );
    try appendLspFrame(
        allocator,
        &turn3_in,
        "{\"jsonrpc\":\"2.0\",\"id\":10,\"method\":\"textDocument/documentColor\"," ++
            "\"params\":{\"textDocument\":{\"uri\":\"file:///workspace/src/colors_resilience.cx\"}}}",
    );
    try appendLspFrame(
        allocator,
        &turn3_in,
        "{\"jsonrpc\":\"2.0\",\"id\":11,\"method\":\"textDocument/colorPresentation\",\"params\":" ++
            "{\"textDocument\":{\"uri\":\"file:///workspace/src/colors_resilience.cx\"}," ++
            "\"color\":{\"red\":0.2,\"green\":0.4,\"blue\":0.6,\"alpha\":1.0}," ++
            "\"range\":{\"start\":{\"line\":11,\"character\":34},\"end\":{\"line\":11,\"character\":43}}}}",
    );
    try appendLspFrame(
        allocator,
        &turn3_in,
        "{\"jsonrpc\":\"2.0\",\"id\":12,\"method\":\"textDocument/semanticTokens/full\"," ++
            "\"params\":{\"textDocument\":{\"uri\":\"file:///workspace/src/colors_resilience.cx\"}}}",
    );
    try appendLspFrame(
        allocator,
        &turn3_in,
        "{\"jsonrpc\":\"2.0\",\"id\":13,\"method\":\"textDocument/hover\",\"params\":" ++
            "{\"textDocument\":{\"uri\":\"file:///workspace/src/colors_resilience.cx\"}," ++
            "\"position\":{\"line\":9,\"character\":12}}}",
    );
    try appendLspFrame(
        allocator,
        &turn3_in,
        "{\"jsonrpc\":\"2.0\",\"id\":14,\"method\":\"textDocument/definition\",\"params\":" ++
            "{\"textDocument\":{\"uri\":\"file:///workspace/src/colors_resilience.cx\"}," ++
            "\"position\":{\"line\":20,\"character\":16}}}",
    );
    try appendLspFrame(
        allocator,
        &turn3_in,
        "{\"jsonrpc\":\"2.0\",\"id\":15,\"method\":\"textDocument/prepareRename\",\"params\":" ++
            "{\"textDocument\":{\"uri\":\"file:///workspace/src/colors_resilience.cx\"}," ++
            "\"position\":{\"line\":17,\"character\":9}}}",
    );

    var turn3_out = try runLspTranscript(allocator, &session, turn3_in.items);
    defer turn3_out.deinit(allocator);
    var saw_non_empty_diag = false;
    for (turn3_out.frames) |frame| {
        try std.testing.expect(std.mem.indexOf(u8, frame, "-32603") == null);
        if (std.mem.indexOf(u8, frame, "\"method\":\"textDocument/publishDiagnostics\"") != null and
            std.mem.indexOf(u8, frame, "\"diagnostics\":[{") != null)
        {
            saw_non_empty_diag = true;
        }
    }
    try std.testing.expect(saw_non_empty_diag);
    for ([_]u32{ 10, 11, 12, 13, 14, 15 }) |req_id| {
        const resp_frame = findResponseFrameById(turn3_out.frames, req_id) orelse return error.TestUnexpectedResult;
        try std.testing.expect(std.mem.indexOf(u8, resp_frame, "\"result\":") != null);
    }

    // [4] Turn 4: Ranged `didChange` restoring `AnsiS.rgb(10, 20, 30);` -> `0` diagnostics & all `4` swatches restored:
    var turn4_in: std.ArrayListUnmanaged(u8) = .empty;
    defer turn4_in.deinit(allocator);
    try appendLspDidChangeRangeFrame(
        allocator,
        &turn4_in,
        doc_uri,
        3,
        18,
        18,
        18,
        35,
        "AnsiS.rgb(10, 20, 30);",
    );
    try appendLspFrame(
        allocator,
        &turn4_in,
        "{\"jsonrpc\":\"2.0\",\"id\":20,\"method\":\"textDocument/documentColor\"," ++
            "\"params\":{\"textDocument\":{\"uri\":\"file:///workspace/src/colors_resilience.cx\"}}}",
    );
    try appendLspFrame(allocator, &turn4_in, "{\"jsonrpc\":\"2.0\",\"id\":21,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &turn4_in, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var turn4_out = try runLspTranscript(allocator, &session, turn4_in.items);
    defer turn4_out.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), turn4_out.exit_code);
    var saw_cleared_diag = false;
    for (turn4_out.frames) |frame| {
        try std.testing.expect(std.mem.indexOf(u8, frame, "-32603") == null);
        if (std.mem.indexOf(u8, frame, "\"method\":\"textDocument/publishDiagnostics\"") != null and
            std.mem.indexOf(u8, frame, "\"diagnostics\":[]") != null)
        {
            saw_cleared_diag = true;
        }
    }
    try std.testing.expect(saw_cleared_diag);

    const colors_t4 = findResponseFrameById(turn4_out.frames, 20) orelse return error.TestUnexpectedResult;
    var parsed_t4 = try std.json.parseFromSlice(std.json.Value, allocator, colors_t4, .{});
    defer parsed_t4.deinit();
    try std.testing.expectEqual(@as(usize, 4), parsed_t4.value.object.get("result").?.array.items.len);
}

test "test_phase114e_stdlib_inline_cx_unit_suites_pass" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const repo_root = try std.Io.Dir.cwd().realPathFileAlloc(io, ".", allocator);
    defer allocator.free(repo_root);
    const shared_scratch = try std.fs.path.join(
        allocator,
        &.{ repo_root, ".zig-cache/phase114e_tmp_shared_stdlib_tests" },
    );
    defer {
        std.Io.Dir.cwd().deleteTree(io, shared_scratch) catch {};
        allocator.free(shared_scratch);
    }
    try std.Io.Dir.cwd().createDirPath(io, shared_scratch);

    var env_map = try initIsolatedEnvMap(allocator, io, shared_scratch);
    defer env_map.deinit();

    var out_alloc = std.Io.Writer.Allocating.init(allocator);
    defer out_alloc.deinit();
    var err_alloc = std.Io.Writer.Allocating.init(allocator);
    defer err_alloc.deinit();

    const rc = try router.runCli(
        allocator,
        io,
        &env_map,
        &.{
            "--color=never",
            "test",
            "--internal-core",
            "--format=ndjson",
            "stdlib/cx/color.cx",
            "stdlib/cx/ansi.cx",
            "stdlib/cx/cli.cx",
            "stdlib/cx/time.cx",
        },
        &out_alloc.writer,
        &err_alloc.writer,
    );
    if (rc != 0) {
        std.debug.print(
            "stdlib inline tests failed (rc={d}):\nstdout:\n{s}\nstderr:\n{s}\n",
            .{ rc, out_alloc.written(), err_alloc.written() },
        );
    }
    try std.testing.expectEqual(@as(u8, 0), rc);

    const ndjson_out = out_alloc.written();
    try std.testing.expect(std.mem.indexOf(u8, ndjson_out, "\"ok\":true") != null);
    try std.testing.expect(std.mem.indexOf(u8, ndjson_out, "\"failed\":0") != null);

    var passed_tests: i64 = 0;
    var lines_it = std.mem.splitScalar(u8, ndjson_out, '\n');
    while (lines_it.next()) |raw_line| {
        const line = std.mem.trim(u8, raw_line, " \t\r");
        if (line.len == 0) continue;
        var parsed_line = try std.json.parseFromSlice(std.json.Value, allocator, line, .{});
        defer parsed_line.deinit();
        if (parsed_line.value.object.get("k")) |k_val| {
            if (k_val == .string and std.mem.eql(u8, k_val.string, "sum")) {
                if (parsed_line.value.object.get("passed")) |passed_val| {
                    passed_tests = passed_val.integer;
                }
            }
        }
    }
    try std.testing.expect(passed_tests >= 20);
}

test "test_phase114e_four_tier_parity_color_ansi_cli_v2_sw034_time_and_toml" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const app_src =
        \\/# Phase 11.4e (`STD-08` & `SW-034`) 4-Tier Differential Parity Suite
        \\/#
        \\/# Verifies `cx/color`, `cx/ansi`, `cx/cli` v2, `SW-034` (`plural`, `json.to_string`, `ignore_ascii_case`),
        \\/# `cx/time` Neri-Schneider EAF civil calendar, and `cx/serde/toml` datetime unification across all 4 tiers.
        \\
        \\use cx/ansi & .{
        \\    ColorChoice,
        \\    GradientSpec,
        \\    S,
        \\    Style,
        \\    StyleStack,
        \\    Term,
        \\    TermCaps,
        \\    TermColor,
        \\    format_string,
        \\    strip_ansi_in,
        \\    truncate_in,
        \\    visible_width,
        \\    wrap_ansi_streaming,
        \\    write_gradient,
        \\    write_padded_center,
        \\};
        \\use cx/cli & .{
        \\    BoxOptions,
        \\    CliError,
        \\    KeyEvent,
        \\    KeyMods,
        \\    ProgressBarGuard,
        \\    ShellKind,
        \\    ThrobberGuard,
        \\    parse_from_slice,
        \\    write_banner,
        \\    write_box,
        \\    write_completions,
        \\    write_log,
        \\};
        \\use cx/col.Map;
        \\use cx/color.{Ansi16, Color, GradientStop, Oklab};
        \\use cx/io.{SliceWriter, Writer};
        \\use cx/mem.{
        \\    Arena,
        \\    disable_alloc_telemetry,
        \\    enable_alloc_telemetry,
        \\    reset_alloc_telemetry,
        \\    snapshot_alloc_telemetry,
        \\};
        \\use cx/serde/json;
        \\use cx/serde/toml;
        \\use cx/str & .{format_into, plural};
        \\use cx/sync.Once;
        \\use cx/time.{CivilDate, CivilTime, DateTime, UtcOffset, Weekday};
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| `@cli_command` v2 fixture testing `short_alias`, `default_missing`, `choices`, and `-vvv`.
        \\@derive(Copy, Equatable, Clone, Debug)
        \\@cli_command(name: "corex-tool", version: "0.1.0", about: "Build {cmd}", examples: &[
        \\    ("{cmd} -nt -vvv --color", "Run {cmd}"),
        \\],)
        \\struct ToolV2Cli {
        \\    /| Optional color mode (`--color[=WHEN]`, bare `--color` -> `"always"`).
        \\    @arg(long: "color", value_name: "WHEN", help: "Color mode", default_missing: "always", choices: &[
        \\        "auto",
        \\        "always",
        \\        "never",
        \\    ],)
        \\    color: ColorChoice = .Auto,
        \\    /| Multi-char short alias (`-nt`, `--no-trace`).
        \\    @flag(short_alias: "nt", long: "no-trace", help: "Disable trace")
        \\    no_trace: bool = false,
        \\    /| Counted verbosity (`-v` / `-vvv`).
        \\    @flag(short: 'v', long: "verbose", help: "Verbosity count")
        \\    verbose: u8 = 0,
        \\}
        \\
        \\/| Minimal serializable struct testing `SW-034` `json.to_string(*, pretty: true)`.
        \\@derive(Copy, Equatable, Serialize, Deserialize)
        \\struct SampleJsonCfg {
        \\    /| Port value.
        \\    port: u16,
        \\}
        \\
        \\/| Theme struct verifying `STD-08` Workload 5 field-callable `theme.accent(val)` nominal `.call` dispatch.
        \\@derive(Copy, Equatable, Clone)
        \\struct ThemePalette {
        \\    /| Accent terminal style.
        \\    accent: Style,
        \\}
        \\
        \\/| Packed `bit_field` regression fixture verifying `@derive(Equatable, Comparable, Hash, Default, Debug)`.
        \\@derive(Copy, Equatable, Comparable, Hash, Default, Debug)
        \\bit_field RegProbeBits: u16 {
        \\    /| Low 1-bit flag (`bit 0`).
        \\    enabled: bool,
        \\    /| Signed 4-bit delta (`bits 1..=4`, `-8..=7`).
        \\    delta: i8[4],
        \\    _: 3 = 0b101,
        \\    /| High 8-bit tag (`bits 8..=15`).
        \\    code: u8,
        \\}
        \\
        \\// -------------------------------------- INTERNALS --------------------------------------
        \\/| Verifies `cx/color` perceptual math, APCA/WCAG contrast, and `0 B`-table ANSI quantization.
        \\fn is_color_ok(): bool {
        \\    let c_hex = Color.hex("#336699CC");
        \\    let c_parsed = Color.parse_hex("0x336699CC") catch return false;
        \\    if c_hex != c_parsed { return false; }
        \\    let raw_u32: u32 = @bit_cast[u32](Color.rgba(0x11_u8, 0x22_u8, 0x33_u8, 0x44_u8));
        \\    if raw_u32 == 0_u32 { return false; }
        \\
        \\    // Neutral Oklab (`lab_a == 0, lab_b == 0`) must never produce `NaN` hue/chroma:
        \\    let neutral_lch = (Oklab { lightness: 0.5_f32, lab_a: 0.0_f32, lab_b: 0.0_f32, .. }).to_oklch();
        \\    if neutral_lch.chroma != 0.0_f32 or neutral_lch.hue != 0.0_f32 { return false; }
        \\
        \\    let red_c = Color.hex("#FF0000");
        \\    let blue_c = Color.hex("#0000FF");
        \\    let mixed = red_c.mix_oklab(blue_c, 0.5_f32);
        \\    if mixed == red_c or mixed == blue_c { return false; }
        \\    let rot = Color.hex("#FF8000").lighten(0.05_f32).darken(0.05_f32).saturate(0.1_f32).rotate_hue(360.0_f32);
        \\    if rot.alpha != 255_u8 { return false; }
        \\
        \\    // WCAG 2.1 (`21.0`) & asymmetric APCA-W3 polarity:
        \\    let wcag = Color.WHITE.contrast_wcag(Color.BLACK);
        \\    if wcag < 20.9_f32 or wcag > 21.1_f32 { return false; }
        \\    let apca_light_bg = Color.BLACK.contrast_apca(Color.WHITE);
        \\    let apca_dark_bg = Color.WHITE.contrast_apca(Color.BLACK);
        \\    if not (apca_light_bg > 100.0_f32 and apca_dark_bg < -100.0_f32) { return false; }
        \\    if Color.readable_text_on(Color.BLACK) != Color.WHITE { return false; }
        \\    if Color.readable_text_on(Color.WHITE) != Color.BLACK { return false; }
        \\    let adjusted = Color.rgb(120_u8, 120_u8, 120_u8).ensure_contrast(Color.BLACK);
        \\    if adjusted.contrast_wcag(Color.BLACK) < 4.5_f32 { return false; }
        \\
        \\    // Redmean ANSI-256 & ANSI-16 quantization without lookup tables:
        \\    if Color.rgb(255_u8, 0_u8, 0_u8).to_ansi256() != 196_u8 { return false; }
        \\    if Color.rgb(128_u8, 128_u8, 128_u8).to_ansi256() < 232_u8 { return false; }
        \\    if Color.rgb(255_u8, 0_u8, 0_u8).to_ansi16() != Ansi16.Red { return false; }
        \\    return Color.rgb(245_u8, 80_u8, 80_u8).to_ansi16() == Ansi16.BrightRed;
        \\}
        \\
        \\/| Verifies `cx/ansi` `16 B` `Style` monoid, `StyleStack` `SGR 22` transitions, UAX #29 width, & guards.
        \\fn is_ansi_ok(): bool {
        \\    if S.DIM == Style.PLAIN or S.DIM.is_plain() { return false; }
        \\    var style_map = Map[Style, u32].new();
        \\    _ = style_map.insert(Style.PLAIN, 1_u32);
        \\    _ = style_map.insert(S.DIM, 2_u32);
        \\    if style_map.len() != 2_usize { return false; }
        \\    if style_map.get(&S.DIM) is .Some(dim_v) {
        \\        if dim_v.* != 2_u32 { return false; }
        \\    } else {
        \\        return false;
        \\    }
        \\    let def_bits = RegProbeBits.default();
        \\    let neg_bits = RegProbeBits { enabled: true, delta: -3_i8, code: 9_u8 };
        \\    let pos_bits = RegProbeBits { enabled: true, delta: 2_i8, code: 1_u8 };
        \\    if def_bits.enabled or def_bits.delta != 0_i8 or def_bits.code != 0_u8 { return false; }
        \\    if (@bit_cast[u16](def_bits) & 0x00E0_u16) != (0b101_u16 << 5) { return false; }
        \\    if neg_bits == pos_bits or not (neg_bits < pos_bits and pos_bits > neg_bits) { return false; }
        \\    var bits_map = Map[RegProbeBits, u32].new();
        \\    _ = bits_map.insert(neg_bits, 11_u32);
        \\    _ = bits_map.insert(pos_bits, 22_u32);
        \\    if bits_map.len() != 2_usize { return false; }
        \\    if bits_map.get(&neg_bits) is .Some(neg_v) {
        \\        if neg_v.* != 11_u32 { return false; }
        \\    } else {
        \\        return false;
        \\    }
        \\    let once_gate = Once.new();
        \\    var once_runs = 0_u32;
        \\    once_gate.call_once(|| { once_runs += 1_u32; });
        \\    once_gate.call_once(|| { once_runs += 10_u32; });
        \\    if not once_gate.is_completed() or once_runs != 1_u32 { return false; }
        \\    if ((S.BOLD | S.RESET) | S.RED) != (S.BOLD | (S.RESET | S.RED)) { return false; }
        \\    let nested = format_string(f"{(S.BOLD | S.CYAN)(f"a {S.DIM("b")} c")}", caps: TermCaps.FULL);
        \\    if nested.as_str() != "\x1b[1;36ma \x1b[22;2mb\x1b[22;1m c\x1b[22;39m" { return false; }
        \\    let theme = ThemePalette { accent: S.BR.BLUE | S.BOLD };
        \\    let num_styled = format_string(f"{theme.accent(12.5_f64):08.2f} ms", caps: TermCaps.FULL);
        \\    if num_styled.as_str() != "\x1b[1;94m00012.50\x1b[22;39m ms" { return false; }
        \\    let link_styled = format_string(
        \\        f"{S.link("https://corex.dev", f"doc {S.BOLD("v1")}")}",
        \\        caps: TermCaps.FULL,
        \\    );
        \\    if link_styled.as_str() != "\x1b]8;;https://corex.dev\x1b\\doc \x1b[1mv1\x1b[22m\x1b]8;;\x1b\\" {
        \\        return false;
        \\    }
        \\
        \\    let gray_span = S.rgb(114_u8, 116_u8, 114_u8)("gray");
        \\    let caps256 = TermCaps { color_depth: .Ansi256, ..TermCaps.NONE };
        \\    let caps16 = TermCaps { color_depth: .Ansi16, ..TermCaps.NONE };
        \\    if format_string(f"{gray_span}", caps: caps256).as_str() != "\x1b[38;5;243mgray\x1b[39m" { return false; }
        \\    if format_string(f"{gray_span}", caps: caps16).as_str() != "\x1b[90mgray\x1b[39m" { return false; }
        \\    if format_string(f"{gray_span}", caps: TermCaps.NONE).as_str() != "gray" { return false; }
        \\
        \\    var arena = Arena.new();
        \\    var strip_arena = Arena.new();
        \\    let cjk_styled = format_string(f"{S.GREEN("你好世界")}", caps: TermCaps.FULL);
        \\    if visible_width(cjk_styled.as_str()) != 8_usize {
        \\        (own strip_arena).release();
        \\        (own arena).release();
        \\        return false;
        \\    }
        \\    let trunc = truncate_in(&mut arena, cjk_styled.as_str(), 5_usize);
        \\    let stripped = strip_ansi_in(&mut strip_arena, trunc);
        \\    let trunc_ok = visible_width(trunc) == 5_usize and stripped == "你好…";
        \\    (own strip_arena).release();
        \\    (own arena).release();
        \\    if not trunc_ok { return false; }
        \\
        \\    var buf: [u8; 256] = [0_u8; 256];
        \\    var sw = SliceWriter.new(&mut buf);
        \\    {
        \\        var out_w: Writer = sw.as_writer();
        \\        if wrap_ansi_streaming(&mut out_w, cjk_styled.as_str(), 4_usize, "<", ">") is .Err(_) {
        \\            return false;
        \\        }
        \\        if write_padded_center(&mut out_w, "ok", 6_usize) is .Err(_) { return false; }
        \\        let stops: [GradientStop; 2] = [
        \\            GradientStop { color: Color.hex("#FF0000"), position: 0.0_f32 },
        \\            GradientStop { color: Color.hex("#00FFFF"), position: 1.0_f32 },
        \\        ];
        \\        let gspec = GradientSpec { stops: &stops, .. };
        \\        if write_gradient(&mut out_w, "CX", &gspec, caps: TermCaps.FULL) is .Err(_) { return false; }
        \\        if Term.begin_sync_update(out_w, caps: TermCaps.FULL) is .Ok(var guard) {
        \\            if guard.writer().write_all(b"F") is .Err(_) {
        \\                (own guard).discard_on_err();
        \\                return false;
        \\            }
        \\            if (own guard).end_frame() is .Err(_) { return false; }
        \\        } else {
        \\            return false;
        \\        }
        \\    }
        \\    let out_s: str = cx.str.from_utf8(sw.written()) catch return false;
        \\    return out_s.contains("\x1b[?2026hF\x1b[?2026l");
        \\}
        \\
        \\/| Verifies `cx/cli` v2 widgets, zero-alloc `@cli_command` v2, and `SW-034` consolidations.
        \\fn is_cli_and_sw034_ok(): bool {
        \\    enable_alloc_telemetry();
        \\    reset_alloc_telemetry();
        \\    let argv: [str; 4] = ["corex-tool", "-nt", "-vvv", "--color"];
        \\    let parsed_res: ToolV2Cli!CliError = parse_from_slice[ToolV2Cli](&argv);
        \\    let snap = snapshot_alloc_telemetry();
        \\    disable_alloc_telemetry();
        \\    if snap.alloc_seq != 0_u64 { return false; }
        \\    if parsed_res is .Ok(opts) {
        \\        if not opts.no_trace or opts.verbose != 3_u8 or opts.color != .Always { return false; }
        \\    } else {
        \\        return false;
        \\    }
        \\
        \\    var buf: [u8; 2_048] = [0_u8; 2_048];
        \\    var sw = SliceWriter.new(&mut buf);
        \\    {
        \\        var out_w: Writer = sw.as_writer();
        \\        if write_banner(&mut out_w, "CoreX", subtitle: "STD-08", caps: TermCaps.NONE) is .Err(_) {
        \\            return false;
        \\        }
        \\        if write_box(
        \\            &mut out_w,
        \\            "你好世界宽字符裁剪\n{hr}\nClean row",
        \\            title: "Box",
        \\            options: BoxOptions { width: 16, .. },
        \\            caps: TermCaps.NONE,
        \\        ) is .Err(_) {
        \\            return false;
        \\        }
        \\        if write_log(&mut out_w, .Success, "built", scope: "cli", caps: TermCaps.NONE) is .Err(_) {
        \\            return false;
        \\        }
        \\        if write_completions[ToolV2Cli](&mut out_w, .Zsh) is .Err(_) { return false; }
        \\        if write_completions[ToolV2Cli](&mut out_w, .Fish) is .Err(_) { return false; }
        \\    }
        \\    let rendered: str = cx.str.from_utf8(sw.written()) catch return false;
        \\    if not rendered.contains("CoreX") or not rendered.contains("├") or not rendered.contains("✓") {
        \\        return false;
        \\    }
        \\
        \\    var pb = ProgressBarGuard.start(4_u64, message: "Step", caps: .Some(TermCaps.NONE));
        \\    if pb.inc(2_u64) is .Err(_) {
        \\        (own pb).discard_on_err();
        \\        return false;
        \\    }
        \\    if (own pb).finish_and_clear() is .Err(_) { return false; }
        \\    var th = ThrobberGuard.start("Spin", caps: .Some(TermCaps.NONE));
        \\    if th.tick() is .Err(_) {
        \\        (own th).discard_on_err();
        \\        return false;
        \\    }
        \\    if (own th).finish_and_clear() is .Err(_) { return false; }
        \\
        \\    // `SW-034` `plural` + `json.to_string(pretty: true)` + `ignore_ascii_case`:
        \\    var p_buf: [u8; 64] = [0_u8; 64];
        \\    if (format_into(&mut p_buf, f"{plural(0, "")}") catch "") != "0" { return false; }
        \\    if (format_into(&mut p_buf, f"{plural(2, "quiz"):>11}") catch "") != "  2 quizzes" { return false; }
        \\    let pretty_j = json.to_string(&SampleJsonCfg { port: 8080_u16 }, pretty: true) catch return false;
        \\    if not pretty_j.as_str().contains("\n  \"port\": 8080") { return false; }
        \\    let probe_s = "CoreX-Engine";
        \\    if not probe_s.equals("corex-engine", ignore_ascii_case: true) { return false; }
        \\    if not probe_s.starts_with("COREX", ignore_ascii_case: true) { return false; }
        \\    if not probe_s.ends_with("ENGINE", ignore_ascii_case: true) { return false; }
        \\    if not probe_s.contains("rex-eng", ignore_ascii_case: true) { return false; }
        \\    if probe_s.find("ENGINE", ignore_ascii_case: true) != .Some(6_usize) { return false; }
        \\    return probe_s.rfind("corex", ignore_ascii_case: true) == .Some(0_usize);
        \\}
        \\
        \\/| Verifies `cx/time` Neri-Schneider EAF civil calendar, RFC 3339/9557, and `cx/serde/toml` unification.
        \\fn is_time_and_toml_ok(): bool {
        \\    let pre_ep = DateTime.from_unix_timestamp(-1_i64, 500_000_000_u32) catch return false;
        \\    if pre_ep.date != (CivilDate { year: 1969, month: 12, day: 31 }) { return false; }
        \\    if pre_ep.date.weekday() != Weekday.Wednesday { return false; }
        \\    if pre_ep.to_unix_timestamp() != (-1_i64, 500_000_000_u32) { return false; }
        \\
        \\    // RFC 3339 §5.7 `:60` UTC `23:59` leap second + RFC 9557 critical suffix validation:
        \\    if DateTime.parse_rfc3339("1998-12-31T18:59:60-05:00") is .Err(_) { return false; }
        \\    if DateTime.parse_rfc3339("2026-07-01T10:00:60Z") is .Ok(_) { return false; }
        \\    if DateTime.parse_rfc3339("2026-12-25T20:30:19+01:00[Europe/Zurich][u-ca=iso8601]") is .Err(_) {
        \\        return false;
        \\    }
        \\    if DateTime.parse_rfc3339("2026-12-25T20:30:19+01:00[!Europe/Zurich]") is .Ok(_) { return false; }
        \\
        \\    var dt_buf: [u8; 40] = [0_u8; 40];
        \\    if pre_ep.format_rfc3339_into(&mut dt_buf) != "1969-12-31T23:59:59.500Z" { return false; }
        \\    if pre_ep.format_rfc3339_into(&mut dt_buf, frac_digits: .Some(1_u8)) != "1969-12-31T23:59:59.5Z" {
        \\        return false;
        \\    }
        \\
        \\    // Unified `cx/serde/toml` datetime validation via `cx/time`:
        \\    var arena = Arena.new();
        \\    let bad_feb29 = toml.parse_cst(&mut arena, "ts = 2026-02-29T12:00:00Z\n") is .Err(_);
        \\    let ok_v11_hm = toml.parse_cst(&mut arena, "tm = 07:32\n", spec: .V1_1) is .Ok(_);
        \\    let bad_v10_hm = toml.parse_cst(&mut arena, "tm = 07:32\n", spec: .V1_0) is .Err(_);
        \\    (own arena).release();
        \\    return bad_feb29 and ok_v11_hm and bad_v10_hm;
        \\}
        \\
        \\// ---------------------------------------- MAIN -----------------------------------------
        \\pub fn main(): i32 {
        \\    comptime {
        \\        @compile_assert(@size_of[Color]() == 4_usize and @align_of[Color]() == 4_usize, "Color == 4B");
        \\        @compile_assert(@size_of[TermColor]() == 4_usize, "TermColor == 4B");
        \\        @compile_assert(@size_of[Style]() == 16_usize and @align_of[Style]() == 4_usize, "Style == 16B");
        \\        @compile_assert(@size_of[StyleStack]() == 132_usize, "StyleStack == 132B");
        \\        @compile_assert(@size_of[KeyMods]() == 1_usize and @size_of[KeyEvent]() <= 16_usize, "KeyEvent <= 16B");
        \\        @compile_assert(@size_of[CivilDate]() == 4_usize, "CivilDate == 4B");
        \\        @compile_assert(@size_of[CivilTime]() == 8_usize, "CivilTime == 8B");
        \\        @compile_assert(@size_of[UtcOffset]() == 4_usize, "UtcOffset == 4B");
        \\        @compile_assert(@size_of[DateTime]() == 16_usize, "DateTime == 16B");
        \\        @compile_assert(@size_of[Weekday]() == 1_usize, "Weekday == 1B");
        \\        @compile_assert(@implements[RegProbeBits, Equatable](), "RegProbeBits: Equatable");
        \\        @compile_assert(@implements[RegProbeBits, Comparable](), "RegProbeBits: Comparable");
        \\        @compile_assert(@implements[RegProbeBits, Default](), "RegProbeBits: Default");
        \\    }
        \\    if not is_color_ok() { return 1; }
        \\    if not is_ansi_ok() { return 2; }
        \\    if not is_cli_and_sw034_ok() { return 3; }
        \\    if not is_time_and_toml_ok() { return 4; }
        \\    return 0;
        \\}
    ++ "\n";

    try assertFourTierDevAndReleasePass(allocator, io, "phase114e_std08_4tier", app_src);
}

test "test_phase114e_neri_schneider_full_7304484_day_proleptic_gregorian_bijection" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const tmp_dir = try createIsolatedTmpDir(allocator, io, "eaf_sweep");
    defer {
        std.Io.Dir.cwd().deleteTree(io, tmp_dir) catch {};
        allocator.free(tmp_dir);
    }

    const src_path = try std.fmt.allocPrint(allocator, "{s}/eaf_sweep.cx", .{tmp_dir});
    defer allocator.free(src_path);
    const exe_path = try std.fmt.allocPrint(
        allocator,
        "{s}/eaf_sweep{s}",
        .{ tmp_dir, if (builtin.os.tag == .windows) ".exe" else "" },
    );
    defer allocator.free(exe_path);

    // Sweeps every single proleptic Gregorian day from `-9999-01-01` (`-4,371,587`) to `9999-12-31` (`2,932,896`):
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = src_path,
        .data =
        \\/# Full `7,304,484`-Day Neri-Schneider EAF Proleptic Gregorian Bijection Verifier
        \\/#
        \\/# Asserts round-trip bijection, strict calendar successor stepping, and continuous weekday progression
        \\/# across every single calendar day in `-9999-01-01..=9999-12-31`.
        \\
        \\use cx/time.{CivilDate, days_in_month};
        \\
        \\// ---------------------------------------- MAIN -----------------------------------------
        \\pub fn main(): i32 {
        \\    let start_date = CivilDate.new(-9_999_i32, 1_u8, 1_u8) catch return 1;
        \\    let end_date = CivilDate.new(9_999_i32, 12_u8, 31_u8) catch return 2;
        \\    let start_day: i32 = start_date.to_epoch_days();
        \\    let end_day: i32 = end_date.to_epoch_days();
        \\    if (end_day - start_day + 1_i32) != 7_304_484_i32 { return 3; }
        \\
        \\    var cur_day: i32 = start_day;
        \\    var exp_year = -9_999_i32;
        \\    var exp_month = 1_u8;
        \\    var exp_dom = 1_u8;
        \\    var exp_wday: u8 = start_date.weekday().days_from_monday();
        \\
        \\    while cur_day <= end_day {
        \\        let dt = CivilDate.from_epoch_days(cur_day) catch return 4;
        \\        if (dt.year as i32) != exp_year or dt.month != exp_month or dt.day != exp_dom {
        \\            return 5;
        \\        }
        \\        if dt.to_epoch_days() != cur_day { return 6; }
        \\        if dt.weekday().days_from_monday() != exp_wday { return 7; }
        \\
        \\        let dim: u8 = days_in_month(exp_year, exp_month);
        \\        if exp_dom < dim {
        \\            exp_dom += 1_u8;
        \\        } else {
        \\            exp_dom = 1_u8;
        \\            if exp_month < 12_u8 {
        \\                exp_month += 1_u8;
        \\            } else {
        \\                exp_month = 1_u8;
        \\                exp_year += 1_i32;
        \\            }
        \\        }
        \\        exp_wday = if exp_wday == 6_u8 => 0_u8 else exp_wday + 1_u8;
        \\        cur_day += 1_i32;
        \\    }
        \\    return 0;
        \\}
        ++ "\n",
    });

    var env_map = try initIsolatedEnvMap(allocator, io, tmp_dir);
    defer env_map.deinit();
    var out_buf: [16 * 1024]u8 = undefined;
    var err_buf: [16 * 1024]u8 = undefined;
    var out_w = std.Io.Writer.fixed(&out_buf);
    var err_w = std.Io.Writer.fixed(&err_buf);
    const build_rc = try router.runCli(
        allocator,
        io,
        &env_map,
        &.{ "--color=never", "build", "--release", "-o", exe_path, src_path },
        &out_w,
        &err_w,
    );
    if (build_rc != 0) std.debug.print("eaf_sweep build stderr:\n{s}\n", .{err_w.buffered()});
    try std.testing.expectEqual(@as(u8, 0), build_rc);

    const run_res = try std.process.run(allocator, io, .{
        .argv = &.{exe_path},
        .environ_map = &env_map,
    });
    defer allocator.free(run_res.stdout);
    defer allocator.free(run_res.stderr);
    try std.testing.expect(run_res.term == .exited);
    try std.testing.expectEqual(@as(u8, 0), run_res.term.exited);
}

test "test_phase114e_sim_determinism_live_progress_partial_print_prompts_and_utc_time" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const sim_src =
        \\/# `--sim` Determinism Suite for `cx/time`, `ProgressBarGuard`, `LiveIndicatorSlot`, and Prompts
        \\/#
        \\/# Verifies deterministic `UtcOffset.UTC` under `SimReactor`, virtual-clock `40 Hz` live progress
        \\/# `DECSET 2026` frames with `mid_line` partial-`print` preservation, and simulated prompt input.
        \\
        \\use cx/ansi.TermCaps;
        \\use cx/async.{
        \\    IoSubmission,
        \\    ReactorVTable,
        \\    SIM_OP_STDIO_RW,
        \\    SIM_UNHANDLED_SENTINEL,
        \\};
        \\use cx/cli.{KeyCode, ProgressBarGuard, confirm, prompt_input, prompt_parsed, read_key};
        \\use cx/io.{
        \\    StdoutLock,
        \\    eprintln,
        \\    print,
        \\    println,
        \\    stdout_locked,
        \\};
        \\use cx/str;
        \\use cx/test/sim;
        \\use cx/time.{DateTime, Duration, UtcOffset, sleep};
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Mock `ReactorVTable` stdio state capturing `stdout`/`stderr` bytes and feeding scripted `stdin`.
        \\struct SimTtyHarness {
        \\    /| Scripted `stdin` bytes.
        \\    in_buf: [u8; 64],
        \\    /| Valid byte length of `in_buf`.
        \\    in_len: usize,
        \\    /| Current read cursor in `in_buf`.
        \\    in_pos: usize,
        \\    /| Captured `stdout` bytes.
        \\    out_buf: [u8; 1_024],
        \\    /| Captured `stdout` byte count.
        \\    out_len: usize,
        \\    /| Captured `stderr` bytes.
        \\    err_buf: [u8; 2_048],
        \\    /| Captured `stderr` byte count.
        \\    err_len: usize,
        \\}
        \\
        \\// -------------------------------------- INTERNALS --------------------------------------
        \\/| Simulated `submit_io` callback routing `fd 0` reads and `fd 1`/`2` writes into `SimTtyHarness`.
        \\extern "C" fn sim_tty_submit_io(ctx_ptr: *mut opaque, sub_ptr: *IoSubmission): i64 {
        \\    if ctx_ptr.is_null() {
        \\        return SIM_UNHANDLED_SENTINEL;
        \\    }
        \\    if sub_ptr.is_null() {
        \\        return SIM_UNHANDLED_SENTINEL;
        \\    }
        \\    let sub: IoSubmission = unsafe { sub_ptr.* };
        \\    if sub.kind != SIM_OP_STDIO_RW {
        \\        return SIM_UNHANDLED_SENTINEL;
        \\    }
        \\    let state_ptr = ctx_ptr.cast[SimTtyHarness]();
        \\    if state_ptr.is_null() {
        \\        return SIM_UNHANDLED_SENTINEL;
        \\    }
        \\    let state: &mut SimTtyHarness = unsafe { &mut state_ptr.* };
        \\    let buf_ptr: *mut u8 = sub.buf_ptr;
        \\    let req_len = sub.buf_len as usize;
        \\    if sub.flags == 0_u8 and sub.fd_or_handle == 0_i32 {
        \\        let avail: usize = state.in_len -| state.in_pos;
        \\        let copy_n: usize = if req_len < avail => req_len else avail;
        \\        if copy_n > 0_usize and not buf_ptr.is_null() {
        \\            unsafe {
        \\                @memcpy(
        \\                    buf_ptr.cast[opaque](),
        \\                    (&raw state.in_buf[0_usize]).add(state.in_pos).cast[opaque](),
        \\                    copy_n,
        \\                );
        \\            }
        \\            state.in_pos +%= copy_n;
        \\        }
        \\        return copy_n as% i64;
        \\    }
        \\    if sub.flags == 1_u8 and (sub.fd_or_handle == 1_i32 or sub.fd_or_handle == 2_i32) {
        \\        if sub.fd_or_handle == 1_i32 {
        \\            let avail_out: usize = 1_024_usize -| state.out_len;
        \\            let copy_out: usize = if req_len < avail_out => req_len else avail_out;
        \\            if copy_out > 0_usize and not buf_ptr.is_null() {
        \\                unsafe {
        \\                    @memcpy(
        \\                        (&raw mut state.out_buf[0_usize]).add(state.out_len).cast[opaque](),
        \\                        buf_ptr.cast_const().cast[opaque](),
        \\                        copy_out,
        \\                    );
        \\                }
        \\                state.out_len +%= copy_out;
        \\            }
        \\        } else {
        \\            let avail_err: usize = 2_048_usize -| state.err_len;
        \\            let copy_err: usize = if req_len < avail_err => req_len else avail_err;
        \\            if copy_err > 0_usize and not buf_ptr.is_null() {
        \\                unsafe {
        \\                    @memcpy(
        \\                        (&raw mut state.err_buf[0_usize]).add(state.err_len).cast[opaque](),
        \\                        buf_ptr.cast_const().cast[opaque](),
        \\                        copy_err,
        \\                    );
        \\                }
        \\                state.err_len +%= copy_err;
        \\            }
        \\        }
        \\        return req_len as% i64;
        \\    }
        \\    return SIM_UNHANDLED_SENTINEL;
        \\}
        \\
        \\// ---------------------------------------- MAIN -----------------------------------------
        \\pub fn main(): i32 {
        \\    // [1] `sim.run` guarantees deterministic `UtcOffset.UTC` and replay-identical digests:
        \\    let cfg = sim.SimConfig {
        \\        seed: 0x114E_5108_u64,
        \\        schedule_mode: .Pct,
        \\        pct_depth: 1,
        \\        oom_mode: .Off,
        \\        max_steps: 5_000,
        \\        check_determinism: true,
        \\    };
        \\    let run_res = sim.run(
        \\        || {
        \\            sleep(Duration.from_millis(50));
        \\            assert(UtcOffset.local_at_unix_secs(1_775_000_000_i64) == UtcOffset.UTC);
        \\            assert(DateTime.now_local().offset == UtcOffset.UTC);
        \\        },
        \\        config: cfg,
        \\    );
        \\    if run_res is .Err(_) { return 1; }
        \\
        \\    // [2] Live `DECSET 2026` `ProgressBarGuard` + `print("half-"); print("line\n")` + scripted prompts:
        \\    var harness = SimTtyHarness {
        \\        in_buf: [0_u8; 64],
        \\        in_len: 0_usize,
        \\        in_pos: 0_usize,
        \\        out_buf: [0_u8; 1_024],
        \\        out_len: 0_usize,
        \\        err_buf: [0_u8; 2_048],
        \\        err_len: 0_usize,
        \\    };
        \\    let scripted = b"\x1B[Aycorex\x08X\n42\n";
        \\    var k = 0_usize;
        \\    while k < scripted.len() and k < 64_usize {
        \\        harness.in_buf[k] = scripted[k];
        \\        k += 1_usize;
        \\    }
        \\    harness.in_len = scripted.len();
        \\    let vtable = ReactorVTable { submit_io: .Some(sim_tty_submit_io), .. };
        \\    let live_caps = TermCaps {
        \\        color_depth: .TrueColor,
        \\        sync_output_2026: true,
        \\        is_tty: true,
        \\        width_cols: 72,
        \\        ..
        \\    };
        \\
        \\    with context.reactor = &raw vtable {
        \\        with context.reactor_ctx = (&raw mut harness).cast[opaque]() {
        \\            var pb = ProgressBarGuard.start(10_u64, message: "Build", caps: .Some(live_caps));
        \\            if pb.set_position(5_u64) is .Err(_) {
        \\                (own pb).discard_on_err();
        \\                return 2;
        \\            }
        \\            eprintln("diag-above");
        \\            print("half-");
        \\            {
        \\                let flush1: StdoutLock = stdout_locked();
        \\                if (own flush1).flush_and_release() is .Err(_) {
        \\                    (own pb).discard_on_err();
        \\                    return 17;
        \\                }
        \\            }
        \\            print("line\n");
        \\            println("full-line");
        \\            {
        \\                let flush2: StdoutLock = stdout_locked();
        \\                if (own flush2).flush_and_release() is .Err(_) {
        \\                    (own pb).discard_on_err();
        \\                    return 18;
        \\                }
        \\            }
        \\            if (own pb).finish(final_message: "Done") is .Err(_) { return 3; }
        \\
        \\            let key_opt = read_key(caps: .Some(live_caps)) catch return 4;
        \\            if (key_opt orelse return 5).code != KeyCode.Up { return 6; }
        \\            if not (confirm("Proceed?", caps: .Some(live_caps)) catch return 7) { return 8; }
        \\            let name_s = prompt_input("Name", caps: .Some(live_caps)) catch return 9;
        \\            if name_s.as_str() != "coreX" { return 10; }
        \\            let count_v: u32 = prompt_parsed[u32]("Count", caps: .Some(live_caps)) catch return 11;
        \\            if count_v != 42_u32 { return 12; }
        \\        }
        \\    }
        \\
        \\    let out_view: &[u8] = &harness.out_buf;
        \\    let out_s: str = str.from_utf8(out_view.get_range(0_usize, harness.out_len) orelse return 13)
        \\        catch return 13;
        \\    if out_s != "half-line\nfull-line\n" { return 14; }
        \\    let err_view: &[u8] = &harness.err_buf;
        \\    let err_s: str = str.from_utf8(err_view.get_range(0_usize, harness.err_len) orelse return 15)
        \\        catch return 15;
        \\    if not err_s.contains("\x1B[?2026h") or not err_s.contains("diag-above\n") or not err_s.contains("Done") {
        \\        return 16;
        \\    }
        \\    return 0;
        \\}
    ++ "\n";

    try assertFourTierDevAndReleasePass(allocator, io, "phase114e_sim_live_prompts", sim_src);
}

test "test_phase114e_wasm32_freestanding_cli_v2_under_10kb_zero_host_imports" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const tmp_dir = try createIsolatedTmpDir(allocator, io, "wasm32_v2");
    defer {
        std.Io.Dir.cwd().deleteTree(io, tmp_dir) catch {};
        allocator.free(tmp_dir);
    }

    const wasm_src_path = try std.fmt.allocPrint(allocator, "{s}/cli_v2_wasm.cx", .{tmp_dir});
    defer allocator.free(wasm_src_path);
    const wasm_out_path = try std.fmt.allocPrint(allocator, "{s}/cli_v2_wasm.wasm", .{tmp_dir});
    defer allocator.free(wasm_out_path);

    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = wasm_src_path,
        .data =
        \\/# Freestanding `wasm32` `@cli_command` v2 `< 10 KB` Tree-Shaking Gate
        \\/#
        \\/# Exercises `-nt` `short_alias`, `-vvv` counted `u8`, `--color` `default_missing`, and `choices`.
        \\
        \\use cx/ansi.ColorChoice;
        \\use cx/cli;
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Minimal freestanding `@cli_command` v2 schema.
        \\@derive(Copy, Equatable)
        \\@cli_command(name: "wasm-v2", version: "0.1.0", about: "Freestanding {cmd}")
        \\struct WasmV2Opts {
        \\    /| Optional-value color flag (`--color[=WHEN]`).
        \\    @arg(long: "color", value_name: "WHEN", help: "Color", default_missing: "always", choices: &[
        \\        "auto",
        \\        "always",
        \\        "never",
        \\    ],)
        \\    color: ColorChoice = .Auto,
        \\    /| Multi-char short alias (`-nt`, `--no-trace`).
        \\    @flag(short_alias: "nt", long: "no-trace", help: "Disable trace")
        \\    no_trace: bool = false,
        \\    /| Counted verbosity (`-v` / `-vvv`).
        \\    @flag(short: 'v', long: "verbose", help: "Verbosity")
        \\    verbose: u8 = 0,
        \\}
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\/| Exported freestanding Wasm entrypoint returning `0` iff v2 `argv` parsing matches.
        \\@export
        \\pub fn run_wasm_v2(): i32 {
        \\    let argv: [str; 4] = ["wasm-v2", "-nt", "-vvv", "--color"];
        \\    return match cli.parse_from_slice[WasmV2Opts](&argv) {
        \\        .Ok(opts) => if opts.no_trace and opts.verbose == 3_u8 and opts.color == .Always => 0 else 1,
        \\        .Err(_) => 2,
        \\    };
        \\}
        ++ "\n",
    });

    var env_map = try initIsolatedEnvMap(allocator, io, tmp_dir);
    defer env_map.deinit();
    var out_buf: [16 * 1024]u8 = undefined;
    var err_buf: [16 * 1024]u8 = undefined;
    var out_w = std.Io.Writer.fixed(&out_buf);
    var err_w = std.Io.Writer.fixed(&err_buf);
    const rc_wasm = try router.runCli(
        allocator,
        io,
        &env_map,
        &.{
            "--color=never",
            "build",
            "--release",
            "--target=wasm32-unknown-freestanding",
            "-o",
            wasm_out_path,
            wasm_src_path,
        },
        &out_w,
        &err_w,
    );
    if (rc_wasm != 0) std.debug.print("wasm_v2 build stderr:\n{s}\n", .{err_w.buffered()});
    try std.testing.expectEqual(@as(u8, 0), rc_wasm);

    const wasm_bytes = try std.Io.Dir.cwd().readFileAlloc(io, wasm_out_path, allocator, .limited(64 * 1024));
    defer allocator.free(wasm_bytes);
    try std.testing.expect(wasm_bytes.len >= 8);
    try std.testing.expectEqualSlices(u8, &.{ 0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00 }, wasm_bytes[0..8]);
    try std.testing.expect(wasm_bytes.len < 10 * 1024);
    try std.testing.expect(!wasmHasAnyHostImports(wasm_bytes));

    for ([_][]const u8{ "Oklab", "oklab(", "ProgressBarGuard", "ThrobberGuard", "read_key", "TZif" }) |dead_sym| {
        if (std.mem.indexOf(u8, wasm_bytes, dead_sym) != null) {
            std.debug.print("Unreferenced symbol '{s}' leaked into linked cli_v2_wasm.wasm\n", .{dead_sym});
        }
        try std.testing.expect(std.mem.indexOf(u8, wasm_bytes, dead_sym) == null);
    }
}
