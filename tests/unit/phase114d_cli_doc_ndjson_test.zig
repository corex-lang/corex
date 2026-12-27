//! Phase 11.4d Agent-Native NDJSON/SARIF, `--explain`, `.cxd`, `corex doc` & `corex init` Suite
//!
//! Exercises the end-to-end `router.runCli` integration and Stage-4 hardening invariants for
//! `DR-28` (`ADR-28A`–`ADR-28D`): `.cxd` + `PkgCache` LRU eviction/bounds/collision safety,
//! `corex doc` path-jail `E0021` + rich signatures + depth-2 `@from` inline `T!E` expansion +
//! `16 B`-stream `--llm-guide`, `corex init` validation, NDJSON/JSON/SARIF machine-format purity,
//! pre-fix `Span4` audit coordinates, `E0302` `wit` compactness, `cx.test` IPC/`AllocTelemetryTls`
//! replay balance, and 4-tier `--diff-backends` parity across `--dev` and `--release`.
//!
//! Uses isolated temporary directories under `build/tmp_phase114d_*` cleaned up deterministically.

const std = @import("std");
const corex = @import("corex");

const CxdBuilder = corex.CxdBuilder;
const CxdChildIndex = corex.CxdChildIndex;
const CxdDocEntry = corex.CxdDocEntry;
const CxdHeader = corex.CxdHeader;
const CxdSymbolMeta = corex.CxdSymbolMeta;
const CxdSymbolRecord = corex.CxdSymbolRecord;
const CxdView = corex.CxdView;
const DiagnosticCode = corex.DiagnosticCode;
const JsonDiagRenderer = corex.JsonDiagRenderer;
const PkgCache = corex.PkgCache;
const Span = corex.Span;
const StringInterner = corex.StringInterner;
const VfsSourceMap = corex.VfsSourceMap;
const doc_engine = corex.doc_engine;
const json_renderer = corex.json_renderer;
const pkg_cxd_seam = corex.pkg_cxd_seam;
const router = corex.router;

// ---------------------------------------- TYPES ----------------------------------------

/// Captured exit status, `stdout` bytes, and `stderr` bytes from an in-process `router.runCli` call.
const CliCapture = struct {
    /// Process exit code returned by `router.runCli` (`0` = ok, `1` = diagnostic error).
    exit_code: u8,
    /// Owned `stdout` buffer allocated from `std.testing.allocator`.
    stdout: []u8,
    /// Owned `stderr` buffer allocated from `std.testing.allocator`.
    stderr: []u8,

    /// Releases captured `stdout` and `stderr` buffers back to `allocator`.
    fn deinit(self: *CliCapture, allocator: std.mem.Allocator) void {
        allocator.free(self.stdout);
        allocator.free(self.stderr);
        self.* = undefined;
    }
};

/// Streaming `std.Io.Writer` sink backed by a fixed 16-byte buffer to test multi-drain DEFLATE inflation.
const Tiny16BWriter = struct {
    /// Backing allocator owning `sink_bytes`.
    allocator: std.mem.Allocator,
    /// Accumulated output bytes drained across `16 B` chunks.
    sink_bytes: std.ArrayListUnmanaged(u8) = .empty,
    /// Fixed 16-byte writer staging buffer.
    staging_buf: [16]u8 = undefined,
    /// Embedded `std.Io.Writer` interface bound to `staging_buf`.
    writer: std.Io.Writer = undefined,

    /// Initializes `self.writer` in place over `self.staging_buf`.
    fn initInPlace(self: *Tiny16BWriter, allocator: std.mem.Allocator) void {
        self.* = .{ .allocator = allocator };
        self.writer = .{
            .vtable = &.{ .drain = drain },
            .buffer = &self.staging_buf,
            .end = 0,
        };
    }

    /// Releases accumulated `sink_bytes`.
    fn deinit(self: *Tiny16BWriter) void {
        self.sink_bytes.deinit(self.allocator);
        self.* = undefined;
    }

    /// Drains `writer_ptr.buffer[0..end]` and `data` (repeating the final slice `splat` times).
    fn drain(writer_ptr: *std.Io.Writer, data: []const []const u8, splat: usize) std.Io.Writer.Error!usize {
        const self: *Tiny16BWriter = @fieldParentPtr("writer", writer_ptr);
        if (writer_ptr.end > 0) {
            self.sink_bytes.appendSlice(self.allocator, writer_ptr.buffer[0..writer_ptr.end]) catch
                return error.WriteFailed;
            writer_ptr.end = 0;
        }
        var consumed: usize = 0;
        if (data.len > 0) {
            for (data[0 .. data.len - 1]) |chunk| {
                self.sink_bytes.appendSlice(self.allocator, chunk) catch return error.WriteFailed;
                consumed += chunk.len;
            }
            const tail = data[data.len - 1];
            var rep: usize = 0;
            while (rep < splat) : (rep += 1) {
                self.sink_bytes.appendSlice(self.allocator, tail) catch return error.WriteFailed;
                consumed += tail.len;
            }
        }
        return consumed;
    }
};

// --------------------------------------- CONSTS ----------------------------------------

/// Shared suite-hermetic `COREX_HOME` directory under gitignored `build/` keeping `.cxd` warm across calls.
const SHARED_HERMETIC_COREX_HOME = "build/tmp_phase114d_shared_corex_home";

// -------------------------------------- INTERNALS --------------------------------------

/// Cached absolute repository-root path captured before any temporary `setCurrentPath` calls.
var cached_repo_root_buf: [1024]u8 = undefined;

/// Byte length of `cached_repo_root_buf` (`0` until lazily initialized on first `runCliCapturedWithEnv` call).
var cached_repo_root_len: usize = 0;

/// Resolves the shared suite-hermetic `COREX_HOME` directory as an absolute path anchored to the repository root.
fn resolveSharedHermeticCorexHomeAlloc(allocator: std.mem.Allocator, io: std.Io) ![]u8 {
    if (cached_repo_root_len == 0) {
        const real_root = try std.Io.Dir.cwd().realPathFileAlloc(io, ".", allocator);
        defer allocator.free(real_root);
        if (real_root.len > cached_repo_root_buf.len) return error.NameTooLong;
        @memcpy(cached_repo_root_buf[0..real_root.len], real_root);
        cached_repo_root_len = real_root.len;
    }
    return std.fs.path.join(
        allocator,
        &.{ cached_repo_root_buf[0..cached_repo_root_len], SHARED_HERMETIC_COREX_HOME },
    );
}

/// Executes `router.runCli` with monochrome non-TTY output and a hermetic `COREX_HOME` under `build/`.
fn runCliCapturedWithEnv(
    allocator: std.mem.Allocator,
    io: std.Io,
    extra_env: []const [2][]const u8,
    args: []const []const u8,
) !CliCapture {
    var out_alloc = std.Io.Writer.Allocating.init(allocator);
    defer out_alloc.deinit();
    var err_alloc = std.Io.Writer.Allocating.init(allocator);
    defer err_alloc.deinit();

    var has_custom_corex_home = false;
    for (extra_env) |pair| {
        if (std.mem.eql(u8, pair[0], "COREX_HOME")) {
            has_custom_corex_home = true;
            break;
        }
    }

    const abs_home = try resolveSharedHermeticCorexHomeAlloc(allocator, io);
    defer allocator.free(abs_home);
    try std.Io.Dir.cwd().createDirPath(io, abs_home);

    var env_map = std.process.Environ.Map.init(allocator);
    defer env_map.deinit();

    if (!has_custom_corex_home) {
        try env_map.put("COREX_HOME", abs_home);
    }
    try env_map.put("HOME", abs_home);
    try env_map.put("USERPROFILE", abs_home);
    try env_map.put("LOCALAPPDATA", abs_home);
    try env_map.put("APPDATA", abs_home);
    try env_map.put("TMPDIR", abs_home);
    try env_map.put("TEMP", abs_home);
    try env_map.put("TMP", abs_home);
    if (@import("builtin").os.tag == .windows) {
        try env_map.put("SystemRoot", "C:\\Windows");
    }
    for (extra_env) |pair| {
        try env_map.put(pair[0], pair[1]);
    }

    var argv_with_no_color = try allocator.alloc([]const u8, args.len + 1);
    defer allocator.free(argv_with_no_color);
    argv_with_no_color[0] = "--color=never";
    @memcpy(argv_with_no_color[1..], args);

    const exit_code = try router.runCli(
        allocator,
        io,
        &env_map,
        argv_with_no_color,
        &out_alloc.writer,
        &err_alloc.writer,
    );
    return .{
        .exit_code = exit_code,
        .stdout = try allocator.dupe(u8, out_alloc.written()),
        .stderr = try allocator.dupe(u8, err_alloc.written()),
    };
}

/// Executes `router.runCli` with monochrome non-TTY output and a per-call hermetic `COREX_HOME`.
fn runCliCaptured(
    allocator: std.mem.Allocator,
    io: std.Io,
    args: []const []const u8,
) !CliCapture {
    return runCliCapturedWithEnv(allocator, io, &.{}, args);
}

/// Validates that every non-empty line in `ndjson_bytes` parses as a valid JSON object.
fn expectValidNdjsonLines(allocator: std.mem.Allocator, ndjson_bytes: []const u8) !usize {
    var count: usize = 0;
    var lines = std.mem.splitScalar(u8, ndjson_bytes, '\n');
    while (lines.next()) |line_slice| {
        if (line_slice.len == 0) continue;
        var parsed = try std.json.parseFromSlice(std.json.Value, allocator, line_slice, .{});
        defer parsed.deinit();
        try std.testing.expect(parsed.value == .object);
        count += 1;
    }
    return count;
}

/// Builds a compact two-symbol `.cxd` buffer for `mod_fqn` and `<mod_fqn>.<fn_name>`.
fn buildSampleCxdAlloc(
    allocator: std.mem.Allocator,
    mod_fqn: []const u8,
    fn_name: []const u8,
    cxi_tag: u8,
) ![]align(8) u8 {
    var builder = CxdBuilder.init(allocator);
    defer builder.deinit();

    const fn_fqn = try std.fmt.allocPrint(allocator, "{s}.{s}", .{ mod_fqn, fn_name });
    defer allocator.free(fn_fqn);
    const sig_text = try std.fmt.allocPrint(allocator, "pub fn {s}(): u32", .{fn_name});
    defer allocator.free(sig_text);

    try builder.addSymbol(.{
        .fqn = mod_fqn,
        .parent_fqn = "",
        .decl_ordinal = 0,
        .signature = mod_fqn,
        .summary = "Cached test module.",
        .file_path = "src/lib.cx",
        .decl_line_1b = 1,
        .kind = .module,
    });
    try builder.addSymbol(.{
        .fqn = fn_fqn,
        .parent_fqn = mod_fqn,
        .decl_ordinal = 0,
        .signature = sig_text,
        .summary = "Cached test function.",
        .file_path = "src/lib.cx",
        .decl_line_1b = 5,
        .kind = .function,
        .entries = &.{
            .{ .kind = .returns, .name = "u32", .doc_str = "Computed value." },
        },
    });
    return builder.finishAlloc(allocator, @splat(cxi_tag));
}

// ------------------------------------- PUBLIC API --------------------------------------

// ------------- .cxd Sidecar & PkgCache Hardening --------------

test "test_phase114d_cxd_pkg_cache_eviction_bounds_and_collision_safety" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const tmp_cache_root = "build/tmp_phase114d_cxd_lru";
    std.Io.Dir.cwd().deleteTree(io, tmp_cache_root) catch {};
    try std.Io.Dir.cwd().createDirPath(io, tmp_cache_root);
    defer std.Io.Dir.cwd().deleteTree(io, tmp_cache_root) catch {};

    // [1] `PkgCache` with `max_lru_entries = 1`: LRU eviction of #1 must not UAF or invalidate `loaded_1.view`:
    {
        var cache = try PkgCache.init(allocator, tmp_cache_root, 1, 64 * 1024);
        defer cache.deinit();

        const cxd_1 = try buildSampleCxdAlloc(allocator, "pkg_one/alpha", "first_fn", 0x11);
        defer allocator.free(cxd_1);
        const cxd_2 = try buildSampleCxdAlloc(allocator, "pkg_two/beta", "second_fn", 0x22);
        defer allocator.free(cxd_2);

        const key_1: [32]u8 = @splat(0xA1);
        const key_2: [32]u8 = @splat(0xB2);

        try cache.publishCxdSidecar(io, cxd_1, key_1, null, Span.ZERO);
        const loaded_1 = (try cache.loadOptionalVerifiedCxdSidecar(io, key_1, null, Span.ZERO)) orelse
            return error.TestUnexpectedResult;
        defer allocator.free(loaded_1.owned_bytes);

        // Publish and load `.cxd` #2, forcing `BoundedMetadataLru` to evict `.cxd` #1:
        try cache.publishCxdSidecar(io, cxd_2, key_2, null, Span.ZERO);
        const loaded_2 = (try cache.loadOptionalVerifiedCxdSidecar(io, key_2, null, Span.ZERO)) orelse
            return error.TestUnexpectedResult;
        defer allocator.free(loaded_2.owned_bytes);

        try std.testing.expectEqual(@as(u32, 1), cache.metadata_lru.live_entries);
        try std.testing.expect(cache.metadata_lru.eviction_count >= 1);

        // Verify `loaded_1.view` remains 100% live and readable after eviction of #1:
        const view_1 = loaded_1.view;
        try std.testing.expect(view_1.symbolFqn(0).len > 0);
        const fn1_idx = view_1.findSymbolIndex("pkg_one/alpha.first_fn") orelse
            return error.TestUnexpectedResult;
        try std.testing.expectEqualStrings("pkg_one/alpha.first_fn", view_1.symbolFqn(fn1_idx));
        const alpha_children = view_1.childrenForParentHash(
            pkg_cxd_seam.computeSymbolPathHash("pkg_one/alpha"),
        );
        try std.testing.expectEqual(@as(usize, 1), alpha_children.len);
        try std.testing.expectEqual(fn1_idx, alpha_children[0].symbol_index);
    }

    // [2] Direct `CxdView.parseAndValidate` negative bounds, alignment, duplicate child, and hash-collision checks:
    {
        const sample_cxd = try buildSampleCxdAlloc(allocator, "cx/demo", "compute", 0x33);
        defer allocator.free(sample_cxd);

        // Unaligned `bytes[1..]`:
        try std.testing.expectError(error.UnalignedBuffer, CxdView.parseAndValidate(sample_cxd[1..]));

        // 32-bit `0xFFFF_FFF0` `meta_str_off` overflow:
        const mut_buf = try allocator.alignedAlloc(u8, .@"8", sample_cxd.len);
        defer allocator.free(mut_buf);
        @memcpy(mut_buf, sample_cxd);
        const hdr_ptr = std.mem.bytesAsValue(CxdHeader, mut_buf[0..64]);
        const sym_n: usize = hdr_ptr.symbol_count;
        const entry_off = @sizeOf(CxdHeader) +
            sym_n * (@sizeOf(CxdSymbolRecord) + @sizeOf(CxdSymbolMeta) + @sizeOf(CxdChildIndex));
        const entries_mut = std.mem.bytesAsSlice(
            CxdDocEntry,
            mut_buf[entry_off .. entry_off + @sizeOf(CxdDocEntry)],
        );
        entries_mut[0].meta_str_off = 0xFFFF_FFF0;
        entries_mut[0].name_byte_len = 32;
        hdr_ptr.body_blake3_lo64 = pkg_cxd_seam.computeBodyBlake3Lo64(mut_buf[64..]);
        try std.testing.expectError(error.StringSpanOutOfBounds, CxdView.parseAndValidate(mut_buf));

        // Duplicate `CxdChildIndex` row:
        @memcpy(mut_buf, sample_cxd);
        const child_off = @sizeOf(CxdHeader) +
            sym_n * (@sizeOf(CxdSymbolRecord) + @sizeOf(CxdSymbolMeta));
        const children_mut = std.mem.bytesAsSlice(
            CxdChildIndex,
            mut_buf[child_off .. child_off + sym_n * @sizeOf(CxdChildIndex)],
        );
        children_mut[1] = children_mut[0];
        hdr_ptr.body_blake3_lo64 = pkg_cxd_seam.computeBodyBlake3Lo64(mut_buf[64..]);
        try std.testing.expectError(error.UnsortedChildIndex, CxdView.parseAndValidate(mut_buf));

        // 64-bit `Wyhash` collision disambiguation on `parent_path_hash` (`isDirectChildOfParentFqn`):
        const parent_a_hash = pkg_cxd_seam.computeSymbolPathHash("cx/a");
        const colliding_sym_hash: u64 = 0x7777_8888_9999_AAAA;
        const slab =
            "cx/a" ++
            "cx/a.RealChild" ++
            "cx/a.Sub.Grand" ++
            "cx/other.Alien" ++
            "sig" ++
            "src/a.cx";
        const records = [4]CxdSymbolRecord{
            .{
                .symbol_path_hash = 0x1000,
                .parent_path_hash = 0,
                .fqn_str_off = 0,
                .fqn_byte_len = 4,
                .sig_str_off = 46,
                .sig_byte_len = 3,
                .kind = .module,
            },
            .{
                .symbol_path_hash = colliding_sym_hash,
                .parent_path_hash = parent_a_hash,
                .fqn_str_off = 4,
                .fqn_byte_len = 14,
                .sig_str_off = 46,
                .sig_byte_len = 3,
                .kind = .function,
            },
            .{
                .symbol_path_hash = colliding_sym_hash,
                .parent_path_hash = parent_a_hash,
                .fqn_str_off = 18,
                .fqn_byte_len = 14,
                .sig_str_off = 46,
                .sig_byte_len = 3,
                .kind = .method,
            },
            .{
                .symbol_path_hash = 0x9000_0000_0000_0000,
                .parent_path_hash = parent_a_hash,
                .fqn_str_off = 32,
                .fqn_byte_len = 14,
                .sig_str_off = 46,
                .sig_byte_len = 3,
                .kind = .function,
            },
        };
        const metas = [4]CxdSymbolMeta{
            .{ .file_str_off = 49, .file_byte_len = 8, .decl_line_1b = 1 },
            .{ .file_str_off = 49, .file_byte_len = 8, .decl_line_1b = 10 },
            .{ .file_str_off = 49, .file_byte_len = 8, .decl_line_1b = 20 },
            .{ .file_str_off = 49, .file_byte_len = 8, .decl_line_1b = 30 },
        };
        const children = [4]CxdChildIndex{
            .{ .parent_path_hash = 0, .decl_ordinal = 0, .symbol_index = 0 },
            .{ .parent_path_hash = parent_a_hash, .decl_ordinal = 0, .symbol_index = 1 },
            .{ .parent_path_hash = parent_a_hash, .decl_ordinal = 1, .symbol_index = 2 },
            .{ .parent_path_hash = parent_a_hash, .decl_ordinal = 2, .symbol_index = 3 },
        };
        const col_bytes = try pkg_cxd_seam.serializeCxdSidecar(allocator, .{
            .symbols = &records,
            .metas = &metas,
            .children = &children,
            .entries = &.{},
            .error_variants = &.{},
            .string_slab = slab,
        });
        defer allocator.free(col_bytes);

        const col_view = try CxdView.parseAndValidate(col_bytes);
        const parent_edges = col_view.childrenForParentHash(parent_a_hash);
        try std.testing.expectEqual(@as(usize, 3), parent_edges.len);
        try std.testing.expect(col_view.isDirectChildOfParentFqn(1, "cx/a"));
        try std.testing.expect(!col_view.isDirectChildOfParentFqn(2, "cx/a"));
        try std.testing.expect(!col_view.isDirectChildOfParentFqn(3, "cx/a"));
    }
}

// ---------------- NDJSON & SARIF Wire Protocol ----------------

test "test_phase114d_e0022_invalid_format_and_pure_stdout_invalid_cli_wire_formats" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] `E0022` (`e0022_invalid_cli_output_format`) across `check`, `build`, `test`, `upgrade`, `doc`, and `bench`:
    try std.testing.expectEqualStrings(
        "E0022",
        DiagnosticCode.e0022_invalid_cli_output_format.asCodeStr(),
    );
    for ([_][]const []const u8{
        &.{ "check", "--format=xml" },
        &.{ "build", "--format", "yaml" },
        &.{ "test", "--format=html" },
        &.{ "upgrade", "--format=toml" },
        &.{ "doc", "--format=csv" },
        &.{ "bench", "--format=yaml" },
    }) |bad_args| {
        var cap = try runCliCaptured(allocator, io, bad_args);
        defer cap.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 1), cap.exit_code);
        try std.testing.expect(std.mem.indexOf(u8, cap.stderr, "E0022") != null);
    }

    // [2] `CommandAction.invalid` with `--format=ndjson` (including trailing `--format=ndjson` flag order):
    for ([_][]const []const u8{
        &.{ "check", "--format=ndjson", "--unknown-bogus-flag" },
        &.{ "check", "--max-errors", "--format=ndjson" },
        &.{ "--unknown-global", "--format=ndjson" },
    }) |ndjson_err_args| {
        var cap = try runCliCaptured(allocator, io, ndjson_err_args);
        defer cap.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 1), cap.exit_code);
        try std.testing.expectEqual(@as(usize, 0), cap.stderr.len);
        const line_count = try expectValidNdjsonLines(allocator, cap.stdout);
        try std.testing.expectEqual(@as(usize, 3), line_count);
        try std.testing.expect(std.mem.indexOf(u8, cap.stdout, "\"k\":\"hdr\"") != null);
        try std.testing.expect(std.mem.indexOf(u8, cap.stdout, "\"cmd\":\"check\"") != null);
        try std.testing.expect(std.mem.indexOf(u8, cap.stdout, "\"ok\":false") != null);
    }

    // [3] `CommandAction.invalid` with `--format=json` and `--format=sarif` emit single valid JSON documents on `stdout`:
    {
        var json_cap = try runCliCaptured(
            allocator,
            io,
            &.{ "build", "--format", "json", "--unknown-build-flag" },
        );
        defer json_cap.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 1), json_cap.exit_code);
        try std.testing.expectEqual(@as(usize, 0), json_cap.stderr.len);
        var parsed_batch = try std.json.parseFromSlice(std.json.Value, allocator, json_cap.stdout, .{});
        defer parsed_batch.deinit();
        try std.testing.expectEqualStrings("build", parsed_batch.value.object.get("cmd").?.string);
        try std.testing.expectEqual(@as(usize, 1), parsed_batch.value.object.get("events").?.array.items.len);

        var sarif_cap = try runCliCaptured(
            allocator,
            io,
            &.{ "check", "--format=sarif", "--unknown-check-flag" },
        );
        defer sarif_cap.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 1), sarif_cap.exit_code);
        try std.testing.expectEqual(@as(usize, 0), sarif_cap.stderr.len);
        var parsed_sarif = try std.json.parseFromSlice(std.json.Value, allocator, sarif_cap.stdout, .{});
        defer parsed_sarif.deinit();
        try std.testing.expectEqualStrings("2.1.0", parsed_sarif.value.object.get("version").?.string);
    }
}

// --------------- Explain, Max-Errors & Fix-Code ---------------

test "test_phase114d_explain_max_errors_fix_code_audit_build_and_upgrade_ndjson" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const tmp_root = "build/tmp_phase114d_cli_suite";
    const tmp_dir = tmp_root ++ "/core";
    std.Io.Dir.cwd().deleteTree(io, tmp_root) catch {};
    try std.Io.Dir.cwd().createDirPath(io, tmp_dir);
    defer std.Io.Dir.cwd().deleteTree(io, tmp_root) catch {};

    // [1] `--explain` & `upgrade --list` machine-format purity across `pretty`, `json`, `ndjson`, and `sarif`:
    {
        var pretty_exp = try runCliCaptured(allocator, io, &.{ "check", "--explain", "E0321" });
        defer pretty_exp.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), pretty_exp.exit_code);
        try std.testing.expect(std.mem.startsWith(u8, pretty_exp.stdout, "╭─ E0321"));

        var json_exp = try runCliCaptured(
            allocator,
            io,
            &.{ "test", "--format=json", "--explain=unused-mut-binding" },
        );
        defer json_exp.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), json_exp.exit_code);
        try std.testing.expectEqual(@as(usize, 0), json_exp.stderr.len);
        var parsed_exp = try std.json.parseFromSlice(std.json.Value, allocator, json_exp.stdout, .{});
        defer parsed_exp.deinit();
        try std.testing.expectEqualStrings(
            "W0405/unused-mut-binding",
            parsed_exp.value.object.get("code").?.string,
        );

        for ([_][]const []const u8{
            &.{ "upgrade", "--list", "--format=json" },
            &.{ "upgrade", "--list", "--format=sarif" },
            &.{ "check", "--explain=E0321", "--format=sarif" },
            &.{ "upgrade", "--explain", "UR-29-00", "--format=json" },
            &.{ "upgrade", "--explain=UR-29-00", "--format=sarif" },
            &.{ "upgrade", "--format=json", "--explain=E0321" },
        }) |pure_json_args| {
            var pure_cap = try runCliCaptured(allocator, io, pure_json_args);
            defer pure_cap.deinit(allocator);
            try std.testing.expectEqual(@as(u8, 0), pure_cap.exit_code);
            try std.testing.expectEqual(@as(usize, 0), pure_cap.stderr.len);
            var parsed_doc = try std.json.parseFromSlice(std.json.Value, allocator, pure_cap.stdout, .{});
            defer parsed_doc.deinit();
            try std.testing.expect(parsed_doc.value == .object);
        }

        var list_ndjson = try runCliCaptured(
            allocator,
            io,
            &.{ "upgrade", "--list", "--format=ndjson" },
        );
        defer list_ndjson.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), list_ndjson.exit_code);
        try std.testing.expectEqual(@as(usize, 0), list_ndjson.stderr.len);
        const list_lines = try expectValidNdjsonLines(allocator, list_ndjson.stdout);
        try std.testing.expect(list_lines >= corex.UPGRADE_RULE_COUNT);

        var bad_ur = try runCliCaptured(
            allocator,
            io,
            &.{ "upgrade", "--explain=UR-99-99", "--format=ndjson" },
        );
        defer bad_ur.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 1), bad_ur.exit_code);
        try std.testing.expectEqual(@as(usize, 0), bad_ur.stderr.len);
        try std.testing.expectEqual(@as(usize, 3), try expectValidNdjsonLines(allocator, bad_ur.stdout));
        try std.testing.expect(std.mem.indexOf(u8, bad_ur.stdout, "\"code\":\"E0001\"") != null);

        var bad_exp = try runCliCaptured(
            allocator,
            io,
            &.{ "check", "--format=ndjson", "--explain=E9999" },
        );
        defer bad_exp.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 1), bad_exp.exit_code);
        try std.testing.expectEqual(@as(usize, 0), bad_exp.stderr.len);
        try std.testing.expect(std.mem.indexOf(u8, bad_exp.stdout, "\"code\":\"E0019\"") != null);
    }

    // [2] `--max-errors=2` caps emitted diagnostics in both `ndjson` and `.pretty` truncation footer:
    const many_err_path = tmp_dir ++ "/many_errors.cx";
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = many_err_path,
        .data =
        \\/# Multi-Error Truncation Fixture
        \\/#
        \\/# Emits four unresolved symbol errors to verify `--max-errors=2`.
        \\
        \\/| Triggers four `E0403` errors.
        \\pub fn broken(): i32 {
        \\    let first_val = missing_one;
        \\    let second_val = missing_two;
        \\    let third_val = missing_three;
        \\    let fourth_val = missing_four;
        \\    return first_val + second_val + third_val + fourth_val;
        \\}
        ++ "\n",
    });
    {
        var max_cap = try runCliCaptured(
            allocator,
            io,
            &.{ "check", "--internal-core", "--format=ndjson", "--max-errors=2", many_err_path },
        );
        defer max_cap.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 1), max_cap.exit_code);
        try std.testing.expectEqual(@as(usize, 0), max_cap.stderr.len);
        const total_lines = try expectValidNdjsonLines(allocator, max_cap.stdout);
        try std.testing.expectEqual(@as(usize, 4), total_lines);
        try std.testing.expect(std.mem.indexOf(u8, max_cap.stdout, "\"errors\":2") != null);
        try std.testing.expect(std.mem.indexOf(u8, max_cap.stdout, "\"truncated\":2") != null);

        var pretty_max = try runCliCaptured(
            allocator,
            io,
            &.{ "check", "--internal-core", "--max-errors=2", many_err_path },
        );
        defer pretty_max.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 1), pretty_max.exit_code);
        try std.testing.expectEqual(@as(usize, 0), pretty_max.stdout.len);
        try std.testing.expect(
            std.mem.indexOf(
                u8,
                pretty_max.stderr,
                "2 additional error(s) suppressed; maximum error limit reached",
            ) != null,
        );
    }

    // [3] `--fix-code=unused-mut-binding` and multi-line `--fix` pre-fix `Span4` audit coordinate preservation:
    const fix_path = tmp_dir ++ "/selective_fix.cx";
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = fix_path,
        .data =
        \\/# Selective Fix-Code Fixture
        \\/#
        \\/# Contains an auto-fixable `W0405` `var` binding.
        \\
        \\/| Returns a constant sum.
        \\@must_use
        \\pub fn compute_total(base: i32, /): i32 {
        \\    var untouched = base + 10_i32;
        \\    return untouched;
        \\}
        ++ "\n",
    });
    {
        var bad_fc = try runCliCaptured(
            allocator,
            io,
            &.{ "check", "--internal-core", "--format=ndjson", "--fix-code=not-a-lint", fix_path },
        );
        defer bad_fc.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 1), bad_fc.exit_code);
        try std.testing.expectEqual(@as(usize, 0), bad_fc.stderr.len);
        try std.testing.expect(std.mem.indexOf(u8, bad_fc.stdout, "\"code\":\"E0019\"") != null);

        var ok_fc = try runCliCaptured(
            allocator,
            io,
            &.{ "check", "--internal-core", "--format=ndjson", "--fix-code=unused-mut-binding", fix_path },
        );
        defer ok_fc.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), ok_fc.exit_code);
        try std.testing.expectEqual(@as(usize, 0), ok_fc.stderr.len);
        _ = try expectValidNdjsonLines(allocator, ok_fc.stdout);
        try std.testing.expect(std.mem.indexOf(u8, ok_fc.stdout, "\"W0405/unused-mut-binding\"") != null);
        try std.testing.expect(std.mem.indexOf(u8, ok_fc.stdout, "\"fixed\":true") != null);
        try std.testing.expect(std.mem.indexOf(u8, ok_fc.stdout, "\"fixed\":1") != null);

        const patched_src = try std.Io.Dir.cwd().readFileAlloc(io, fix_path, allocator, .limited(64 * 1024));
        defer allocator.free(patched_src);
        try std.testing.expect(std.mem.indexOf(u8, patched_src, "let untouched =") != null);
    }

    // Multi-line `--fix`: `first_unit` deletes `    return;\n` (`W0209`) before `second_sum`'s `var untouched` (`W0405`):
    const multi_fix_path = tmp_dir ++ "/multiline_fix.cx";
    const multi_fix_orig =
        "/# Multi-Line Pre-Fix Span4 Fixture\n" ++
        "/#\n" ++
        "/# Verifies pre-fix `Span4` audit coordinates when an earlier edit removes lines.\n" ++
        "\n" ++
        "/| Unit helper with redundant trailing return.\n" ++
        "pub fn first_unit() {\n" ++
        "    return;\n" ++
        "}\n" ++
        "\n" ++
        "/| Pure helper with unused `var` binding on pre-fix line 13.\n" ++
        "@must_use\n" ++
        "pub fn second_sum(base: i32, /): i32 {\n" ++
        "    var untouched = base + 1_i32;\n" ++
        "    return untouched;\n" ++
        "}\n";
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = multi_fix_path, .data = multi_fix_orig });
    {
        const orig_ident_off = std.mem.indexOf(u8, multi_fix_orig, "untouched") orelse
            return error.TestUnexpectedResult;
        var multi_cap = try runCliCaptured(
            allocator,
            io,
            &.{ "check", "--internal-core", "--fix", "--format=ndjson", multi_fix_path },
        );
        defer multi_cap.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), multi_cap.exit_code);
        try std.testing.expectEqual(@as(usize, 0), multi_cap.stderr.len);

        var saw_w0405_prefix_span = false;
        var nd_it = std.mem.splitScalar(u8, multi_cap.stdout, '\n');
        while (nd_it.next()) |nd_line| {
            if (nd_line.len == 0) continue;
            var parsed_ev = try std.json.parseFromSlice(std.json.Value, allocator, nd_line, .{});
            defer parsed_ev.deinit();
            const obj = parsed_ev.value.object;
            if (!std.mem.eql(u8, obj.get("k").?.string, "diag")) continue;
            if (!std.mem.eql(u8, obj.get("code").?.string, "W0405/unused-mut-binding")) continue;
            try std.testing.expect(obj.get("fixed").?.bool);
            const span_arr = obj.get("span").?.array.items;
            try std.testing.expectEqual(@as(i64, @intCast(orig_ident_off)), span_arr[0].integer);
            try std.testing.expectEqual(@as(i64, @intCast(orig_ident_off + "untouched".len)), span_arr[1].integer);
            try std.testing.expectEqual(@as(i64, 13), span_arr[2].integer);
            try std.testing.expectEqual(@as(i64, 9), span_arr[3].integer);
            saw_w0405_prefix_span = true;
        }
        try std.testing.expect(saw_w0405_prefix_span);
    }

    // [4] `corex build --format=ndjson --emit-c`, `corex upgrade --format=ndjson`, and `E0302` `wit` compactness:
    const build_src_path = tmp_dir ++ "/emit_demo.cx";
    const build_out_path = tmp_dir ++ "/emit_demo.c";
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = build_src_path,
        .data =
        \\/# Minimal Build Artifact Fixture
        \\/#
        \\/# Compiles cleanly under `--internal-core --emit-c`.
        \\
        \\/| Entrypoint returning zero.
        \\pub fn main(): i32 => 0_i32;
        ++ "\n",
    });
    {
        var build_cap = try runCliCaptured(
            allocator,
            io,
            &.{ "build", "--internal-core", "--format=ndjson", "--emit-c", "-o", build_out_path, build_src_path },
        );
        defer build_cap.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), build_cap.exit_code);
        try std.testing.expectEqual(@as(usize, 0), build_cap.stderr.len);
        _ = try expectValidNdjsonLines(allocator, build_cap.stdout);
        try std.testing.expect(std.mem.indexOf(u8, build_cap.stdout, "\"k\":\"artifact\"") != null);
        try std.testing.expect(std.mem.indexOf(u8, build_cap.stdout, "emit_demo.c") != null);

        // Outer-sink non-duplication on missing build target (`"errors": 1`, `3` lines, `0` `stderr` bytes):
        var miss_build = try runCliCaptured(
            allocator,
            io,
            &.{ "build", "--format=ndjson", tmp_dir ++ "/does_not_exist.cx" },
        );
        defer miss_build.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 1), miss_build.exit_code);
        try std.testing.expectEqual(@as(usize, 0), miss_build.stderr.len);
        try std.testing.expectEqual(@as(usize, 3), try expectValidNdjsonLines(allocator, miss_build.stdout));
        try std.testing.expect(std.mem.indexOf(u8, miss_build.stdout, "\"errors\":1") != null);
    }

    const upg_path = tmp_dir ++ "/legacy_arrow.cx";
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = upg_path,
        .data =
        \\/# Upgrade NDJSON Fixture
        \\/#
        \\/# Exercises `UR-29-00` `->` return type migration.
        \\
        \\/| Adds two integers.
        \\pub fn add_pair(lhs: i32, rhs: i32) -> i32 {
        \\    return lhs + rhs;
        \\}
        ++ "\n",
    });
    {
        var upg_cap = try runCliCaptured(
            allocator,
            io,
            &.{ "upgrade", "--internal-core", "--format=ndjson", upg_path },
        );
        defer upg_cap.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), upg_cap.exit_code);
        try std.testing.expectEqual(@as(usize, 0), upg_cap.stderr.len);
        _ = try expectValidNdjsonLines(allocator, upg_cap.stdout);
        try std.testing.expect(std.mem.indexOf(u8, upg_cap.stdout, "\"k\":\"upgraded\"") != null);
        try std.testing.expect(std.mem.indexOf(u8, upg_cap.stdout, "\"UR-29-00\"") != null);
    }

    // Ownership move (`E0302`) and `@no_panic` (`E0321` `DR-17` `"wit"`) emit compact (`<= 450 B`) NDJSON lines:
    const move_err_path = tmp_dir ++ "/move_witness.cx";
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = move_err_path,
        .data =
        \\/# Ownership Move & `DR-17` Contract Witness Fixture
        \\/#
        \\/# Triggers `E0302` (`@linear` move reuse) and `E0321` (`@no_panic` `"wit"` witness tuple).
        \\
        \\/| Linear packet handle requiring single consumption.
        \\@linear
        \\pub struct Packet {
        \\    /| Sequence identifier.
        \\    pub seq: u32,
        \\}
        \\
        \\/| Consumes `pkt` by destructuring.
        \\pub fn consume(pkt: own Packet, /): u32 {
        \\    let Packet { seq } = pkt;
        \\    return seq;
        \\}
        \\
        \\/| Reuses `pkt` after ownership transfer (`E0302`).
        \\pub fn bad_reuse(pkt: own Packet, /): u32 {
        \\    let first = consume(own pkt);
        \\    return first +% pkt.seq;
        \\}
        \\
        \\/| Unproven slice indexing inside `@no_panic` (`E0321` with `"wit"` chain).
        \\@no_panic
        \\pub fn bad_no_panic(items: &[u32], idx: usize, /): u32 => items[idx];
        ++ "\n",
    });
    {
        var wit_cap = try runCliCaptured(
            allocator,
            io,
            &.{ "check", "--internal-core", "--format=ndjson", move_err_path },
        );
        defer wit_cap.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 1), wit_cap.exit_code);
        try std.testing.expectEqual(@as(usize, 0), wit_cap.stderr.len);

        var saw_e0302 = false;
        var saw_e0321_wit = false;
        var wit_lines = std.mem.splitScalar(u8, wit_cap.stdout, '\n');
        while (wit_lines.next()) |line_s| {
            if (line_s.len == 0) continue;
            var parsed_line = try std.json.parseFromSlice(std.json.Value, allocator, line_s, .{});
            defer parsed_line.deinit();
            const obj = parsed_line.value.object;
            if (!std.mem.eql(u8, obj.get("k").?.string, "diag")) continue;
            const code_str = obj.get("code").?.string;
            if (std.mem.eql(u8, code_str, "E0302")) {
                try std.testing.expect(line_s.len <= 450);
                saw_e0302 = true;
            } else if (std.mem.eql(u8, code_str, "E0321")) {
                try std.testing.expect(line_s.len <= 450);
                const wit_val = obj.get("wit") orelse return error.TestUnexpectedResult;
                try std.testing.expect(wit_val == .array);
                try std.testing.expectEqual(@as(usize, 3), wit_val.array.items.len);
                try std.testing.expect(wit_val.array.items[2].array.items.len >= 1);
                saw_e0321_wit = true;
            }
        }
        try std.testing.expect(saw_e0302);
        try std.testing.expect(saw_e0321_wit);
    }
}

// ---------------- Doc Engine, Init & Test IPC -----------------

test "test_phase114d_doc_e0021_init_agents_and_test_ndjson_fuzz_input" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const tmp_root = "build/tmp_phase114d_doc_init_test";
    const tmp_dir = tmp_root ++ "/core";
    std.Io.Dir.cwd().deleteTree(io, tmp_root) catch {};
    try std.Io.Dir.cwd().createDirPath(io, tmp_dir);
    defer std.Io.Dir.cwd().deleteTree(io, tmp_root) catch {};

    // [1] `corex doc --llm-guide` + `16 B` `std.Io.Writer` byte-exact parity & pure JSON `E0021` diagnostics:
    try std.testing.expectEqualStrings(
        "E0021",
        DiagnosticCode.e0021_unknown_doc_symbol.asCodeStr(),
    );
    {
        var guide_cap = try runCliCaptured(allocator, io, &.{ "doc", "--llm-guide" });
        defer guide_cap.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), guide_cap.exit_code);
        try std.testing.expect(std.mem.startsWith(u8, guide_cap.stdout, "# CoreX (.cx) v1.0 LLM & Agent Guide\n"));

        var tiny_writer: Tiny16BWriter = undefined;
        tiny_writer.initInPlace(allocator);
        defer tiny_writer.deinit();
        try doc_engine.writeEmbeddedLlmGuide(&tiny_writer.writer);
        try tiny_writer.writer.flush();
        try std.testing.expectEqualStrings(guide_cap.stdout, tiny_writer.sink_bytes.items);

        var sym_cap = try runCliCaptured(
            allocator,
            io,
            &.{ "doc", "--format=json", "cx/path.Path.write_atomic" },
        );
        defer sym_cap.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), sym_cap.exit_code);
        var parsed_sym = try std.json.parseFromSlice(std.json.Value, allocator, sym_cap.stdout, .{});
        defer parsed_sym.deinit();
        try std.testing.expect(std.mem.indexOf(u8, sym_cap.stdout, "write_atomic") != null);

        var miss_cap = try runCliCaptured(allocator, io, &.{ "doc", "cx/path.Path.write_atomc" });
        defer miss_cap.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 1), miss_cap.exit_code);
        try std.testing.expect(std.mem.indexOf(u8, miss_cap.stderr, "E0021") != null);
        try std.testing.expect(std.mem.indexOf(u8, miss_cap.stderr, "write_atomic") != null);

        // `corex doc --format=json cx/fs.NonExistent` -> single-line batch JSON on `stdout`, `0` `stderr` bytes:
        var miss_json = try runCliCaptured(
            allocator,
            io,
            &.{ "doc", "--format=json", "cx/fs.NonExistent" },
        );
        defer miss_json.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 1), miss_json.exit_code);
        try std.testing.expectEqual(@as(usize, 0), miss_json.stderr.len);
        const trimmed_json = std.mem.trimEnd(u8, miss_json.stdout, "\n");
        try std.testing.expectEqual(@as(usize, 0), std.mem.count(u8, trimmed_json, "\n"));
        var parsed_miss = try std.json.parseFromSlice(std.json.Value, allocator, trimmed_json, .{});
        defer parsed_miss.deinit();
        try std.testing.expect(!parsed_miss.value.object.get("sum").?.object.get("ok").?.bool);
        try std.testing.expect(std.mem.indexOf(u8, trimmed_json, "\"E0021\"") != null);
    }

    // [2] `corex init` empty-arg `E0003`, default vs. `--agents`, and non-overwriting `E0004` on re-init:
    const plain_ws = tmp_root ++ "/demo_plain";
    const agents_ws = tmp_root ++ "/demo_agents";
    {
        for ([_][]const u8{ "", "   " }) |empty_target| {
            var empty_init = try runCliCaptured(allocator, io, &.{ "init", empty_target });
            defer empty_init.deinit(allocator);
            try std.testing.expectEqual(@as(u8, 1), empty_init.exit_code);
            try std.testing.expect(std.mem.indexOf(u8, empty_init.stderr, "E0003") != null);
        }

        var init_plain = try runCliCaptured(allocator, io, &.{ "init", plain_ws });
        defer init_plain.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), init_plain.exit_code);
        try std.testing.expectError(
            error.FileNotFound,
            std.Io.Dir.cwd().openFile(io, plain_ws ++ "/AGENTS.md", .{ .mode = .read_only }),
        );
        const toml_bytes = try std.Io.Dir.cwd().readFileAlloc(
            io,
            plain_ws ++ "/corex.toml",
            allocator,
            .limited(16 * 1024),
        );
        defer allocator.free(toml_bytes);
        try std.testing.expect(std.mem.startsWith(u8, toml_bytes, corex.COREX_TOML_AGENT_HINT_LINE));

        // Stamp custom marker comments and assert re-running `corex init` fails with `E0004` without clobbering:
        const custom_toml = try std.fmt.allocPrint(allocator, "{s}# sentinel-preserve-toml\n", .{toml_bytes});
        defer allocator.free(custom_toml);
        try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = plain_ws ++ "/corex.toml", .data = custom_toml });
        const orig_main = try std.Io.Dir.cwd().readFileAlloc(
            io,
            plain_ws ++ "/src/main.cx",
            allocator,
            .limited(16 * 1024),
        );
        defer allocator.free(orig_main);
        const custom_main = try std.fmt.allocPrint(allocator, "{s}// sentinel-preserve-main.\n", .{orig_main});
        defer allocator.free(custom_main);
        try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = plain_ws ++ "/src/main.cx", .data = custom_main });

        var reinit_cap = try runCliCaptured(allocator, io, &.{ "init", plain_ws });
        defer reinit_cap.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 1), reinit_cap.exit_code);
        try std.testing.expect(std.mem.indexOf(u8, reinit_cap.stderr, "E0004") != null);

        const after_toml = try std.Io.Dir.cwd().readFileAlloc(
            io,
            plain_ws ++ "/corex.toml",
            allocator,
            .limited(16 * 1024),
        );
        defer allocator.free(after_toml);
        const after_main = try std.Io.Dir.cwd().readFileAlloc(
            io,
            plain_ws ++ "/src/main.cx",
            allocator,
            .limited(16 * 1024),
        );
        defer allocator.free(after_main);
        try std.testing.expectEqualStrings(custom_toml, after_toml);
        try std.testing.expectEqualStrings(custom_main, after_main);

        // Restore canonical `corex.toml` and `src/main.cx` for workspace `check` and `doc` tests below:
        try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = plain_ws ++ "/corex.toml", .data = toml_bytes });
        try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = plain_ws ++ "/src/main.cx", .data = orig_main });

        var init_ag = try runCliCaptured(allocator, io, &.{ "init", "--agents", agents_ws });
        defer init_ag.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), init_ag.exit_code);
        const agents_bytes = try std.Io.Dir.cwd().readFileAlloc(
            io,
            agents_ws ++ "/AGENTS.md",
            allocator,
            .limited(16 * 1024),
        );
        defer allocator.free(agents_bytes);
        try std.testing.expect(std.mem.indexOf(u8, agents_bytes, "corex doc --llm-guide") != null);
    }

    // [3] Workspace NDJSON `"hdr"` `"pkg":"demo-plain"`, `corex doc` security jail, & rich workspace `.cx` introspection:
    {
        var ws_chk = try runCliCaptured(allocator, io, &.{ "check", "--format=ndjson", plain_ws });
        defer ws_chk.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), ws_chk.exit_code);
        try std.testing.expectEqual(@as(usize, 0), ws_chk.stderr.len);
        const first_nl = std.mem.indexOfScalar(u8, ws_chk.stdout, '\n') orelse return error.TestUnexpectedResult;
        var hdr_json = try std.json.parseFromSlice(std.json.Value, allocator, ws_chk.stdout[0..first_nl], .{});
        defer hdr_json.deinit();
        try std.testing.expectEqualStrings("demo-plain", hdr_json.value.object.get("pkg").?.string);

        // Create decoy `<cwd>/core/panic.cx` and rich `src/rich_api.cx` inside `plain_ws`:
        try std.Io.Dir.cwd().createDirPath(io, plain_ws ++ "/core");
        try std.Io.Dir.cwd().writeFile(io, .{
            .sub_path = plain_ws ++ "/core/panic.cx",
            .data = "/# Decoy local core file.\n\n/| Decoy fn.\npub fn decoy(): u32 => 1_u32;\n",
        });
        try std.Io.Dir.cwd().writeFile(io, .{
            .sub_path = plain_ws ++ "/src/rich_api.cx",
            .data =
            \\/# Rich Workspace Documentation & Contract Fixture
            \\/#
            \\/# Exercises parameter modes/zones, tuple returns, depth-2 `@from` `IoError`, and SAST contracts.
            \\
            \\use cx/fs.{DurabilityMode, FsError};
            \\use cx/io.IoError;
            \\use cx/path.Path;
            \\
            \\/| Strongly typed watch handle newtype.
            \\@derive(Copy, Equatable, Debug)
            \\pub struct WatchId(
            \\    pub u32,
            \\);
            \\
            \\/| Intermediate error delegating to `IoError` struct summary.
            \\@derive(Debug, From)
            \\pub enum MidErr {
            \\    /| Intermediate deadline expired.
            \\    Timeout,
            \\    /| Delegated I/O failure.
            \\    @from
            \\    Io(IoError),
            \\}
            \\
            \\/| Top-level pipeline error delegating to `MidErr`.
            \\@derive(Debug, From)
            \\pub enum OuterErr {
            \\    /| Input payload was empty.
            \\    EmptyInput,
            \\    /| Delegated middle-tier error.
            \\    @from
            \\    Mid(MidErr),
            \\}
            \\
            \\/| Stateful frame processor.
            \\pub struct Processor {
            \\    /| Internal accumulator word.
            \\    pub state: u32,
            \\}
            \\
            \\impl Processor {
            \\    /| Transforms `src_view` into `scratch` and writes `out_count`.
            \\    /|
            \\    /| : src_view: Borrowed input payload.
            \\    /| : scratch: Mutable staging slice.
            \\    /| : sink_id: Consumed watch handle.
            \\    /| : out_count: Output item count.
            \\    /| : scale: Multiplier factor.
            \\    /| : mode: Crash-safety durability policy.
            \\    /| => Pair of `(processed_items, scaled_bytes)`.
            \\    /| ! EmptyInput: `src_view` has zero bytes.
            \\    @no_alloc @no_panic
            \\    pub fn run_pipeline(
            \\        &mut self,
            \\        src_view: &[u8],
            \\        scratch: &mut [u8],
            \\        sink_id: own WatchId,
            \\        out_count: &out u32,
            \\        /,
            \\        scale: u32,
            \\        *,
            \\        mode: DurabilityMode = .CrashSafe,
            \\    ): (u32, u64)!OuterErr {
            \\        var stack_pad: [u8; 64] = [0_u8; 64];
            \\        stack_pad[0_usize] = if mode == .CrashSafe => 1_u8 else 0_u8;
            \\        if src_view.is_empty() or scratch.is_empty() {
            \\            out_count.* = 0_u32;
            \\            return .Err(.EmptyInput);
            \\        }
            \\        self.state +%= sink_id.0 +% (stack_pad[0_usize] as u32);
            \\        out_count.* = scale;
            \\        return .Ok((scale, (src_view.len() as u64) *% (scale as u64)));
            \\    }
            \\}
            \\
            \\/| Returns a 1-element tuple result.
            \\pub fn single_tuple_ret(val: u32, /): (u32,)!IoError => .Ok((val,));
            \\
            \\/| Returns an empty-paren unit result.
            \\pub fn unit_paren_ret(): ()!IoError => .Ok(());
            \\
            \\/| Queries filesystem metadata to exercise inferred `fs` capability projection.
            \\pub fn probe_file_len(target: Path, /): u64!FsError => .Ok(target.metadata()?.len());
            ++ "\n",
        });

        const saved_cwd = try std.process.currentPathAlloc(io, allocator);
        defer allocator.free(saved_cwd);
        try std.process.setCurrentPath(io, plain_ws);
        defer std.process.setCurrentPath(io, saved_cwd) catch unreachable;

        // `E0021` rejection across all escaping, malformed, unauthorized `core/*`, and mismatched `<pkg>/` queries:
        for ([_][]const u8{
            "../outside",
            "./core/panic",
            "",
            ".",
            "..",
            "cx/fs..File",
            "C:/foo",
            "bogus_pkg/main",
        }) |bad_doc_query| {
            var bad_doc = try runCliCaptured(
                allocator,
                io,
                &.{ "doc", "--format=json", bad_doc_query },
            );
            defer bad_doc.deinit(allocator);
            try std.testing.expectEqual(@as(u8, 1), bad_doc.exit_code);
            try std.testing.expectEqual(@as(usize, 0), bad_doc.stderr.len);
            try std.testing.expect(std.mem.indexOf(u8, bad_doc.stdout, "\"E0021\"") != null);
        }

        // Matching workspace `[package].name` (`demo_plain/main`) succeeds:
        var own_pkg_doc = try runCliCaptured(allocator, io, &.{ "doc", "--format=json", "demo_plain/main" });
        defer own_pkg_doc.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), own_pkg_doc.exit_code);

        // Tuple newtype `WatchId(pub u32)` has compact signature without stray trailing comma:
        var watch_doc = try runCliCaptured(allocator, io, &.{ "doc", "--format=json", "rich_api.WatchId" });
        defer watch_doc.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), watch_doc.exit_code);
        var watch_json = try std.json.parseFromSlice(std.json.Value, allocator, watch_doc.stdout, .{});
        defer watch_json.deinit();
        try std.testing.expectEqualStrings(
            "pub struct WatchId(pub u32)",
            watch_json.value.object.get("sig").?.string,
        );

        // Full callable JSON inspection on `rich_api.Processor.run_pipeline`:
        var pipe_doc = try runCliCaptured(
            allocator,
            io,
            &.{ "doc", "--format=json", "rich_api.Processor.run_pipeline" },
        );
        defer pipe_doc.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), pipe_doc.exit_code);
        try std.testing.expectEqual(@as(usize, 0), pipe_doc.stderr.len);
        var pipe_json = try std.json.parseFromSlice(std.json.Value, allocator, pipe_doc.stdout, .{});
        defer pipe_json.deinit();
        const pipe_obj = pipe_json.value.object;
        const pipe_sig = pipe_obj.get("sig").?.string;
        try std.testing.expect(std.mem.indexOf(u8, pipe_sig, "&mut self") != null);
        try std.testing.expect(std.mem.indexOf(u8, pipe_sig, "scratch: &mut [u8]") != null);
        try std.testing.expect(std.mem.indexOf(u8, pipe_sig, "= .CrashSafe") != null);
        try std.testing.expectEqualStrings(
            "(u32, u64)",
            pipe_obj.get("ret").?.object.get("ok").?.string,
        );

        const params_arr = pipe_obj.get("params").?.array.items;
        try std.testing.expectEqual(@as(usize, 6), params_arr.len);
        try std.testing.expectEqualStrings("borrow", params_arr[0].object.get("mode").?.string);
        try std.testing.expectEqualStrings("pos", params_arr[0].object.get("zone").?.string);
        try std.testing.expectEqualStrings("mut_borrow", params_arr[1].object.get("mode").?.string);
        try std.testing.expectEqualStrings("pos", params_arr[1].object.get("zone").?.string);
        try std.testing.expectEqualStrings("own", params_arr[2].object.get("mode").?.string);
        try std.testing.expectEqualStrings("out", params_arr[3].object.get("mode").?.string);
        try std.testing.expectEqualStrings("val", params_arr[4].object.get("mode").?.string);
        try std.testing.expectEqualStrings("pos_kw", params_arr[4].object.get("zone").?.string);
        try std.testing.expectEqualStrings("val", params_arr[5].object.get("mode").?.string);
        try std.testing.expectEqualStrings("kw", params_arr[5].object.get("zone").?.string);
        try std.testing.expectEqualStrings(".CrashSafe", params_arr[5].object.get("default").?.string);

        // Verify depth-2 `OuterErr -> MidErr -> IoError -> IoErrorKind` inline expansion without fake `.kind` row:
        const errs_arr = pipe_obj.get("errors").?.array.items;
        var saw_empty_input = false;
        var saw_mid_timeout = false;
        var saw_mid_io_not_found = false;
        for (errs_arr) |err_item| {
            const v_label = err_item.object.get("variant").?.string;
            try std.testing.expect(!std.mem.endsWith(u8, v_label, ".kind"));
            try std.testing.expect(!std.mem.eql(u8, v_label, "kind"));
            if (std.mem.eql(u8, v_label, "EmptyInput")) saw_empty_input = true;
            if (std.mem.eql(u8, v_label, "Mid.Timeout")) saw_mid_timeout = true;
            if (std.mem.eql(u8, v_label, "Mid.Io.NotFound")) saw_mid_io_not_found = true;
        }
        try std.testing.expect(saw_empty_input and saw_mid_timeout and saw_mid_io_not_found);

        // Verify `FnRegionSummary` SAST contracts (`@no_alloc`, `@no_panic`, `max_stack_bytes`, and `fs` caps):
        const contracts_obj = pipe_obj.get("contracts").?.object;
        try std.testing.expect(contracts_obj.get("no_alloc").?.bool);
        try std.testing.expect(contracts_obj.get("no_panic").?.bool);
        try std.testing.expect(contracts_obj.get("max_stack_bytes").?.integer >= 64);

        var fs_probe_doc = try runCliCaptured(
            allocator,
            io,
            &.{ "doc", "--format=json", "rich_api.probe_file_len" },
        );
        defer fs_probe_doc.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), fs_probe_doc.exit_code);
        try std.testing.expect(std.mem.indexOf(u8, fs_probe_doc.stdout, "\"fs\"") != null);

        // Verify `(u32,)!IoError` -> `"(u32,)"` and `()!IoError` -> `"unit"`:
        var tup1_doc = try runCliCaptured(
            allocator,
            io,
            &.{ "doc", "--format=json", "rich_api.single_tuple_ret" },
        );
        defer tup1_doc.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), tup1_doc.exit_code);
        var tup1_json = try std.json.parseFromSlice(std.json.Value, allocator, tup1_doc.stdout, .{});
        defer tup1_json.deinit();
        try std.testing.expectEqualStrings(
            "(u32,)",
            tup1_json.value.object.get("ret").?.object.get("ok").?.string,
        );

        var unit_doc = try runCliCaptured(
            allocator,
            io,
            &.{ "doc", "--format=json", "rich_api.unit_paren_ret" },
        );
        defer unit_doc.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), unit_doc.exit_code);
        var unit_json = try std.json.parseFromSlice(std.json.Value, allocator, unit_doc.stdout, .{});
        defer unit_json.deinit();
        try std.testing.expectEqualStrings(
            "unit",
            unit_json.value.object.get("ret").?.object.get("ok").?.string,
        );

        // Verify `--signatures`, `--search`, `--format=md`, and `--out <path>`:
        var sigs_cap = try runCliCaptured(
            allocator,
            io,
            &.{ "doc", "--format=json", "--signatures", "rich_api" },
        );
        defer sigs_cap.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), sigs_cap.exit_code);
        try std.testing.expect(std.mem.indexOf(u8, sigs_cap.stdout, "rich_api.Processor.run_pipeline") != null);

        var search_cap = try runCliCaptured(
            allocator,
            io,
            &.{ "doc", "--format=json", "--search", "run_pipeline" },
        );
        defer search_cap.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), search_cap.exit_code);
        try std.testing.expect(std.mem.indexOf(u8, search_cap.stdout, "rich_api.Processor.run_pipeline") != null);

        const md_out_rel = "rendered_pipeline.md";
        var md_out_cap = try runCliCaptured(
            allocator,
            io,
            &.{ "doc", "--format=md", "--out", md_out_rel, "rich_api.Processor.run_pipeline" },
        );
        defer md_out_cap.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), md_out_cap.exit_code);
        try std.testing.expectEqual(@as(usize, 0), md_out_cap.stdout.len);
        const md_disk = try std.Io.Dir.cwd().readFileAlloc(io, md_out_rel, allocator, .limited(64 * 1024));
        defer allocator.free(md_disk);
        try std.testing.expect(std.mem.indexOf(u8, md_disk, "### `rich_api.Processor.run_pipeline`") != null or
            std.mem.indexOf(u8, md_disk, "run_pipeline") != null);
        try std.testing.expect(std.mem.indexOf(u8, md_disk, "Mid.Io.NotFound") != null);
    }

    // [4] `json_renderer` edge cases (`resolveLineColToSpan4`, `resolveSpan4`, `resolveSarifRegion`, Win32/UNC/POSIX):
    {
        var interner = try StringInterner.init(allocator);
        defer interner.deinit();
        var source_map = VfsSourceMap.init(allocator, &interner);
        defer source_map.deinit(io);

        const invalid_utf8_src = "let bad = \"\xFF\xE2\x80\";\nlet ok = 1_u32;\n";
        const bad_fid = try source_map.setOverlay("D:\\ws\\src\\a.cx", invalid_utf8_src, .root);
        const rend = JsonDiagRenderer.init(&source_map, &interner, "d:/ws");

        const oob_lc = json_renderer.resolveLineColToSpan4(
            &source_map,
            "d:/ws",
            "\\\\?\\D:\\ws\\src\\a.cx",
            999,
            12,
        );
        try std.testing.expect(oob_lc.start_byte <= oob_lc.end_byte);
        try std.testing.expect(oob_lc.end_byte <= invalid_utf8_src.len);

        const corrupt_lc = json_renderer.resolveLineColToSpan4(
            &source_map,
            "d:/ws",
            "src/a.cx",
            1,
            14,
        );
        try std.testing.expect(corrupt_lc.start_byte <= corrupt_lc.end_byte);
        try std.testing.expect(corrupt_lc.end_byte <= invalid_utf8_src.len);

        for ([_]Span{
            .{ .file_id = bad_fid, .start_byte = 50, .end_byte = 10 },
            .{ .file_id = bad_fid, .start_byte = 999, .end_byte = 1200 },
        }) |edge_span| {
            const clamped_s4 = json_renderer.resolveSpan4(&source_map, edge_span);
            try std.testing.expect(clamped_s4.start_byte <= clamped_s4.end_byte);
            try std.testing.expect(clamped_s4.end_byte <= invalid_utf8_src.len);

            const sarif_reg = rend.resolveSarifRegion(edge_span);
            try std.testing.expect(sarif_reg.byte_offset + sarif_reg.byte_length <= invalid_utf8_src.len);
            try std.testing.expect(
                sarif_reg.end_line > sarif_reg.start_line or
                    (sarif_reg.end_line == sarif_reg.start_line and sarif_reg.end_col >= sarif_reg.start_col),
            );
        }

        var norm_buf: [json_renderer.MAX_NORM_PATH_BYTES]u8 = undefined;
        try std.testing.expectEqualStrings(
            "src/a.cx",
            json_renderer.normalizePosixRelPath("\\\\?\\D:\\ws\\src\\a.cx", "d:/ws", &norm_buf),
        );
        try std.testing.expectEqualStrings(
            "src/a.cx",
            json_renderer.normalizePosixRelPath(
                "\\\\?\\UNC\\srv\\share\\ws\\src\\a.cx",
                "//SRV/SHARE/ws",
                &norm_buf,
            ),
        );
        try std.testing.expectEqualStrings(
            "/home/User/ws/src/a.cx",
            json_renderer.normalizePosixRelPath("/home/User/ws/src/a.cx", "/home/user/ws", &norm_buf),
        );
        try std.testing.expectEqualStrings(
            "src/a.cx",
            json_renderer.normalizePosixRelPath("/home/User/ws/src/a.cx", "/home/User/ws", &norm_buf),
        );

        // `extractCxTestIpcEventObjectsAlloc` recovers a valid frame immediately after an unclosed prefix:
        const corrupt_then_valid_ipc =
            "\x1ECX_TEST_EVT:corrupt_partial" ++
            "\x1ECX_TEST_EVT:{\"k\":\"test_fail\",\"test\":\"recovers_cleanly\",\"mode\":\"unit\"," ++
            "\"file\":\"\\\\\\\\?\\\\D:\\\\ws\\\\src\\\\a.cx\",\"span\":[0,0,2,5]," ++
            "\"replay\":\"corex test --filter=\\\"recovers_cleanly\\\"\"}\x1F\n";
        var recovered_objs: std.ArrayListUnmanaged([]u8) = .empty;
        defer {
            for (recovered_objs.items) |obj_s| allocator.free(obj_s);
            recovered_objs.deinit(allocator);
        }
        try rend.extractCxTestIpcEventObjectsAlloc(allocator, corrupt_then_valid_ipc, &recovered_objs);
        try std.testing.expectEqual(@as(usize, 1), recovered_objs.items.len);
        var parsed_rec = try std.json.parseFromSlice(std.json.Value, allocator, recovered_objs.items[0], .{});
        defer parsed_rec.deinit();
        try std.testing.expectEqualStrings("recovers_cleanly", parsed_rec.value.object.get("test").?.string);
        try std.testing.expectEqualStrings("src/a.cx", parsed_rec.value.object.get("file").?.string);
    }

    // [5] `corex test` outer-sink non-duplication, `--sim` `"hdr"` seed, `> 64 KiB` `--fuzz-input`, & `cx.test` replay:
    {
        var bad_hex = try runCliCaptured(
            allocator,
            io,
            &.{ "test", "--format=ndjson", "--fuzz-input=xyz" },
        );
        defer bad_hex.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 1), bad_hex.exit_code);
        try std.testing.expectEqual(@as(usize, 0), bad_hex.stderr.len);
        try std.testing.expect(std.mem.indexOf(u8, bad_hex.stdout, "\"code\":\"E0001\"") != null);

        // `> 64 KiB` (`131,074` `'a'` hex chars) `--fuzz-input` rejected with `E0001` and `0` `stderr` bytes:
        const huge_arg = try allocator.alloc(u8, "--fuzz-input=".len + 131_074);
        defer allocator.free(huge_arg);
        @memcpy(huge_arg[0.."--fuzz-input=".len], "--fuzz-input=");
        @memset(huge_arg["--fuzz-input=".len..], 'a');
        var huge_cap = try runCliCaptured(
            allocator,
            io,
            &.{ "test", "--format=ndjson", huge_arg },
        );
        defer huge_cap.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 1), huge_cap.exit_code);
        try std.testing.expectEqual(@as(usize, 0), huge_cap.stderr.len);
        try std.testing.expectEqual(@as(usize, 3), try expectValidNdjsonLines(allocator, huge_cap.stdout));
        try std.testing.expect(std.mem.indexOf(u8, huge_cap.stdout, "\"code\":\"E0001\"") != null);

        // Full `cx.test` (`stdlib/cx/test.cx`) suite testing `AllocTelemetryTls` balance & quoted `"replay"`:
        const app_test_path = tmp_root ++ "/app_fuzz_telemetry_tests.cx";
        try std.Io.Dir.cwd().writeFile(io, .{
            .sub_path = app_test_path,
            .data =
            \\/# `cx.test` Fuzz Replay, Quoted Replay & `AllocTelemetryTls` Balance Fixture
            \\/#
            \\/# Exercises `stdlib/cx/test.cx` under `--sim --format=ndjson` and `--fuzz-input`.
            \\
            \\use cx/mem.{disable_alloc_telemetry, enable_alloc_telemetry, snapshot_alloc_telemetry};
            \\use cx/test.assert_eq;
            \\
            \\test "passes_cleanly" {
            \\    assert_eq(&(2_i32 + 2_i32), &4_i32);
            \\}
            \\
            \\test "telemetry_balance_step1" (data: &[u8]) {
            \\    enable_alloc_telemetry();
            \\    let snap = snapshot_alloc_telemetry();
            \\    assert_eq(&snap.live_system_blocks, &0_u64);
            \\    assert_eq(&data.len(), &1_usize);
            \\    assert_eq(&data[0_usize], &0x2A_u8);
            \\}
            \\
            \\test "telemetry_balance_step2" (data: &[u8]) {
            \\    let snap = snapshot_alloc_telemetry();
            \\    disable_alloc_telemetry();
            \\    assert_eq(&snap.live_system_blocks, &0_u64);
            \\    assert_eq(&snap.live_arena_slabs, &0_u64);
            \\    assert_eq(&data[0_usize], &0x2A_u8);
            \\}
            \\
            \\test "rejects_bang_byte" (data: &[u8]) {
            \\    if data.len() == 1_usize and data[0_usize] == 0x21_u8 {
            \\        assert_eq(&data[0_usize], &0x2A_u8);
            \\    }
            \\}
            ++ "\n",
        });

        // Outer-sink non-duplication on cross-target `wasm32-unknown-freestanding` `corex test --format=ndjson`:
        var cross_test = try runCliCaptured(
            allocator,
            io,
            &.{
                "test",
                "--format=ndjson",
                "--target=wasm32-unknown-freestanding",
                app_test_path,
            },
        );
        defer cross_test.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 1), cross_test.exit_code);
        try std.testing.expectEqual(@as(usize, 0), cross_test.stderr.len);
        try std.testing.expectEqual(@as(usize, 3), try expectValidNdjsonLines(allocator, cross_test.stdout));
        try std.testing.expect(std.mem.indexOf(u8, cross_test.stdout, "\"errors\":1") != null);

        // Standalone `corex test --sim --format=ndjson` includes non-null `"seed"` in `"hdr"` + leak-free `0x2a` replay:
        var ok_replay = try runCliCaptured(
            allocator,
            io,
            &.{
                "test",
                "--sim",
                "--format=ndjson",
                "--fuzz-input=0x2a",
                "--filter=telemetry_balance_step",
                app_test_path,
            },
        );
        defer ok_replay.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), ok_replay.exit_code);
        try std.testing.expectEqual(@as(usize, 0), ok_replay.stderr.len);
        const hdr_end = std.mem.indexOfScalar(u8, ok_replay.stdout, '\n') orelse return error.TestUnexpectedResult;
        var parsed_hdr = try std.json.parseFromSlice(std.json.Value, allocator, ok_replay.stdout[0..hdr_end], .{});
        defer parsed_hdr.deinit();
        const seed_field = parsed_hdr.value.object.get("seed") orelse return error.TestUnexpectedResult;
        try std.testing.expect(seed_field != .null);
        if (seed_field == .string) {
            const hex_tail = if (std.mem.startsWith(u8, seed_field.string, "0x"))
                seed_field.string[2..]
            else
                seed_field.string;
            try std.testing.expect((try std.fmt.parseUnsigned(u64, hex_tail, 16)) > 0);
        } else {
            try std.testing.expect(seed_field == .integer);
        }
        try std.testing.expect(std.mem.indexOf(u8, ok_replay.stdout, "\"ok\":true") != null);

        // Failing `--fuzz-input=0x21` emits `"k":"fuzz_fail"` with portable quoted `--filter="rejects_bang_byte"`:
        var fail_replay = try runCliCaptured(
            allocator,
            io,
            &.{
                "test",
                "--sim",
                "--format=ndjson",
                "--fuzz-input=0x21",
                "--filter=rejects_bang_byte",
                app_test_path,
            },
        );
        defer fail_replay.deinit(allocator);
        try std.testing.expect(fail_replay.exit_code != 0);
        try std.testing.expectEqual(@as(usize, 0), fail_replay.stderr.len);
        _ = try expectValidNdjsonLines(allocator, fail_replay.stdout);
        try std.testing.expect(std.mem.indexOf(u8, fail_replay.stdout, "\"k\":\"fuzz_fail\"") != null);
        try std.testing.expect(std.mem.indexOf(u8, fail_replay.stdout, "\"input_hex\":\"21\"") != null);
        try std.testing.expect(
            std.mem.indexOf(
                u8,
                fail_replay.stdout,
                "\"replay\":\"corex test --fuzz-input=0x21 --filter=\\\"rejects_bang_byte\\\"\"",
            ) != null,
        );
    }
}

// ----------- Four-Tier Differential Backend Parity ------------

test "test_phase114d_four_tier_diff_backends_scaffold_exemplars_and_cx_test_dev_and_release" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const tmp_root = "build/tmp_phase114d_diff_backends";
    std.Io.Dir.cwd().deleteTree(io, tmp_root) catch {};
    try std.Io.Dir.cwd().createDirPath(io, tmp_root);
    defer std.Io.Dir.cwd().deleteTree(io, tmp_root) catch {};

    // [1] Scaffold `plain_ws` via `corex init` and verify `docs/llm_guide.md` §4 + `stdlib/cx/test.cx` across 4 tiers:
    const plain_ws = tmp_root ++ "/demo_plain";
    {
        var init_cap = try runCliCaptured(allocator, io, &.{ "init", plain_ws });
        defer init_cap.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), init_cap.exit_code);

        try std.Io.Dir.cwd().writeFile(io, .{
            .sub_path = plain_ws ++ "/src/main.cx",
            .data =
            \\/# Scaffolded Application, `docs/llm_guide.md` §4 & `stdlib/cx/test.cx` 4-Tier Parity Suite
            \\/#
            \\/# Exercises `CowStr`, `mix`, `count_units`, `save_file`, `ChoiceCursor`, and `@derive(Arbitrary)`.
            \\
            \\use cx/fs.{DurabilityMode, FsError};
            \\use cx/io.{IoError, println};
            \\use cx/mem.snapshot_alloc_telemetry;
            \\use cx/path.Path;
            \\use cx/str.String;
            \\use cx/test.{Arbitrary, ChoiceCursor, assert_eq, assert_str_eq};
            \\
            \\// ---------------------------------------- TYPES ----------------------------------------
            \\/| Errors from [`save_file`].
            \\@derive(Copy, Equatable, Debug, From)
            \\pub enum SaveError {
            \\    /| Slice was empty.
            \\    EmptyPayload,
            \\    /| Open or sync failed.
            \\    @from
            \\    Fs(FsError),
            \\    /| Write failed.
            \\    @from
            \\    Io(IoError),
            \\}
            \\
            \\/| Borrowed or owned text.
            \\pub enum CowStr {
            \\    /| Borrowed slice.
            \\    Borrowed(str),
            \\    /| Owned `String`.
            \\    Owned(String),
            \\}
            \\
            \\/| Structured `@derive(Arbitrary)` record decoded across all 4 backend tiers.
            \\@derive(Copy, Equatable, Clone, Debug, Arbitrary)
            \\pub struct SmallPacket {
            \\    /| Header tag byte.
            \\    pub tag: u8 = 0,
            \\    /| Signed payload delta.
            \\    pub delta: i16 = 0,
            \\    /| Boolean valid flag.
            \\    pub ok: bool = false,
            \\}
            \\
            \\// ------------------------------------- PUBLIC API --------------------------------------
            \\impl CowStr {
            \\    /| Zero-alloc view.
            \\    @no_alloc @no_panic @must_use
            \\    pub fn as_str(&self): str => match self {
            \\        .Borrowed(view) => view,
            \\        .Owned(&owned) => owned.as_str(),
            \\    };
            \\}
            \\
            \\impl u8 | u16 | u32 {
            \\    /| Mixes `self` with `seed`.
            \\    @no_alloc @no_panic @must_use
            \\    pub fn mix(self, seed: u64, /): u64 => (seed ^ (self as u64)) *% 0x9E37_79B9_u64;
            \\}
            \\
            \\/| Writes `buf` durably to `dst`.
            \\/|
            \\/| ! EmptyPayload: `buf` is empty.
            \\/| ! Fs: Open or sync failed.
            \\/| ! Io: Write failed.
            \\pub fn save_file(dst: Path, buf: &[u8], /, *, mode: DurabilityMode = .CrashSafe): unit!SaveError {
            \\    if buf.is_empty() {
            \\        return .Err(.EmptyPayload);
            \\    }
            \\    var file = dst.create()?;
            \\    errdefer file.close();
            \\    file.write_all(buf)?;
            \\    file.sync(mode)?;
            \\    file.close();
            \\    return .Ok(());
            \\}
            \\
            \\/| Counts unit variants on `E`.
            \\@must_use
            \\pub fn count_units[E](): u32 {
            \\    var n = 0_u32;
            \\    comptime for item in @type_info[E]().as_enum().variants {
            \\        if @size_of[@Type(item.payload_ty_id)]() == 0_usize {
            \\            n +|= 1_u32;
            \\        }
            \\    }
            \\    return n;
            \\}
            \\
            \\// ---------------------------------------- MAIN -----------------------------------------
            \\/| Runs the application entrypoint.
            \\pub fn main() {
            \\    println("Hello, CoreX!");
            \\}
            \\
            \\// ---------------------------------------- TESTS ----------------------------------------
            \\test "llm_guide_exemplars_four_tier_parity" {
            \\    let borrowed = CowStr.Borrowed("corex-v1");
            \\    let owned = CowStr.Owned(String.from_str("owned-mvs"));
            \\    assert_str_eq("corex-v1", borrowed.as_str());
            \\    assert_str_eq("owned-mvs", owned.as_str());
            \\    assert_eq(&(7_u8).mix(11_u64), &(7_u32).mix(11_u64));
            \\    assert_eq(&(7_u16).mix(11_u64), &(7_u32).mix(11_u64));
            \\    assert_eq(&count_units[SaveError](), &1_u32);
            \\    let empty_res = save_file(Path("build/tmp_phase114d_diff_backends/unused.bin"), &[]);
            \\    assert_eq(&(empty_res is .Err(.EmptyPayload)), &true);
            \\}
            \\
            \\test "choice_cursor_and_arbitrary_four_tier_parity" {
            \\    let zero_bytes: [u8; 16] = [0_u8; 16];
            \\    var zero_cur = ChoiceCursor.fast(&zero_bytes);
            \\    if SmallPacket.arbitrary(&mut zero_cur) is .Ok(pkt_zero) {
            \\        assert_eq(&pkt_zero.tag, &0_u8);
            \\        assert_eq(&pkt_zero.delta, &0_i16);
            \\        assert_eq(&pkt_zero.ok, &false);
            \\    } else {
            \\        unreachable;
            \\    }
            \\
            \\    let seed_bytes: [u8; 8] = [0x2A_u8, 0x05_u8, 0x01_u8, 0x7F_u8, 0x11_u8, 0x22_u8, 0x33_u8, 0x44_u8];
            \\    var cur_a = ChoiceCursor.fast(&seed_bytes);
            \\    var cur_b = ChoiceCursor.fast(&seed_bytes);
            \\    let res_a = SmallPacket.arbitrary(&mut cur_a);
            \\    let res_b = SmallPacket.arbitrary(&mut cur_b);
            \\    assert_eq(&(res_a == res_b), &true);
            \\
            \\    let snap = snapshot_alloc_telemetry();
            \\    assert_eq(&snap.live_system_blocks, &0_u64);
            \\}
            ++ "\n",
        });

        for ([_][]const u8{ "--dev", "--release" }) |opt_flag| {
            var diff_cap = try runCliCaptured(
                allocator,
                io,
                &.{ "test", "--diff-backends", opt_flag, plain_ws },
            );
            defer diff_cap.deinit(allocator);
            if (diff_cap.exit_code != 0) {
                std.debug.print(
                    "4-tier diff failure on plain_ws ({s}):\nstdout: {s}\nstderr: {s}\n",
                    .{ opt_flag, diff_cap.stdout, diff_cap.stderr },
                );
            }
            try std.testing.expectEqual(@as(u8, 0), diff_cap.exit_code);
        }
    }
}

// ---------- Stage-4 Regressions & Hermetic Hardening ----------

test "test_phase114d_cold_vs_warm_cxd_parity_corrupt_self_healing_and_cxi_mismatch" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const tmp_root = "build/tmp_phase114d_cxd_cold_warm";
    const shared_home = tmp_root ++ "/home";
    std.Io.Dir.cwd().deleteTree(io, tmp_root) catch {};
    try std.Io.Dir.cwd().createDirPath(io, shared_home);
    defer std.Io.Dir.cwd().deleteTree(io, tmp_root) catch {};

    const home_env = [_][2][]const u8{.{ "COREX_HOME", shared_home }};

    // [1] Cold `.cxd` build vs. warm `.cxd` cache hit must produce byte-exact `pretty` & `json` output:
    var cold_json = try runCliCapturedWithEnv(
        allocator,
        io,
        &home_env,
        &.{ "doc", "--format=json", "cx/path.Path.write_atomic" },
    );
    defer cold_json.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), cold_json.exit_code);

    var warm_json = try runCliCapturedWithEnv(
        allocator,
        io,
        &home_env,
        &.{ "doc", "--format=json", "cx/path.Path.write_atomic" },
    );
    defer warm_json.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), warm_json.exit_code);
    try std.testing.expectEqualStrings(cold_json.stdout, warm_json.stdout);

    var warm_pretty = try runCliCapturedWithEnv(
        allocator,
        io,
        &home_env,
        &.{ "doc", "cx/path.Path.write_atomic" },
    );
    defer warm_pretty.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), warm_pretty.exit_code);

    var cold_pretty = try runCliCaptured(allocator, io, &.{ "doc", "cx/path.Path.write_atomic" });
    defer cold_pretty.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), cold_pretty.exit_code);
    try std.testing.expectEqualStrings(cold_pretty.stdout, warm_pretty.stdout);

    // [2] Corrupt the cached on-disk `.cxd` file under `<COREX_HOME>/cache/blake3/cxi/` and verify self-healing:
    var found_cxd_rel: ?[]u8 = null;
    defer if (found_cxd_rel) |rel_p| allocator.free(rel_p);
    {
        var cxi_dir = try std.Io.Dir.cwd().openDir(
            io,
            shared_home ++ "/cache/blake3/cxi",
            .{ .iterate = true },
        );
        defer cxi_dir.close(io);
        var walker = try cxi_dir.walk(allocator);
        defer walker.deinit();
        while (try walker.next(io)) |entry| {
            if (entry.kind == .file and std.mem.endsWith(u8, entry.path, ".cxd")) {
                found_cxd_rel = try std.fmt.allocPrint(
                    allocator,
                    "{s}/cache/blake3/cxi/{s}",
                    .{ shared_home, entry.path },
                );
                break;
            }
        }
    }
    const cxd_disk_path = found_cxd_rel orelse return error.MissingPublishedStdlibCxdSidecar;
    if (std.Io.Dir.cwd().openFile(io, cxd_disk_path, .{})) |ro_file| {
        defer ro_file.close(io);
        if (ro_file.stat(io)) |ro_stat| {
            ro_file.setPermissions(
                io,
                corex.pkg_cache.withReadOnlyPermission(ro_stat.permissions, false),
            ) catch {};
        } else |_| {}
    } else |_| {}
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = cxd_disk_path,
        .data = "CXD1_CORRUPTED_TRUNCATED_SIDECAR_PAYLOAD_ON_DISK________________",
    });

    var healed_json = try runCliCapturedWithEnv(
        allocator,
        io,
        &home_env,
        &.{ "doc", "--format=json", "cx/path.Path.write_atomic" },
    );
    defer healed_json.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), healed_json.exit_code);
    try std.testing.expectEqualStrings(cold_json.stdout, healed_json.stdout);

    const healed_raw = try std.Io.Dir.cwd().readFileAlloc(
        io,
        cxd_disk_path,
        allocator,
        .limited(16 * 1024 * 1024),
    );
    defer allocator.free(healed_raw);
    const healed_aligned = try allocator.alignedAlloc(u8, .@"8", healed_raw.len);
    defer allocator.free(healed_aligned);
    @memcpy(healed_aligned, healed_raw);
    _ = try CxdView.parseAndValidate(healed_aligned);

    // [3] Verify `loadOptionalVerifiedCxdSidecarWithCxi` `cxi_blake3` binding and `replaceCxdSidecar`:
    {
        var cache = try PkgCache.init(allocator, tmp_root ++ "/unit_cache", 4, 256 * 1024);
        defer cache.deinit();

        const cxd_v1 = try buildSampleCxdAlloc(allocator, "demo/mod", "alpha", 0x44);
        defer allocator.free(cxd_v1);
        const cxd_v2 = try buildSampleCxdAlloc(allocator, "demo/mod", "beta", 0x99);
        defer allocator.free(cxd_v2);
        const tree_key: [32]u8 = @splat(0x77);

        try cache.publishCxdSidecar(io, cxd_v1, tree_key, null, Span.ZERO);
        const hit_v1 = (try cache.loadOptionalVerifiedCxdSidecarWithCxi(
            io,
            tree_key,
            @as(?[32]u8, @splat(0x44)),
            null,
            Span.ZERO,
        )) orelse return error.TestUnexpectedResult;
        defer allocator.free(hit_v1.owned_bytes);
        try std.testing.expect(hit_v1.view.findSymbolIndex("demo/mod.alpha") != null);

        try std.testing.expectError(
            error.CacheIntegrityMismatch,
            cache.loadOptionalVerifiedCxdSidecarWithCxi(
                io,
                tree_key,
                @as(?[32]u8, @splat(0x99)),
                null,
                Span.ZERO,
            ),
        );

        try cache.replaceCxdSidecar(io, tree_key, cxd_v2);
        const hit_v2 = (try cache.loadOptionalVerifiedCxdSidecarWithCxi(
            io,
            tree_key,
            @as(?[32]u8, @splat(0x99)),
            null,
            Span.ZERO,
        )) orelse return error.TestUnexpectedResult;
        defer allocator.free(hit_v2.owned_bytes);
        try std.testing.expect(hit_v2.view.findSymbolIndex("demo/mod.beta") != null);
    }
}

test "test_phase114d_cold_workspace_sibling_error_enum_struct_variant_and_unverified_contracts" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const tmp_root = "build/tmp_phase114d_cold_ws_doc";
    const ws_dir = tmp_root ++ "/cold_app";
    std.Io.Dir.cwd().deleteTree(io, tmp_root) catch {};
    try std.Io.Dir.cwd().createDirPath(io, tmp_root);
    defer std.Io.Dir.cwd().deleteTree(io, tmp_root) catch {};

    var init_cap = try runCliCaptured(allocator, io, &.{ "init", ws_dir });
    defer init_cap.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), init_cap.exit_code);

    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = ws_dir ++ "/src/errors.cx",
        .data =
        \\/# Application Error Taxonomy
        \\/#
        \\/# Combines unit, struct-payload, and `@from`-delegated `IoError` variants.
        \\
        \\use cx/io.IoError;
        \\
        \\/| Application domain failure variants.
        \\@derive(Copy, Equatable, Clone, Debug, From)
        \\pub enum AppError {
        \\    /| Payload slice was empty.
        \\    Empty,
        \\    /| Malformed record field at `field`.
        \\    BadRecord {
        \\        /| Zero-based field index.
        \\        field: u32,
        \\    },
        \\    /| Underlying I/O subsystem failure.
        \\    @from
        \\    Io(IoError),
        \\}
        ++ "\n",
    });

    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = ws_dir ++ "/src/service.cx",
        .data =
        \\/# Cold Sibling Error Expansion Service
        \\/#
        \\/# Imports `./errors.AppError` on a cold workspace query.
        \\
        \\use ./errors.AppError;
        \\
        \\/| Decodes a record header from `raw`.
        \\pub fn decode_header(raw: str, /): u32!AppError {
        \\    if raw.is_empty() {
        \\        return .Err(.Empty);
        \\    }
        \\    return .Ok(raw.len() as% u32);
        \\}
        ++ "\n",
    });

    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = ws_dir ++ "/src/ffi_and_broken.cx",
        .data =
        \\/# Unverified FFI & Erroring Function Contract Fixture
        \\/#
        \\/# Verifies `corex doc` never claims `@no_alloc` / `@no_panic` / `@no_block` without MIR SAST proof.
        \\
        \\extern "C" {
        \\    /| Opaque foreign C callback.
        \\    pub fn ext_c_step(code: i32): i32;
        \\}
        \\
        \\/| Broken function containing an unresolved symbol error.
        \\pub fn broken_compute(seed: i32, /): i32 {
        \\    return seed + unresolved_identifier_xyz;
        \\}
        ++ "\n",
    });

    const saved_cwd = try std.process.currentPathAlloc(io, allocator);
    defer allocator.free(saved_cwd);
    try std.process.setCurrentPath(io, ws_dir);
    defer std.process.setCurrentPath(io, saved_cwd) catch unreachable;

    // [1] Cold workspace query resolves sibling `use ./errors.AppError;`, struct `{ field: u32 }`, and `@from Io`:
    var svc_doc = try runCliCaptured(
        allocator,
        io,
        &.{ "doc", "--format=json", "service.decode_header" },
    );
    defer svc_doc.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), svc_doc.exit_code);
    var svc_json = try std.json.parseFromSlice(std.json.Value, allocator, svc_doc.stdout, .{});
    defer svc_json.deinit();
    const errs_arr = svc_json.value.object.get("errors").?.array.items;
    var saw_empty = false;
    var saw_bad_record_struct = false;
    var saw_io_not_found = false;
    for (errs_arr) |err_entry| {
        const v_name = err_entry.object.get("variant").?.string;
        if (std.mem.eql(u8, v_name, "Empty")) saw_empty = true;
        if (std.mem.eql(u8, v_name, "BadRecord")) {
            if (err_entry.object.get("payload")) |pay_val| {
                if (pay_val == .string and std.mem.indexOf(u8, pay_val.string, "field: u32") != null) {
                    saw_bad_record_struct = true;
                }
            }
        }
        if (std.mem.eql(u8, v_name, "Io.NotFound")) saw_io_not_found = true;
    }
    try std.testing.expect(saw_empty and saw_bad_record_struct and saw_io_not_found);

    // [2] `extern "C"` and erroring functions must NOT claim bogus `✓ @no_alloc` / `✓ @no_panic` / `✓ @no_block`:
    for ([_][]const u8{ "ffi_and_broken.ext_c_step", "ffi_and_broken.broken_compute" }) |unverified_sym| {
        var pretty_cap = try runCliCaptured(allocator, io, &.{ "doc", unverified_sym });
        defer pretty_cap.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), pretty_cap.exit_code);
        try std.testing.expect(std.mem.indexOf(u8, pretty_cap.stdout, "✓ @no_alloc") == null);
        try std.testing.expect(std.mem.indexOf(u8, pretty_cap.stdout, "✓ @no_panic") == null);
        try std.testing.expect(std.mem.indexOf(u8, pretty_cap.stdout, "✓ @no_block") == null);

        var json_cap = try runCliCaptured(
            allocator,
            io,
            &.{ "doc", "--format=json", unverified_sym },
        );
        defer json_cap.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), json_cap.exit_code);
        var parsed_unv = try std.json.parseFromSlice(std.json.Value, allocator, json_cap.stdout, .{});
        defer parsed_unv.deinit();
        const contracts = parsed_unv.value.object.get("contracts").?.object;
        try std.testing.expect(!contracts.get("no_alloc").?.bool);
        try std.testing.expect(!contracts.get("no_panic").?.bool);
        try std.testing.expect(!contracts.get("no_block").?.bool);
    }
}

test "test_phase114d_dotted_doc_query_parity_and_markdown_alloc_borrows_contracts" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] Dotted `cx.path.Path.write_atomic` === slash+dot `cx/path.Path.write_atomic` across `pretty` and `json`:
    var slash_pretty = try runCliCaptured(allocator, io, &.{ "doc", "cx/path.Path.write_atomic" });
    defer slash_pretty.deinit(allocator);
    var dot_pretty = try runCliCaptured(allocator, io, &.{ "doc", "cx.path.Path.write_atomic" });
    defer dot_pretty.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), slash_pretty.exit_code);
    try std.testing.expectEqual(@as(u8, 0), dot_pretty.exit_code);
    try std.testing.expectEqualStrings(slash_pretty.stdout, dot_pretty.stdout);

    var slash_json = try runCliCaptured(
        allocator,
        io,
        &.{ "doc", "--format=json", "cx/path.Path.write_atomic" },
    );
    defer slash_json.deinit(allocator);
    var dot_json = try runCliCaptured(
        allocator,
        io,
        &.{ "doc", "--format=json", "cx.path.Path.write_atomic" },
    );
    defer dot_json.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), slash_json.exit_code);
    try std.testing.expectEqual(@as(u8, 0), dot_json.exit_code);
    try std.testing.expectEqualStrings(slash_json.stdout, dot_json.stdout);

    // [2] `--format=md` preserves `alloc` capability and `borrows: param #0` parity:
    const tmp_root = "build/tmp_phase114d_md_parity";
    const ws_dir = tmp_root ++ "/md_ws";
    std.Io.Dir.cwd().deleteTree(io, tmp_root) catch {};
    try std.Io.Dir.cwd().createDirPath(io, tmp_root);
    defer std.Io.Dir.cwd().deleteTree(io, tmp_root) catch {};

    var init_cap = try runCliCaptured(allocator, io, &.{ "init", ws_dir });
    defer init_cap.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), init_cap.exit_code);

    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = ws_dir ++ "/src/view_alloc.cx",
        .data =
        \\/# Markdown Borrow & Allocation Contract Parity Fixture
        \\/#
        \\/# Exercises return-borrow provenance (`borrows: param #0`) and heap `alloc` in `--format=md`.
        \\
        \\use cx/str.String;
        \\
        \\/| Returns `payload` as a zero-allocation borrowed subslice.
        \\@no_alloc @no_panic
        \\pub fn project_view(payload: &[u8], /): &[u8] => payload;
        \\
        \\/| Allocates a bracketed `String` around `label`.
        \\pub fn build_label(label: str, /): String => String.fmt(f"[{label}]");
        ++ "\n",
    });

    const saved_cwd = try std.process.currentPathAlloc(io, allocator);
    defer allocator.free(saved_cwd);
    try std.process.setCurrentPath(io, ws_dir);
    defer std.process.setCurrentPath(io, saved_cwd) catch unreachable;

    var borrow_md = try runCliCaptured(
        allocator,
        io,
        &.{ "doc", "--format=md", "view_alloc.project_view" },
    );
    defer borrow_md.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), borrow_md.exit_code);
    try std.testing.expect(std.mem.indexOf(u8, borrow_md.stdout, "borrows: param #0") != null);

    var alloc_md = try runCliCaptured(
        allocator,
        io,
        &.{ "doc", "--format=md", "view_alloc.build_label" },
    );
    defer alloc_md.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), alloc_md.exit_code);
    try std.testing.expect(std.mem.indexOf(u8, alloc_md.stdout, "alloc") != null);
}

test "test_phase114d_surgical_fix_code_preserves_unrequested_w0202_and_max_errors_defaults" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    try std.testing.expect(!corex.diagnostic.isForbiddenLintSelector(""));
    try std.testing.expect(corex.diagnostic.isForbiddenLintSelector("style"));
    try std.testing.expect(corex.diagnostic.isForbiddenLintSelector("all"));
    try std.testing.expect(corex.diagnostic.isForbiddenLintSelector("*"));
    try std.testing.expect(!corex.diagnostic.isForbiddenLintSelector("W0405"));
    try std.testing.expect(!corex.diagnostic.isForbiddenLintSelector("unused-mut-binding"));

    const tmp_root = "build/tmp_phase114d_surgical_and_maxerr";
    std.Io.Dir.cwd().deleteTree(io, tmp_root) catch {};
    try std.Io.Dir.cwd().createDirPath(io, tmp_root);
    defer std.Io.Dir.cwd().deleteTree(io, tmp_root) catch {};

    // [1] Surgical `--fix-code=W0405` rewrites `var` -> `let` while leaving `W0202` `use cx/path.{Path};` untouched:
    const surgical_path = tmp_root ++ "/surgical_w0405.cx";
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = surgical_path,
        .data =
        \\/# Surgical `--fix-code=W0405` Isolation Fixture
        \\/#
        \\/# Pairs an unrequested `W0202` 1-item braced `use` with a targeted `W0405` `var` binding.
        \\
        \\use cx/path.{Path};
        \\
        \\/| Returns the byte length of `target`.
        \\@must_use
        \\pub fn measure_path(target: Path, /): usize {
        \\    var byte_len = (target.as_str() orelse "").len();
        \\    return byte_len;
        \\}
        ++ "\n",
    });

    var blanket_fc = try runCliCaptured(
        allocator,
        io,
        &.{ "check", "--format=ndjson", "--fix-code=all", surgical_path },
    );
    defer blanket_fc.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 1), blanket_fc.exit_code);

    var fix_cap = try runCliCaptured(
        allocator,
        io,
        &.{ "check", "--format=ndjson", "--fix-code=W0405", surgical_path },
    );
    defer fix_cap.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), fix_cap.exit_code);
    try std.testing.expectEqual(@as(usize, 0), fix_cap.stderr.len);
    _ = try expectValidNdjsonLines(allocator, fix_cap.stdout);

    const disk_after = try std.Io.Dir.cwd().readFileAlloc(
        io,
        surgical_path,
        allocator,
        .limited(64 * 1024),
    );
    defer allocator.free(disk_after);
    try std.testing.expect(std.mem.indexOf(u8, disk_after, "let byte_len =") != null);
    try std.testing.expect(std.mem.indexOf(u8, disk_after, "use cx/path.{Path};") != null);

    // [2] Default `--max-errors` (`20` on `ndjson` vs. `100` on `pretty`) and `--max-errors=0` unbounded (`105`):
    const err105_path = tmp_root ++ "/hundred_five_errors.cx";
    {
        var src_buf: std.ArrayListUnmanaged(u8) = .empty;
        defer src_buf.deinit(allocator);
        try src_buf.appendSlice(
            allocator,
            "/# 105-Error Default Max-Errors Fixture\n/#\n/# Verifies 20 (ndjson), 100 (pretty), and 0 (unbounded).\n\n" ++
                "/| Triggers 105 unresolved identifier errors.\npub fn trigger_all(): i32 {\n",
        );
        var idx: usize = 1;
        while (idx <= 105) : (idx += 1) {
            const stmt = try std.fmt.allocPrint(
                allocator,
                "    let val_{d:0>3} = missing_ident_{d:0>3};\n    _ = val_{d:0>3};\n",
                .{ idx, idx, idx },
            );
            defer allocator.free(stmt);
            try src_buf.appendSlice(allocator, stmt);
        }
        try src_buf.appendSlice(allocator, "    return 0_i32;\n}\n");
        try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = err105_path, .data = src_buf.items });
    }

    var ndjson_def = try runCliCaptured(
        allocator,
        io,
        &.{ "check", "--internal-core", "--format=ndjson", err105_path },
    );
    defer ndjson_def.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 1), ndjson_def.exit_code);
    try std.testing.expectEqual(@as(usize, 0), ndjson_def.stderr.len);
    try std.testing.expectEqual(@as(usize, 22), try expectValidNdjsonLines(allocator, ndjson_def.stdout));
    try std.testing.expect(std.mem.indexOf(u8, ndjson_def.stdout, "\"errors\":20") != null);
    try std.testing.expect(std.mem.indexOf(u8, ndjson_def.stdout, "\"truncated\":85") != null);

    var pretty_def = try runCliCaptured(
        allocator,
        io,
        &.{ "check", "--internal-core", err105_path },
    );
    defer pretty_def.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 1), pretty_def.exit_code);
    try std.testing.expect(
        std.mem.indexOf(
            u8,
            pretty_def.stderr,
            "5 additional error(s) suppressed; maximum error limit reached",
        ) != null,
    );

    var ndjson_unbounded = try runCliCaptured(
        allocator,
        io,
        &.{ "check", "--internal-core", "--format=ndjson", "--max-errors=0", err105_path },
    );
    defer ndjson_unbounded.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 1), ndjson_unbounded.exit_code);
    try std.testing.expectEqual(@as(usize, 0), ndjson_unbounded.stderr.len);
    try std.testing.expectEqual(@as(usize, 107), try expectValidNdjsonLines(allocator, ndjson_unbounded.stdout));
    try std.testing.expect(std.mem.indexOf(u8, ndjson_unbounded.stdout, "\"errors\":105") != null);
    try std.testing.expect(std.mem.indexOf(u8, ndjson_unbounded.stdout, "\"truncated\":0") != null);
}

test "test_phase114d_upgrade_check_ndjson_pending_report_and_prelude_assert_panic_attribution" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const tmp_root = "build/tmp_phase114d_upg_and_prelude_panic";
    std.Io.Dir.cwd().deleteTree(io, tmp_root) catch {};
    try std.Io.Dir.cwd().createDirPath(io, tmp_root);
    defer std.Io.Dir.cwd().deleteTree(io, tmp_root) catch {};

    // [1] `corex upgrade --check --format=ndjson` reports pending files without modifying disk:
    const pending_upg_path = tmp_root ++ "/pending_arrow.cx";
    const pending_upg_orig =
        "/# Pending Upgrade Check Fixture\n" ++
        "/#\n" ++
        "/# Verifies `corex upgrade --check --format=ndjson` reports pending `UR-29-00` files.\n\n" ++
        "/| Legacy thin-arrow return syntax.\n" ++
        "pub fn legacy_double(val: i32) -> i32 {\n" ++
        "    return val + val;\n" ++
        "}\n";
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = pending_upg_path, .data = pending_upg_orig });

    var upg_chk = try runCliCaptured(
        allocator,
        io,
        &.{ "upgrade", "--internal-core", "--check", "--format=ndjson", pending_upg_path },
    );
    defer upg_chk.deinit(allocator);
    try std.testing.expect(upg_chk.exit_code != 0);
    try std.testing.expectEqual(@as(usize, 0), upg_chk.stderr.len);
    const upg_lines = try expectValidNdjsonLines(allocator, upg_chk.stdout);
    try std.testing.expect(upg_lines >= 3);
    try std.testing.expect(std.mem.indexOf(u8, upg_chk.stdout, "\"k\":\"diag\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, upg_chk.stdout, "UR-29-00") != null);

    const disk_unchanged = try std.Io.Dir.cwd().readFileAlloc(
        io,
        pending_upg_path,
        allocator,
        .limited(16 * 1024),
    );
    defer allocator.free(disk_unchanged);
    try std.testing.expectEqualStrings(pending_upg_orig, disk_unchanged);

    // [2] Prelude `assert(false, "boom")` and `panic("kaboom")` attribute exact test item (never `items[0]`):
    const assert_test_path = tmp_root ++ "/prelude_assert_attribution.cx";
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = assert_test_path,
        .data =
        \\/# Prelude `assert` & `panic` NDJSON Attribution Fixture
        \\/#
        \\/# Places a passing test at `items[0]` ahead of failing prelude `assert` / `panic` / fuzz tests.
        \\
        \\test "alpha_first_item_passes" {
        \\    assert(2_i32 + 2_i32 == 4_i32);
        \\}
        \\
        \\test "beta_second_item_prelude_assert" {
        \\    assert(false, "boom");
        \\}
        \\
        \\test "gamma_third_item_prelude_panic" {
        \\    panic("kaboom");
        \\}
        \\
        \\test "delta_fuzz_item_prelude_assert" (data: &[u8]) {
        \\    if data.len() == 1_usize and data[0_usize] == 0x7E_u8 {
        \\        assert(false, "fuzz-boom");
        \\    }
        \\}
        ++ "\n",
    });

    // Run `alpha` (`items[0]`) + `beta` (`items[1]`, `assert(false, "boom")` on line 10):
    const two_item_assert_path = tmp_root ++ "/prelude_two_item_assert.cx";
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = two_item_assert_path,
        .data =
        \\/# Two-Item Prelude `assert` Attribution Fixture
        \\/#
        \\/# Verifies `items[0]` passes while `items[1]` (`beta_second_item_prelude_assert`) is attributed.
        \\
        \\test "alpha_first_item_passes" {
        \\    assert(1_i32 + 1_i32 == 2_i32);
        \\}
        \\
        \\test "beta_second_item_prelude_assert" {
        \\    assert(false, "boom");
        \\}
        ++ "\n",
    });
    {
        var assert_cap = try runCliCaptured(
            allocator,
            io,
            &.{ "test", "--format=ndjson", two_item_assert_path },
        );
        defer assert_cap.deinit(allocator);
        try std.testing.expect(assert_cap.exit_code != 0);
        try std.testing.expectEqual(@as(usize, 0), assert_cap.stderr.len);

        var saw_beta_fail = false;
        var lines_it = std.mem.splitScalar(u8, assert_cap.stdout, '\n');
        while (lines_it.next()) |line_s| {
            if (line_s.len == 0) continue;
            var parsed_ev = try std.json.parseFromSlice(std.json.Value, allocator, line_s, .{});
            defer parsed_ev.deinit();
            const obj = parsed_ev.value.object;
            if (!std.mem.eql(u8, obj.get("k").?.string, "test_fail")) continue;
            try std.testing.expectEqualStrings("beta_second_item_prelude_assert", obj.get("test").?.string);
            try std.testing.expect(
                std.mem.endsWith(u8, obj.get("file").?.string, "prelude_two_item_assert.cx"),
            );
            try std.testing.expectEqual(@as(i64, 10), obj.get("span").?.array.items[2].integer);
            try std.testing.expectEqualStrings("assertion failed: boom", obj.get("msg").?.string);
            saw_beta_fail = true;
        }
        try std.testing.expect(saw_beta_fail);
    }

    // Run `--filter=gamma_third_item_prelude_panic` (`panic("kaboom")` on line 14):
    {
        var panic_cap = try runCliCaptured(
            allocator,
            io,
            &.{
                "test",
                "--format=ndjson",
                "--filter=gamma_third_item_prelude_panic",
                assert_test_path,
            },
        );
        defer panic_cap.deinit(allocator);
        try std.testing.expect(panic_cap.exit_code != 0);
        try std.testing.expectEqual(@as(usize, 0), panic_cap.stderr.len);

        var saw_gamma_fail = false;
        var lines_it = std.mem.splitScalar(u8, panic_cap.stdout, '\n');
        while (lines_it.next()) |line_s| {
            if (line_s.len == 0) continue;
            var parsed_ev = try std.json.parseFromSlice(std.json.Value, allocator, line_s, .{});
            defer parsed_ev.deinit();
            const obj = parsed_ev.value.object;
            if (!std.mem.eql(u8, obj.get("k").?.string, "test_fail")) continue;
            try std.testing.expectEqualStrings("gamma_third_item_prelude_panic", obj.get("test").?.string);
            try std.testing.expect(
                std.mem.endsWith(u8, obj.get("file").?.string, "prelude_assert_attribution.cx"),
            );
            try std.testing.expectEqual(@as(i64, 14), obj.get("span").?.array.items[2].integer);
            try std.testing.expectEqualStrings("kaboom", obj.get("msg").?.string);
            saw_gamma_fail = true;
        }
        try std.testing.expect(saw_gamma_fail);
    }

    // Run `--fuzz-input=0x7e --filter=delta_fuzz_item_prelude_assert` (`assert(false, "fuzz-boom")` -> `fuzz_fail`):
    {
        var fuzz_cap = try runCliCaptured(
            allocator,
            io,
            &.{
                "test",
                "--format=ndjson",
                "--fuzz-input=0x7e",
                "--filter=delta_fuzz_item_prelude_assert",
                assert_test_path,
            },
        );
        defer fuzz_cap.deinit(allocator);
        try std.testing.expect(fuzz_cap.exit_code != 0);
        try std.testing.expectEqual(@as(usize, 0), fuzz_cap.stderr.len);

        var saw_delta_fuzz_fail = false;
        var lines_it = std.mem.splitScalar(u8, fuzz_cap.stdout, '\n');
        while (lines_it.next()) |line_s| {
            if (line_s.len == 0) continue;
            var parsed_ev = try std.json.parseFromSlice(std.json.Value, allocator, line_s, .{});
            defer parsed_ev.deinit();
            const obj = parsed_ev.value.object;
            if (!std.mem.eql(u8, obj.get("k").?.string, "fuzz_fail")) continue;
            try std.testing.expectEqualStrings("delta_fuzz_item_prelude_assert", obj.get("test").?.string);
            try std.testing.expectEqualStrings("7e", obj.get("input_hex").?.string);
            try std.testing.expectEqual(@as(i64, 19), obj.get("span").?.array.items[2].integer);
            try std.testing.expectEqualStrings("assertion failed: fuzz-boom", obj.get("msg").?.string);
            saw_delta_fuzz_fail = true;
        }
        try std.testing.expect(saw_delta_fuzz_fail);
    }
    std.Io.Dir.cwd().deleteTree(io, SHARED_HERMETIC_COREX_HOME) catch {};
}
