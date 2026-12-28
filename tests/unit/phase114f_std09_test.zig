//! Phase 11.4f (`STD-09`) Unified `Path`/`PathBuf`, Russ Cox Glob/Walk/`TempDir` & `PURE` Batteries Suite
//!
//! Exercises all four mandatory `STD-09` §4 verification gates plus Stage-0 compiler bug regressions:
//! - Gate 1: Sealed `/` & `/=` path-join seam, `@constructor Path`, negative `compile_fail` matrix
//!   (`E0405`, `E0305`, `E0401`, `E0403`, `@linear` `E0304`), `MachineApplicable` quick-fix convergence
//!   to `0` errors and `0` warnings, `CondRefLoanSpec` `join_bb` borrow hoisting, `W0404` import tracking,
//!   and `E0420` field-projection `"own "` insertion span accuracy,
//! - Gate 2: 4-tier `--diff-backends` (`Pre-Opt MirVm`, `Post-Opt MirVm`, `--ofmt=c`, `LLVM`) across
//!   `--dev` and `--release` for `cx/path` (`16 B` `Path`, `24 B` SSO `PathBuf`, `64 B` `CompiledGlob`,
//!   `<= 1`-alloc chained `/`, all `17` cross-OS join cases, `CWE-22` `join_beneath`, Russ Cox glob) and
//!   `PURE` batteries (`cx/diff`, `cx/encoding`, `cx/uri`, `cx/str`, `cx/col`),
//! - Gate 3: 4-tier `--diff-backends` filesystem (`TempDir`, `TempFile`, `walk`, `glob`, `remove_tree`
//!   symlink/junction safety, `BatBadBut` & `ErrDot` `Path.which`) and hermetic `--sim --seed` replay,
//! - Gate 4: `< 10 KB` (`< 10,240 B`) freestanding `wasm32-unknown-freestanding` zero-import `.wasm`
//!   tree-shaking, `EffectCapabilityMask == 0x0000` (`PURE`), and `corex doc` + `--llm-guide` parity.
//!
//! All temporary directories live under `.zig-cache/phase114f_tmp_*` and clean up deterministically.

const std = @import("std");
const builtin = @import("builtin");
const corex = @import("corex");

const CompilerDb = corex.CompilerDb;
const DiagnosticCode = corex.DiagnosticCode;
const DiagnosticSink = corex.DiagnosticSink;
const EffectCapabilityMask = corex.mir_sast.EffectCapabilityMask;
const FileId = corex.FileId;
const TargetSpec = corex.TargetSpec;
const TransactionalPatcher = corex.TransactionalPatcher;
const VfsSourceMap = corex.VfsSourceMap;
const lsp_server = corex.lsp_server;
const router = corex.router;
const style = corex.style;

// ---------------------------------------- TYPES ----------------------------------------

/// Mounted `FileId` handles for all canonical `STD_CORE_CANONICAL_MODULES` (`core/` + `stdlib/cx/`).
const MountedStdBundle = struct {
    /// Fixed storage for every canonical `core/` and `stdlib/cx/` `FileId`.
    storage: [STD_CORE_MODULES.len]FileId = undefined,
    /// Active mounted module count.
    count: usize = 0,

    /// Returns the active slice of mounted `FileId`s for `extra_file_ids`.
    fn asSlice(self: *const MountedStdBundle) []const FileId {
        return self.storage[0..self.count];
    }
};

/// Table-driven negative `compile_fail` test case pairing a `.cx` snippet with its expected diagnostic.
const CompileFailCase = struct {
    /// Descriptive case identifier printed on assertion failure.
    label: []const u8,
    /// Complete `.cx` module expected to fail type-checking, HIR lowering, or SAST verification.
    source: []const u8,
    /// Expected primary `DiagnosticCode` emitted by the compiler pipeline.
    expected_code: DiagnosticCode,
};

/// Table-driven `MachineApplicable` quick-fix case verifying patch convergence to `0` diagnostics.
const QuickFixConvergenceCase = struct {
    /// Descriptive case identifier printed on assertion failure.
    label: []const u8,
    /// Broken `.cx` module expected to emit `expected_code` with a `MachineApplicable` `SuggestedFix`.
    broken_source: []const u8,
    /// Expected primary `DiagnosticCode` carrying the `MachineApplicable` suggestion.
    expected_code: DiagnosticCode,
    /// Substring required inside the patched `.cx` buffer after `TransactionalPatcher.apply`.
    expected_patched_substr: []const u8,
};

/// Captured exit status, `stdout` bytes, and `stderr` bytes from an in-process `router.runCli` call.
const CliCapture = struct {
    /// Process exit code returned by `router.runCli` (`0` = success).
    exit_code: u8,
    /// Owned UTF-8 `stdout` buffer.
    stdout: []u8,
    /// Owned UTF-8 `stderr` buffer.
    stderr: []u8,

    /// Releases captured `stdout` and `stderr` buffers back to `allocator`.
    fn deinit(self: *CliCapture, allocator: std.mem.Allocator) void {
        allocator.free(self.stdout);
        allocator.free(self.stderr);
        self.* = undefined;
    }
};

/// Captured exit status and outbound JSON-RPC frame payloads from an `LspSession` turn.
const LspTranscriptOutcome = struct {
    /// Process exit status returned by `LspSession.feedStream`.
    exit_code: u8,
    /// Owned raw wire bytes written by the server.
    raw_wire: []u8,
    /// Owned array of slices into `raw_wire` representing each outbound JSON frame body.
    frames: [][]const u8,

    /// Releases `frames` and `raw_wire` buffers back to `allocator`.
    fn deinit(self: *LspTranscriptOutcome, allocator: std.mem.Allocator) void {
        allocator.free(self.frames);
        allocator.free(self.raw_wire);
        self.* = undefined;
    }
};

/// Zero-based `(line, character)` LSP cursor coordinate resolved from fixture source bytes.
const LspLineCol = struct {
    /// Zero-based line number.
    line: u32,
    /// Zero-based ASCII/UTF-16 column offset within `line`.
    character: u32,
};

// --------------------------------------- CONSTS ----------------------------------------

/// Canonical Stage-1 `core/` and `stdlib/cx/` module path table.
const STD_CORE_MODULES = corex.query_db.STD_CORE_CANONICAL_MODULES;

/// Number of `core/` kernel files at the prefix of `STD_CORE_MODULES`.
const CORE_MODULE_COUNT: usize = 14;

/// Monotonic atomic counter guaranteeing collision-free `.zig-cache/phase114f_tmp_*` directories.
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

/// Mounts all canonical `core/` + `stdlib/cx/` files into `db` with `.std_core` privileges.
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
        if (db.getFilePackageId(def_id.fileId()) == .std_core) continue;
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

/// Asserts on `db` that `source_text` mounted at `app_fid` emits `expected_code`.
fn assertCompileFailCodeOnDb(
    allocator: std.mem.Allocator,
    db: *CompilerDb,
    vfs_map: *VfsSourceMap,
    app_fid: FileId,
    rel_path: []const u8,
    label: []const u8,
    source_text: []const u8,
    expected_code: DiagnosticCode,
) !void {
    try mountUserSourceIntoDb(db, vfs_map, app_fid, rel_path, source_text);

    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();
    try collectReachableAndActiveDiagnostics(allocator, db, app_fid, &.{}, &sink);
    if (!sinkHasCode(&sink, expected_code)) {
        std.debug.print("[{s}] expected {s}, observed:\n", .{ label, @tagName(expected_code) });
        dumpDiagnostics(label, &sink);
    }
    try std.testing.expect(sinkHasCode(&sink, expected_code));
}

/// Asserts on `db` that `source_text` mounted at `app_fid` has `0` errors and `0` warnings.
fn assertZeroErrorsAndZeroWarningsOnDb(
    allocator: std.mem.Allocator,
    db: *CompilerDb,
    vfs_map: *VfsSourceMap,
    app_fid: FileId,
    rel_path: []const u8,
    label: []const u8,
    source_text: []const u8,
) !void {
    try mountUserSourceIntoDb(db, vfs_map, app_fid, rel_path, source_text);

    const proj_sink = try db.projectFileDiagnostics(app_fid);
    if (proj_sink.countDiagnostics() != 0) {
        dumpDiagnostics(label, proj_sink);
    }
    try std.testing.expectEqual(@as(u32, 0), proj_sink.error_count);
    try std.testing.expectEqual(@as(usize, 0), proj_sink.countDiagnostics());

    var full_sink = DiagnosticSink.init(allocator);
    defer full_sink.deinit();
    try collectReachableAndActiveDiagnostics(allocator, db, app_fid, &.{}, &full_sink);
    if (full_sink.diagnostics.items.len != 0) {
        dumpDiagnostics(label, &full_sink);
    }
    try std.testing.expectEqual(@as(usize, 0), full_sink.diagnostics.items.len);
}

/// Verifies on `db` that `broken_source` emits `expected_code`, applies its `MachineApplicable` fix, and re-checks cleanly.
fn assertQuickFixConvergesOnDb(
    allocator: std.mem.Allocator,
    db: *CompilerDb,
    vfs_map: *VfsSourceMap,
    app_fid: FileId,
    rel_path: []const u8,
    spec: QuickFixConvergenceCase,
) ![]u8 {
    try mountUserSourceIntoDb(db, vfs_map, app_fid, rel_path, spec.broken_source);

    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();
    try collectReachableAndActiveDiagnostics(allocator, db, app_fid, &.{}, &sink);
    if (!sinkHasCode(&sink, spec.expected_code)) {
        dumpDiagnostics(spec.label, &sink);
    }
    try std.testing.expect(sinkHasCode(&sink, spec.expected_code));

    var maybe_patched: ?[]u8 = null;
    errdefer if (maybe_patched) |buf| allocator.free(buf);

    for (sink.diagnostics.items) |diag_item| {
        if (diag_item.code != spec.expected_code) continue;
        var has_machine_applicable = false;
        for (diag_item.suggestions) |fix_item| {
            if (fix_item.applicability == .machine_applicable and fix_item.edits.len > 0) {
                has_machine_applicable = true;
            }
        }
        try std.testing.expect(has_machine_applicable);
        const outcome = try TransactionalPatcher.apply(
            allocator,
            spec.broken_source,
            app_fid,
            diag_item.suggestions,
            &db.interner,
        );
        errdefer allocator.free(outcome.patched_source);
        try std.testing.expect(outcome.applied_count >= 1);
        maybe_patched = outcome.patched_source;
        break;
    }

    const patched_source = maybe_patched orelse return error.TestExpectedEqual;
    if (std.mem.indexOf(u8, patched_source, spec.expected_patched_substr) == null) {
        std.debug.print(
            "[{s}] expected patched substring `{s}`, got:\n{s}\n",
            .{ spec.label, spec.expected_patched_substr, patched_source },
        );
    }
    try std.testing.expect(std.mem.indexOf(u8, patched_source, spec.expected_patched_substr) != null);
    try assertZeroErrorsAndZeroWarningsOnDb(
        allocator,
        db,
        vfs_map,
        app_fid,
        rel_path,
        spec.label,
        patched_source,
    );
    return patched_source;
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
    try assertZeroErrorsAndZeroWarningsOnDb(
        allocator,
        &db,
        &vfs_map,
        app_fid,
        "src/main.cx",
        label,
        source_text,
    );

    // [1] 4-tier oracle (`Pre-Opt MirVm`, `Post-Opt MirVm`, `--ofmt=c --dev`, and `LLVM --release`):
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
        if (run_res.term != .exited or run_res.term.exited != 0) {
            std.debug.print(
                "[{s}] native bin `{s}` failed: term={any}\nstdout:\n{s}\nstderr:\n{s}\n",
                .{ label, bin_path, run_res.term, run_res.stdout, run_res.stderr },
            );
        }
        try std.testing.expect(run_res.term == .exited);
        try std.testing.expectEqual(@as(u8, 0), run_res.term.exited);
    }
}

/// Creates a fresh isolated `.zig-cache/phase114f_tmp_<label>_<seq>` directory on disk.
fn createIsolatedTmpDir(allocator: std.mem.Allocator, io: std.Io, label: []const u8) ![]u8 {
    const dir_path = try std.fmt.allocPrint(
        allocator,
        ".zig-cache/phase114f_tmp_{s}_{d}",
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

/// Populates an isolated `Environ.Map` rooted under `<scratch_dir>/home` so runs never touch host `$HOME`.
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
        try env_map.put("PATHEXT", ".COM;.EXE;.BAT;.CMD");
    }
    return env_map;
}

/// Executes `router.runCli` with `raw_args`, asserting zero banned colored emojis in `stdout` and `stderr`.
fn runCliCaptured(
    allocator: std.mem.Allocator,
    io: std.Io,
    env_map: *const std.process.Environ.Map,
    raw_args: []const []const u8,
) !CliCapture {
    var out_alloc = std.Io.Writer.Allocating.init(allocator);
    defer out_alloc.deinit();
    var err_alloc = std.Io.Writer.Allocating.init(allocator);
    defer err_alloc.deinit();

    const exit_code = try router.runCli(
        allocator,
        io,
        env_map,
        raw_args,
        &out_alloc.writer,
        &err_alloc.writer,
    );
    const stdout_copy = try allocator.dupe(u8, out_alloc.written());
    errdefer allocator.free(stdout_copy);
    const stderr_copy = try allocator.dupe(u8, err_alloc.written());
    errdefer allocator.free(stderr_copy);

    try std.testing.expect(!style.hasBannedEmoji(stdout_copy));
    try std.testing.expect(!style.hasBannedEmoji(stderr_copy));
    return .{
        .exit_code = exit_code,
        .stdout = stdout_copy,
        .stderr = stderr_copy,
    };
}

/// Creates a directory symlink (POSIX `ln -s`) or unprivileged NTFS directory junction (Windows `mklink /J`).
fn createDirLinkOrJunction(
    allocator: std.mem.Allocator,
    io: std.Io,
    target_rel_path: []const u8,
    link_rel_path: []const u8,
) !void {
    const abs_target = try std.Io.Dir.cwd().realPathFileAlloc(io, target_rel_path, allocator);
    defer allocator.free(abs_target);
    const abs_root = try std.Io.Dir.cwd().realPathFileAlloc(io, ".", allocator);
    defer allocator.free(abs_root);
    const abs_link = try std.fs.path.join(allocator, &.{ abs_root, link_rel_path });
    defer allocator.free(abs_link);

    if (builtin.os.tag == .windows) {
        const win_link = try allocator.dupe(u8, abs_link);
        defer allocator.free(win_link);
        std.mem.replaceScalar(u8, win_link, '/', '\\');

        const win_target = try allocator.dupe(u8, abs_target);
        defer allocator.free(win_target);
        std.mem.replaceScalar(u8, win_target, '/', '\\');

        const mklink_res = try std.process.run(allocator, io, .{
            .argv = &.{ "cmd.exe", "/c", "mklink", "/J", win_link, win_target },
        });
        defer allocator.free(mklink_res.stdout);
        defer allocator.free(mklink_res.stderr);
        if (mklink_res.term != .exited or mklink_res.term.exited != 0) {
            std.debug.print(
                "mklink /J failed: stdout={s} stderr={s}\n",
                .{ mklink_res.stdout, mklink_res.stderr },
            );
        }
        try std.testing.expect(mklink_res.term == .exited and mklink_res.term.exited == 0);
    } else {
        const ln_res = try std.process.run(allocator, io, .{
            .argv = &.{ "ln", "-s", abs_target, abs_link },
        });
        defer allocator.free(ln_res.stdout);
        defer allocator.free(ln_res.stderr);
        try std.testing.expect(ln_res.term == .exited and ln_res.term.exited == 0);
    }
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
            const byte_val = wasm_bytes[pos];
            pos += 1;
            sec_len |= (@as(usize, byte_val & 0x7F) << shift);
            if ((byte_val & 0x80) == 0) break;
            shift +|= 7;
        }
        if (sec_id == 2 and sec_len > 0 and pos < wasm_bytes.len and wasm_bytes[pos] != 0) {
            return true;
        }
        pos +|= sec_len;
    }
    return false;
}

/// Writes `raw_str` as a JSON string literal with standard escapes onto `writer`.
fn writeEscapedLspJsonString(writer: *std.Io.Writer, raw_str: []const u8) !void {
    try writer.writeByte('"');
    for (raw_str) |byte_val| {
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
    const header_str = try std.fmt.allocPrint(allocator, "Content-Length: {d}\r\n\r\n", .{json_body.len});
    defer allocator.free(header_str);
    try inbound_buf.appendSlice(allocator, header_str);
    try inbound_buf.appendSlice(allocator, json_body);
}

/// Appends a single-range `textDocument/didChange` notification frame onto `inbound_buf`.
fn appendLspDidChangeRangeFrame(
    allocator: std.mem.Allocator,
    inbound_buf: *std.ArrayListUnmanaged(u8),
    uri: []const u8,
    version: u32,
    start_pos: LspLineCol,
    end_pos: LspLineCol,
    new_text: []const u8,
) !void {
    var msg_alloc = std.Io.Writer.Allocating.init(allocator);
    defer msg_alloc.deinit();
    try msg_alloc.writer.writeAll(
        "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":",
    );
    try writeEscapedLspJsonString(&msg_alloc.writer, uri);
    try msg_alloc.writer.print(
        ",\"version\":{d}}},\"contentChanges\":[{{\"range\":{{\"start\":{{\"line\":{d},\"character\":{d}}}," ++
            "\"end\":{{\"line\":{d},\"character\":{d}}}}},\"text\":",
        .{ version, start_pos.line, start_pos.character, end_pos.line, end_pos.character },
    );
    try writeEscapedLspJsonString(&msg_alloc.writer, new_text);
    try msg_alloc.writer.writeAll("}]}}");
    try appendLspFrame(allocator, inbound_buf, msg_alloc.written());
}

/// Feeds `inbound_wire` through `session.feedStream` and extracts each framed JSON response body.
fn runLspTranscript(
    allocator: std.mem.Allocator,
    session: *lsp_server.LspSession,
    inbound_wire: []const u8,
) !LspTranscriptOutcome {
    var in_reader = std.Io.Reader.fixed(inbound_wire);
    var out_alloc = std.Io.Writer.Allocating.init(allocator);
    defer out_alloc.deinit();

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
fn findLspResponseFrameById(frames: []const []const u8, req_id: u32) ?[]const u8 {
    var needle_buf: [32]u8 = undefined;
    const needle = std.fmt.bufPrint(&needle_buf, "\"id\":{d},", .{req_id}) catch return null;
    var needle_end_buf: [32]u8 = undefined;
    const needle_end = std.fmt.bufPrint(&needle_end_buf, "\"id\":{d}}}", .{req_id}) catch return null;
    for (frames) |frame| {
        if (std.mem.indexOf(u8, frame, needle) != null or
            std.mem.indexOf(u8, frame, needle_end) != null)
        {
            return frame;
        }
    }
    return null;
}

/// Resolves `(line, character)` at `indexOf(source, needle).? + byte_delta` for LSP cursor queries.
fn locateLspLineCol(source: []const u8, needle: []const u8, byte_delta: usize) LspLineCol {
    const target_off = std.mem.indexOf(u8, source, needle).? + byte_delta;
    var line_num: u32 = 0;
    var col_num: u32 = 0;
    for (source[0..target_off]) |ch_byte| {
        if (ch_byte == '\n') {
            line_num += 1;
            col_num = 0;
        } else {
            col_num += 1;
        }
    }
    return .{ .line = line_num, .character = col_num };
}

/// Looks up the decoded LSP semantic `tokenType` (`u32`) at `(pos.line, pos.character, expected_len)`.
fn findSemanticTokenTypeAt(
    sem_data: []const std.json.Value,
    pos: LspLineCol,
    expected_len: u32,
) ?u32 {
    var cur_line: u32 = 0;
    var cur_char: u32 = 0;
    var i: usize = 0;
    while (i + 4 < sem_data.len) : (i += 5) {
        const delta_line: u32 = @intCast(sem_data[i].integer);
        const delta_start: u32 = @intCast(sem_data[i + 1].integer);
        const tok_len: u32 = @intCast(sem_data[i + 2].integer);
        const tok_type: u32 = @intCast(sem_data[i + 3].integer);
        cur_line += delta_line;
        cur_char = if (delta_line == 0) cur_char + delta_start else delta_start;
        if (cur_line == pos.line and cur_char == pos.character and tok_len == expected_len) {
            return tok_type;
        }
    }
    return null;
}

// ---------------------------------------- TESTS ----------------------------------------

// ----------------- Gate 1: Seam & Regressions -----------------

test "test_phase114f_gate1_compile_fail_slash_seam_linear_leaks_and_quickfix_convergence" {
    comptime {
        std.debug.assert(@typeInfo(corex.TokenKind).@"enum".field_names.len == 123);
    }
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] `E0405` raw string / `String` / `&str` `/` rejections + `MachineApplicable` quick-fix convergence:
    const quickfix_cases = [_]QuickFixConvergenceCase{
        .{
            .label = "e0405_direct_Path_import",
            .expected_code = .e0405_distinct_type_mixing,
            .expected_patched_substr = "Path(\"src\") / \"main.cx\"",
            .broken_source =
            \\/# Direct `use cx/path.Path` `E0405` Quick-Fix Fixture
            \\/#
            \\/# Verifies `"src" / "main.cx"` rewrites to `Path("src") / "main.cx"` with zero warnings.
            \\
            \\use cx/path.Path;
            \\
            \\// ------------------------------------- PUBLIC API --------------------------------------
            \\/| Joins two path literals.
            \\pub fn join_direct(): usize {
            \\    let joined = "src" / "main.cx";
            \\    return joined.len();
            \\}
            ++ "\n",
        },
        .{
            .label = "e0405_module_path_import",
            .expected_code = .e0405_distinct_type_mixing,
            .expected_patched_substr = "path.Path(\"src\") / \"main.cx\"",
            .broken_source =
            \\/# Module-Qualified `use cx/path` `E0405` Quick-Fix Fixture
            \\/#
            \\/# Verifies `"src" / "main.cx"` rewrites to `path.Path("src") / "main.cx"` with zero warnings.
            \\
            \\use cx/path;
            \\
            \\// ------------------------------------- PUBLIC API --------------------------------------
            \\/| Joins two path literals via module namespace `path`.
            \\pub fn join_mod_qualified(): usize {
            \\    let joined = "src" / "main.cx";
            \\    return joined.len();
            \\}
            ++ "\n",
        },
        .{
            .label = "e0405_ambient_cx_prelude",
            .expected_code = .e0405_distinct_type_mixing,
            .expected_patched_substr = "cx.path.Path(\"src\") / \"main.cx\"",
            .broken_source =
            \\/# Ambient Prelude `cx.path.Path` `E0405` Quick-Fix Fixture
            \\/#
            \\/# Verifies `"src" / "main.cx"` rewrites to `cx.path.Path("src") / "main.cx"` without extra imports.
            \\
            \\// ------------------------------------- PUBLIC API --------------------------------------
            \\/| Joins two path literals via ambient `cx.path.Path`.
            \\pub fn join_prelude_qualified(): usize {
            \\    let joined = "src" / "main.cx";
            \\    return joined.len();
            \\}
            ++ "\n",
        },
        .{
            .label = "e0405_owned_String_lhs",
            .expected_code = .e0405_distinct_type_mixing,
            .expected_patched_substr = "Path(owned_string.as_str()) / \"main.cx\"",
            .broken_source =
            \\/# Owned `String` Left-Hand `/` `E0405` Quick-Fix Fixture
            \\/#
            \\/# Verifies `owned_string / "main.cx"` rewrites to `Path(owned_string.as_str()) / "main.cx"`.
            \\
            \\use cx/path.Path;
            \\use cx/str.String;
            \\
            \\// ------------------------------------- PUBLIC API --------------------------------------
            \\/| Joins an owned `String` prefix with `"main.cx"`.
            \\pub fn join_owned_string(): usize {
            \\    let owned_string = String.from_str("src");
            \\    let joined = owned_string / "main.cx";
            \\    return joined.len();
            \\}
            ++ "\n",
        },
        .{
            .label = "e0405_borrowed_ref_str_lhs",
            .expected_code = .e0405_distinct_type_mixing,
            .expected_patched_substr = "Path(s_ref.*) / \"main.cx\"",
            .broken_source =
            \\/# Borrowed `&str` Left-Hand `/` `E0405` Quick-Fix Fixture
            \\/#
            \\/# Verifies `s_ref / "main.cx"` rewrites to `Path(s_ref.*) / "main.cx"`.
            \\
            \\use cx/path.Path;
            \\
            \\// ------------------------------------- PUBLIC API --------------------------------------
            \\/| Joins a `&str` reference prefix with `"main.cx"`.
            \\pub fn join_str_ref(s_ref: &str, /): usize {
            \\    let joined = s_ref / "main.cx";
            \\    return joined.len();
            \\}
            ++ "\n",
        },
    };

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);

    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    db.setVfsSourceMap(&vfs_map);

    _ = try mountStdCoreAndCxIntoDb(allocator, io, &db, &vfs_map, 1);

    const probe_fid = FileId.fromInt(200);
    for (quickfix_cases) |qf_case| {
        const patched = try assertQuickFixConvergesOnDb(
            allocator,
            &db,
            &vfs_map,
            probe_fid,
            "src/probe.cx",
            qf_case,
        );
        allocator.free(patched);
    }

    // [2] Exhaustive negative `compile_fail` matrix (`E0305`, `E0401`, `E0403`, and `@linear` `E0304`):
    const neg_cases = [_]CompileFailCase{
        .{
            .label = "e0305_immutable_let_pathbuf_slash_eq",
            .expected_code = .e0305_exclusivity_violation,
            .source =
            \\use cx/path.PathBuf;
            \\pub fn bad_immut_push(): usize {
            \\    let buf = PathBuf.from("a");
            \\    buf /= "b";
            \\    return buf.len();
            \\}
            ++ "\n",
        },
        .{
            .label = "e0305_self_aliasing_pathbuf_slash_eq",
            .expected_code = .e0305_exclusivity_violation,
            .source =
            \\use cx/path.PathBuf;
            \\pub fn bad_self_alias_slash_eq(): usize {
            \\    var buf = PathBuf.from("a");
            \\    buf /= buf.as_path();
            \\    return buf.len();
            \\}
            ++ "\n",
        },
        .{
            .label = "e0305_live_as_path_loan_across_clear",
            .expected_code = .e0305_exclusivity_violation,
            .source =
            \\use cx/path.PathBuf;
            \\pub fn bad_clear_while_as_path_live(): usize {
            \\    var buf = PathBuf.from("alpha_beta_gamma_delta");
            \\    let view = buf.as_path();
            \\    buf.clear();
            \\    return view.len();
            \\}
            ++ "\n",
        },
        .{
            .label = "e0401_borrowed_path_slash_eq",
            .expected_code = .e0401_type_mismatch,
            .source =
            \\use cx/path.Path;
            \\pub fn bad_path_view_slash_eq(): usize {
            \\    var path_view = Path("a");
            \\    path_view /= "b";
            \\    return path_view.len();
            \\}
            ++ "\n",
        },
        .{
            .label = "e0401_str_slash_eq",
            .expected_code = .e0401_type_mismatch,
            .source =
            \\pub fn bad_str_slash_eq(): usize {
            \\    var str_val = "a";
            \\    str_val /= "b";
            \\    return str_val.len();
            \\}
            ++ "\n",
        },
        .{
            .label = "e0441_rvalue_packed_struct_field_slash",
            .expected_code = .e0441_unaligned_packed_field_borrow,
            .source =
            \\use cx/path.PathBuf;
            \\@repr(C, packed: 1)
            \\pub struct PackedPathBox {
            \\    pub pad_byte: u8,
            \\    pub buf: PathBuf,
            \\}
            \\fn make_packed(): PackedPathBox => PackedPathBox {
            \\    pad_byte: 1_u8,
            \\    buf: PathBuf.from("very_long_heap_allocated_packed_root_dir"),
            \\};
            \\pub fn bad_packed_rvalue_field_join(): usize {
            \\    let joined = make_packed().buf / "a.cx";
            \\    return joined.len();
            \\}
            ++ "\n",
        },
        .{
            .label = "e0401_path_slash_integer_rhs",
            .expected_code = .e0401_type_mismatch,
            .source =
            \\use cx/path.Path;
            \\pub fn bad_path_slash_int(): usize {
            \\    let joined = Path("a") / 42;
            \\    return joined.len();
            \\}
            ++ "\n",
        },
        .{
            .label = "e0403_static_dot_call_Path_Path",
            .expected_code = .e0403_unresolved_symbol,
            .source =
            \\use cx/path.Path;
            \\pub fn bad_static_constructor_dot_call(): usize {
            \\    let view = Path.Path("a");
            \\    return view.len();
            \\}
            ++ "\n",
        },
        .{
            .label = "e0304_linear_leak_TempDir",
            .expected_code = .e0304_resource_or_memory_leak,
            .source =
            \\use cx/fs.TempDir;
            \\pub fn leak_temp_dir(): i32 {
            \\    let tmp_dir = TempDir.create() catch return 1;
            \\    if tmp_dir.path().is_empty() {
            \\        return 2;
            \\    }
            \\    return 0;
            \\}
            ++ "\n",
        },
        .{
            .label = "e0304_linear_leak_TempFile",
            .expected_code = .e0304_resource_or_memory_leak,
            .source =
            \\use cx/fs.TempFile;
            \\pub fn leak_temp_file(): i32 {
            \\    let tmp_file = TempFile.create() catch return 1;
            \\    if tmp_file.path().is_empty() {
            \\        return 2;
            \\    }
            \\    return 0;
            \\}
            ++ "\n",
        },
        .{
            .label = "e0304_linear_leak_WalkIter",
            .expected_code = .e0304_resource_or_memory_leak,
            .source =
            \\use cx/fs;
            \\use cx/path.Path;
            \\pub fn leak_walk_iter(): i32 {
            \\    var walker: fs.WalkIter = Path(".").walk() catch return 1;
            \\    if (walker.next() catch .None) is .Some(_) {
            \\        return 2;
            \\    }
            \\    return 0;
            \\}
            ++ "\n",
        },
        .{
            .label = "e0304_linear_leak_GlobIter",
            .expected_code = .e0304_resource_or_memory_leak,
            .source =
            \\use cx/fs;
            \\use cx/path.Path;
            \\pub fn leak_glob_iter(): i32 {
            \\    var glob_it: fs.GlobIter = Path(".").glob("*.cx") catch return 1;
            \\    if (glob_it.next() catch .None) is .Some(_) {
            \\        return 2;
            \\    }
            \\    return 0;
            \\}
            ++ "\n",
        },
    };

    for (neg_cases) |neg_case| {
        try assertCompileFailCodeOnDb(
            allocator,
            &db,
            &vfs_map,
            probe_fid,
            "src/probe.cx",
            neg_case.label,
            neg_case.source,
            neg_case.expected_code,
        );
    }

    // [3] Slice A regression: `let ref_pb: &PathBuf = &buf; ref_pb /= "seg";` must emit strictly `1` `E0305`:
    {
        const shared_ref_slash_eq_src =
            \\use cx/path.PathBuf;
            \\pub fn bad_shared_ref_pathbuf_slash_eq(): usize {
            \\    let buf = PathBuf.from("root");
            \\    let ref_pb: &PathBuf = &buf;
            \\    ref_pb /= "seg";
            \\    return buf.len();
            \\}
        ++ "\n";
        try mountUserSourceIntoDb(&db, &vfs_map, probe_fid, "src/probe.cx", shared_ref_slash_eq_src);
        var ref_sink = DiagnosticSink.init(allocator);
        defer ref_sink.deinit();
        try collectReachableAndActiveDiagnostics(allocator, &db, probe_fid, &.{}, &ref_sink);
        var e0305_count: usize = 0;
        for (ref_sink.diagnostics.items) |diag_item| {
            if (diag_item.code == .e0305_exclusivity_violation) {
                e0305_count += 1;
            }
        }
        if (e0305_count != 1) {
            dumpDiagnostics("e0305_single_shared_ref_pathbuf_slash_eq", &ref_sink);
        }
        try std.testing.expectEqual(@as(usize, 1), e0305_count);
    }
}

test "test_phase114f_gate1_stage0_regressions_cond_ref_loan_w0404_and_e0420_span" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);

    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    db.setVfsSourceMap(&vfs_map);

    _ = try mountStdCoreAndCxIntoDb(allocator, io, &db, &vfs_map, 1);

    // [1] `CondRefLoanSpec` `join_bb` borrow hoisting + `W0404` import tracking across all 3 `Path` qualifiers:
    const exact_w0404_src =
        \\/# `W0404` Direct `@constructor Path` Import Usage Regression Fixture
        \\/#
        \\/# Verifies `use cx/path.Path;` followed by `Path("a") / "b"` emits zero `W0404` warnings.
        \\
        \\use cx/path.Path;
        \\
        \\// ---------------------------------------- MAIN -----------------------------------------
        \\pub fn main() {
        \\    let path = Path("a") / "b";
        \\    _ = path;
        \\}
    ++ "\n";
    const reg_fid = FileId.fromInt(200);
    try assertZeroErrorsAndZeroWarningsOnDb(
        allocator,
        &db,
        &vfs_map,
        reg_fid,
        "src/reg_probe.cx",
        "w0404_exact_constructor_import",
        exact_w0404_src,
    );

    const mod_qualified_w0404_src =
        \\/# `W0404` Module-Qualified `path.Path("a") / "b"` Regression Fixture
        \\/#
        \\/# Verifies `use cx/path;` followed by `path.Path("a") / "b"` emits zero `W0404` warnings.
        \\
        \\use cx/path;
        \\
        \\// ---------------------------------------- MAIN -----------------------------------------
        \\pub fn main(): i32 {
        \\    let joined = path.Path("a") / "b";
        \\    return if joined.as_path().name() == .Some("b") => 0 else 1;
        \\}
    ++ "\n";
    try assertZeroErrorsAndZeroWarningsOnDb(
        allocator,
        &db,
        &vfs_map,
        reg_fid,
        "src/reg_probe.cx",
        "w0404_mod_qualified_clean",
        mod_qualified_w0404_src,
    );

    const cond_ref_and_prelude_src =
        \\/# `CondRefLoanSpec` `join_bb` Borrow Hoisting & Prelude `cx.path.Path` 4-Tier Probe
        \\/#
        \\/# Verifies `opt_env orelse owned_env.as_str()` and `match opt_env { … }` pass `MirVerifier`
        \\/# `V1`–`V6` under `--sast-strict` and execute identically across all 4 backends.
        \\
        \\use cx/path;
        \\use cx/str.String;
        \\
        \\// -------------------------------------- INTERNALS --------------------------------------
        \\/| Evaluates conditional `str` borrows across both `orelse` and `match` join blocks.
        \\fn eval_cond_borrows(opt_env: str?, fallback_text: str, /): usize {
        \\    let owned_env = String.from_str(fallback_text);
        \\    let slice_orelse: str = opt_env orelse owned_env.as_str();
        \\    let slice_match: str = match opt_env {
        \\        .Some(found) where not found.is_empty() => found,
        \\        .Some(_) => owned_env.as_str(),
        \\        .None => owned_env.as_str(),
        \\    };
        \\    if slice_orelse != slice_match {
        \\        return 0_usize;
        \\    }
        \\    let mod_joined = path.Path(slice_orelse) / "corex";
        \\    let joined = cx.path.Path(slice_orelse) / "corex";
        \\    if mod_joined.as_path() != joined.as_path() or joined.as_path().name() != .Some("corex") {
        \\        return 0_usize;
        \\    }
        \\    return slice_orelse.len() +% slice_match.len();
        \\}
        \\
        \\// ---------------------------------------- MAIN -----------------------------------------
        \\pub fn main(): i32 {
        \\    if eval_cond_borrows(.Some("usr_bin"), "ignored_fallback") != 14_usize {
        \\        return 1;
        \\    }
        \\    if eval_cond_borrows(.None, "opt_toolchain") != 26_usize {
        \\        return 2;
        \\    }
        \\    return 0;
        \\}
    ++ "\n";
    try assertFourTierDevAndReleasePass(allocator, io, "cond_ref_loan_hoisting_4tier", cond_ref_and_prelude_src);

    // Mutating `owned_env.clear()` while `s` (`orelse`) or `s2` (`match`) is still live must fail with `E0305`:
    try assertCompileFailCodeOnDb(
        allocator,
        &db,
        &vfs_map,
        reg_fid,
        "src/reg_probe.cx",
        "e0305_cond_ref_orelse_live_loan_clear",
        \\use cx/str.String;
        \\pub fn bad_clear_during_orelse_loan(opt_env: str?, /): usize {
        \\    var owned_env = String.from_str("fallback");
        \\    let borrowed_str: str = opt_env orelse owned_env.as_str();
        \\    owned_env.clear();
        \\    return borrowed_str.len();
        \\}
    ++ "\n",
        .e0305_exclusivity_violation,
    );
    try assertCompileFailCodeOnDb(
        allocator,
        &db,
        &vfs_map,
        reg_fid,
        "src/reg_probe.cx",
        "e0305_cond_ref_match_live_loan_clear",
        \\use cx/str.String;
        \\pub fn bad_clear_during_match_loan(opt_env: str?, /): usize {
        \\    var owned_env = String.from_str("fallback");
        \\    let borrowed_str: str = match opt_env {
        \\        .Some(found) => found,
        \\        .None => owned_env.as_str(),
        \\    };
        \\    owned_env.clear();
        \\    return borrowed_str.len();
        \\}
    ++ "\n",
        .e0305_exclusivity_violation,
    );

    // [2] `E0420` field-projection quick-fix span regression (`own item.name`, never `itemown .name`):
    const e0420_patched = try assertQuickFixConvergesOnDb(
        allocator,
        &db,
        &vfs_map,
        reg_fid,
        "src/reg_probe.cx",
        .{
            .label = "e0420_field_projection_own_span",
            .expected_code = .e0420_missing_call_site_own,
            .expected_patched_substr = "consume_buf(own item.name)",
            .broken_source =
            \\/# `E0420` Field-Projection Call-Site `own` Span Regression Fixture
            \\/#
            \\/# Verifies `consume_buf(item.name)` inserts `"own "` at `item.name.start_byte` (`own item.name`).
            \\
            \\use cx/path.PathBuf;
            \\
            \\// ---------------------------------------- TYPES ----------------------------------------
            \\/| Holder struct carrying a non-`Copy` `PathBuf` field.
            \\pub struct ItemHolder {
            \\    /| Owned path field transferred at the call site.
            \\    pub name: PathBuf,
            \\}
            \\
            \\// -------------------------------------- INTERNALS --------------------------------------
            \\/| Consumes `target` by value and returns its length.
            \\fn consume_buf(target: own PathBuf, /): usize => target.len();
            \\
            \\// ------------------------------------- PUBLIC API --------------------------------------
            \\/| Passes `item.name` to an `own` parameter without `own` to trigger `E0420`.
            \\pub fn forward_holder_name(): usize {
            \\    let item = ItemHolder { name: PathBuf.from("corex") };
            \\    return consume_buf(item.name);
            \\}
            ++ "\n",
        },
    );
    defer allocator.free(e0420_patched);
    try std.testing.expect(std.mem.indexOf(u8, e0420_patched, "itemown .name") == null);
}

// -------------- Gate 2: 4-Tier Path & Batteries ---------------

test "test_phase114f_gate2_four_tier_cx_path_layouts_seam_alloc_join_and_russ_cox_glob" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] Run all inline `stdlib/cx/{path,fs,diff,encoding,uri}.cx` `test` blocks (including all 17 cross-OS
    // POSIX + Windows join cases, cross-OS `file://` codecs, and zero-leak tracking) via `corex test`:
    {
        const tmp_dir = try createIsolatedTmpDir(allocator, io, "stdlib_inline_4tier");
        defer cleanupIsolatedTmpDir(allocator, io, tmp_dir);
        var env_map = try initIsolatedEnvMap(allocator, io, tmp_dir);
        defer env_map.deinit();

        var cli_res = try runCliCaptured(
            allocator,
            io,
            &env_map,
            &.{
                "--color=never",
                "test",
                "--internal-core",
                "--format=ndjson",
                "stdlib/cx/path.cx",
                "stdlib/cx/fs.cx",
                "stdlib/cx/diff.cx",
                "stdlib/cx/encoding.cx",
                "stdlib/cx/uri.cx",
            },
        );
        defer cli_res.deinit(allocator);
        if (cli_res.exit_code != 0) {
            std.debug.print(
                "stdlib inline tests failed (rc={d}):\nstdout:\n{s}\nstderr:\n{s}\n",
                .{ cli_res.exit_code, cli_res.stdout, cli_res.stderr },
            );
        }
        try std.testing.expectEqual(@as(u8, 0), cli_res.exit_code);
        try std.testing.expect(std.mem.indexOf(u8, cli_res.stdout, "\"ok\":true") != null);
        try std.testing.expect(std.mem.indexOf(u8, cli_res.stdout, "\"failed\":0") != null);
    }

    // [2] Standalone 6-mode (`Pre-Opt MirVm`, `Post-Opt MirVm`, C99 dev/rel, LLVM dev/rel) `cx/path` prover:
    const path_gate_src =
        \\/# Gate 2 `cx/path` Layouts, `/` & `/=` Seam Allocations, `join_beneath`, and Russ Cox Glob Prover
        \\/#
        \\/# Asserts exact 64-bit struct/niche sizes, `<= 1` heap allocation on rvalue `/` chains, lvalue
        \\/# preservation, `f"…"` temporary lifetimes, `CWE-22` jail rejections, and linear-time globbing.
        \\
        \\use cx/mem.{
        \\    Arena,
        \\    disable_alloc_telemetry,
        \\    enable_alloc_telemetry,
        \\    reset_alloc_telemetry,
        \\    snapshot_alloc_telemetry,
        \\};
        \\use cx/path.{CompiledGlob, Path, PathBuf};
        \\use cx/str.String;
        \\use cx/uri.Uri;
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Holder record testing non-consuming `@field` path joins across concrete and generic receivers.
        \\struct RootCfg {
        \\    /| Heap-backed workspace root (`> 23 B`).
        \\    root: PathBuf,
        \\}
        \\
        \\// -------------------------------------- INTERNALS --------------------------------------
        \\/| Returns a 1-element array holding a `> 23 B` heap-backed `PathBuf` rvalue.
        \\fn make_paths(): [PathBuf; 1] => [PathBuf.from("very_long_heap_allocated_directory_root")];
        \\
        \\/| Returns a 1-element array holding a `> 23 B` heap-backed `String` rvalue.
        \\fn make_strings(): [String; 1] => [String.from_str("very_long_heap_allocated_leaf_module.cx")];
        \\
        \\/| Joins `"a.cx"` onto `@field(holder.*, "root")` without moving `holder.root`.
        \\fn join_field[T](holder: &T, /): PathBuf => @field(holder.*, "root") / "a.cx";
        \\
        \\/| Verifies `<= 23 B` SSO zero-alloc joins, `<= 1`-alloc rvalue chains, lvalues, and `f"…"` temporaries.
        \\fn is_seam_and_sso_alloc_ok(): bool {
        \\    enable_alloc_telemetry();
        \\    reset_alloc_telemetry();
        \\    let sso_buf: PathBuf = Path("a") / "b" / "c" / "d";
        \\    let sso_snap = snapshot_alloc_telemetry();
        \\
        \\    reset_alloc_telemetry();
        \\    let heap_chain: PathBuf = Path("alpha_segment") / "beta_segment" / "gamma" / "delta.cx";
        \\    let chain_snap = snapshot_alloc_telemetry();
        \\    disable_alloc_telemetry();
        \\
        \\    if sso_snap.cumulative_allocs != 0_u64 or sso_buf.len() != 7_usize {
        \\        return false;
        \\    }
        \\    if chain_snap.cumulative_allocs > 1_u64 or heap_chain.as_path().name() != .Some("delta.cx") {
        \\        return false;
        \\    }
        \\
        \\    // Lvalue `root` must remain unconsumed across `root / …` and parenthesized `(root) / …`:
        \\    let root = PathBuf.from("src");
        \\    let branch_a: PathBuf = root / "a";
        \\    let branch_b: PathBuf = root / "b";
        \\    let branch_c: PathBuf = (root) / "c";
        \\    if root.as_str() != .Some("src")
        \\        or branch_a.as_path().name() != .Some("a")
        \\        or branch_b.as_path().name() != .Some("b")
        \\        or branch_c.as_path().name() != .Some("c") {
        \\        return false;
        \\    }
        \\
        \\    // Temporary `f"…"` segment must stay live across `/` without UAF, and `/=` mutates in place:
        \\    var obj_path: PathBuf = Path("obj") / f"{42_u32:x}.o";
        \\    if obj_path.as_path().name() != .Some("2a.o") {
        \\        return false;
        \\    }
        \\    obj_path /= "sub.o";
        \\    if obj_path.as_path().name() != .Some("sub.o") {
        \\        return false;
        \\    }
        \\
        \\    // Cloned `PathBuf` `push` appends multi-component paths cleanly (`buf /= buf.as_path()` is `E0305`):
        \\    var self_buf = PathBuf.from("nested/leaf");
        \\    let self_snapshot = self_buf.clone();
        \\    self_buf.push(self_snapshot.as_path());
        \\    var comp_count = 0_usize;
        \\    var comps = self_buf.as_path().components();
        \\    while comps.next() is .Some(_) {
        \\        comp_count += 1_usize;
        \\    }
        \\    if comp_count != 4_usize {
        \\        return false;
        \\    }
        \\
        \\    // Slice A regressions: indexed rvalue container joins (`> 23 B` heap-backed) & `@field` non-moving joins:
        \\    let idx_lhs_join: PathBuf = make_paths()[0] / "main.cx";
        \\    let idx_rhs_join: PathBuf = Path("dir") / make_strings()[0];
        \\    if idx_lhs_join.as_path() != (Path("very_long_heap_allocated_directory_root") / "main.cx").as_path()
        \\        or idx_rhs_join.as_path() != (Path("dir") / "very_long_heap_allocated_leaf_module.cx").as_path() {
        \\        return false;
        \\    }
        \\    let cfg = RootCfg { root: PathBuf.from("very_long_heap_allocated_workspace_root") };
        \\    let direct_field: PathBuf = @field(cfg, "root") / "a.cx";
        \\    let generic_field: PathBuf = join_field(&cfg);
        \\    return cfg.root.as_str() == .Some("very_long_heap_allocated_workspace_root")
        \\        and direct_field.as_path() == generic_field.as_path()
        \\        and direct_field.as_path().name() == .Some("a.cx");
        \\}
        \\
        \\/| Verifies `CWE-22` `join_beneath` rejections and lexical dissection (`name`, `stem`, `suffixes`, `relative_to`).
        \\fn is_join_beneath_and_dissection_ok(): bool {
        \\    let jail = Path("workspace/jail");
        \\    if jail.join_beneath("sub/../ok/mod.cx") is .None {
        \\        return false;
        \\    }
        \\    let attacks: [str; 14] = [
        \\        "..",
        \\        "a/../../escape.cx",
        \\        "/etc/passwd",
        \\        "\\win\\system.ini",
        \\        "C:foo.cx",
        \\        "file.txt:$DATA",
        \\        "trailing.",
        \\        "trailing ",
        \\        "CON.txt",
        \\        "COM1",
        \\        "sub/COM1.log",
        \\        "COM\u{00B9}",
        \\        "COM\u{00B2}.txt",
        \\        "LPT\u{00B3}",
        \\    ];
        \\    for bad_sub in attacks {
        \\        if jail.join_beneath(bad_sub) is .Some(_) {
        \\            return false;
        \\        }
        \\    }
        \\    if jail.join_beneath(Path(b"nul\x00byte.cx")) is .Some(_) {
        \\        return false;
        \\    }
        \\
        \\    // Lexical dissection:
        \\    let tar_path = Path("pkg/archive.tar.zst");
        \\    if tar_path.name() != .Some("archive.tar.zst")
        \\        or tar_path.stem() != .Some("archive.tar")
        \\        or tar_path.stem_prefix() != .Some("archive")
        \\        or tar_path.suffix() != ".zst" {
        \\        return false;
        \\    }
        \\    var sufs = tar_path.suffixes();
        \\    if sufs.next() != .Some(".tar") or sufs.next() != .Some(".zst") or sufs.next() is .Some(_) {
        \\        return false;
        \\    }
        \\    if Path("sast.cx").with_suffix(".o").as_str() != .Some("sast.o") {
        \\        return false;
        \\    }
        \\    if Path("sast.cx").with_suffix("o").as_str() != .Some("sast.o") {
        \\        return false;
        \\    }
        \\    if Path("corex.lock").with_added_suffix(".tmp").as_str() != .Some("corex.lock.tmp") {
        \\        return false;
        \\    }
        \\
        \\    var anc_count = 0_usize;
        \\    var ancs = (Path("a") / "b" / "c").as_path().ancestors();
        \\    while ancs.next() is .Some(_) {
        \\        anc_count += 1_usize;
        \\    }
        \\    if anc_count != 4_usize {
        \\        return false;
        \\    }
        \\
        \\    let target_rel: PathBuf = Path("compiler") / "mir" / "sast.cx";
        \\    let base_sub: PathBuf = Path("compiler") / "mir";
        \\    let base_sib: PathBuf = Path("compiler") / "hir" / "lower";
        \\    if (target_rel.as_path().relative_to(base_sub.as_path(), walk_up: false) orelse PathBuf.new()).as_str()
        \\        != .Some("sast.cx") {
        \\        return false;
        \\    }
        \\    if target_rel.as_path().relative_to(base_sib.as_path(), walk_up: false) is .Some(_) {
        \\        return false;
        \\    }
        \\    let walked_up: PathBuf = target_rel
        \\        .as_path()
        \\        .relative_to(base_sib.as_path(), walk_up: true)
        \\        orelse return false;
        \\    if walked_up.as_path().name() != .Some("sast.cx") {
        \\        return false;
        \\    }
        \\
        \\    // Slice B regressions: `Path("")` / `Path("../a")` vs `Path(".")`, `dir/C:file.txt`, & `C:\foo/bar` `/=`:
        \\    if Path("").is_relative_to(Path("."))
        \\        or Path("../a").is_relative_to(Path("."))
        \\        or Path("").relative_to(Path(".")) is .Some(_)
        \\        or Path("../a").relative_to(Path(".")) is .Some(_) {
        \\        return false;
        \\    }
        \\    if Path("dir/C:file.txt").with_suffix(".o").as_path().parent() != .Some(Path("dir")) {
        \\        return false;
        \\    }
        \\    var win_mix = PathBuf.from("C:\\foo/bar");
        \\    win_mix /= "baz";
        \\    return win_mix == (Path("C:\\foo/bar") / "baz");
        \\}
        \\
        \\/| Verifies two-level Russ Cox globbing: `(a*)^8 b` on `a^100`, `> 70` segments, `[A-_]`, `..`, & pruning.
        \\fn is_russ_cox_glob_ok(): bool {
        \\    var hundred_a = String.with_capacity(101_usize);
        \\    var idx = 0_usize;
        \\    while idx < 100_usize {
        \\        hundred_a.push_char('a');
        \\        idx += 1_usize;
        \\    }
        \\    let adv_glob = CompiledGlob.compile("a*a*a*a*a*a*a*a*b") catch return false;
        \\    if adv_glob.is_match(Path(hundred_a.as_str())) {
        \\        return false;
        \\    }
        \\    hundred_a.push_char('b');
        \\    if not adv_glob.is_match(Path(hundred_a.as_str())) {
        \\        return false;
        \\    }
        \\
        \\    // `[A-_]` under `ignore_ascii_case: true` must match `'z'`, `'Z'`, `'^'`, and `'_'`, but reject ``'`'``:
        \\    let bracket_glob = CompiledGlob.compile("[A-_].cx", ignore_ascii_case: true) catch return false;
        \\    if not bracket_glob.is_match(Path("z.cx"))
        \\        or not bracket_glob.is_match(Path("Z.cx"))
        \\        or not bracket_glob.is_match(Path("^.cx"))
        \\        or not bracket_glob.is_match(Path("_.cx"))
        \\        or bracket_glob.is_match(Path("`.cx")) {
        \\        return false;
        \\    }
        \\
        \\    // `literal_prefix` must halt before `..` so `GlobIter` never escapes its base directory:
        \\    let esc_lead = CompiledGlob.compile("../src/*.cx") catch return false;
        \\    let esc_mid = CompiledGlob.compile("src/../mir/*.cx") catch return false;
        \\    if esc_lead.literal_prefix() != Path("") or esc_mid.literal_prefix() != Path("src") {
        \\        return false;
        \\    }
        \\
        \\    // `can_descend_dir` pre-`openat` subtree pruning:
        \\    let mir_glob = CompiledGlob.compile("src/mir/**/*.cx") catch return false;
        \\    if mir_glob.literal_prefix() != Path("src/mir")
        \\        or not mir_glob.can_descend_dir(Path("src"))
        \\        or not mir_glob.can_descend_dir(Path("src/mir/passes"))
        \\        or mir_glob.can_descend_dir(Path("tests/unit")) {
        \\        return false;
        \\    }
        \\
        \\    // `> 70`-segment deep pattern (`74` segments):
        \\    var arena = Arena.new();
        \\    defer arena.release();
        \\    var deep_pat = String.with_capacity(160_usize);
        \\    var deep_cand = String.with_capacity(160_usize);
        \\    var depth_i = 0_usize;
        \\    while depth_i < 73_usize {
        \\        deep_pat.push_str("s/");
        \\        deep_cand.push_str("s/");
        \\        depth_i += 1_usize;
        \\    }
        \\    deep_pat.push_str("*.cx");
        \\    deep_cand.push_str("leaf.cx");
        \\    let deep_glob = CompiledGlob.compile_in(&mut arena, deep_pat.as_str()) catch return false;
        \\    if deep_glob.segment_len() != 74_usize or not deep_glob.is_match(Path(deep_cand.as_str())) {
        \\        return false;
        \\    }
        \\
        \\    // Slice B regressions: linear-time unclosed `[` after `*` (`"*[" ++ "a"^60` vs `"["^60`) & rooted globs:
        \\    var unclosed_pat = String.with_capacity(64_usize);
        \\    unclosed_pat.push_str("*[");
        \\    var sixty_brackets = String.with_capacity(60_usize);
        \\    var br_i = 0_usize;
        \\    while br_i < 60_usize {
        \\        unclosed_pat.push_char('a');
        \\        sixty_brackets.push_char('[');
        \\        br_i += 1_usize;
        \\    }
        \\    let unclosed_glob = CompiledGlob.compile_in(&mut arena, unclosed_pat.as_str()) catch return false;
        \\    if unclosed_glob.is_match(Path(sixty_brackets.as_str()))
        \\        or Path(sixty_brackets.as_str()).matches_glob(unclosed_pat.as_str()) {
        \\        return false;
        \\    }
        \\    return not Path("/etc/passwd").matches_glob("etc/passwd")
        \\        and not Path("etc/passwd").matches_glob("/etc/passwd")
        \\        and Path("/etc/passwd").matches_glob("/etc/*")
        \\        and Path("/abs/src/main.cx").matches_glob("**/*.cx")
        \\        and not Path("src/main.cx").matches_glob("/**/*.cx");
        \\}
        \\
        \\// ---------------------------------------- MAIN -----------------------------------------
        \\pub fn main(): i32 {
        \\    comptime {
        \\        @compile_assert(@size_of[Path]() == 16_usize and @size_of[Path?]() == 16_usize, "Path == 16B");
        \\        @compile_assert(@size_of[PathBuf]() == 24_usize and @size_of[PathBuf?]() == 24_usize, "PathBuf == 24B");
        \\        @compile_assert(@size_of[CompiledGlob]() == 64_usize, "CompiledGlob == 64B");
        \\        @compile_assert(@size_of[Uri]() == 48_usize, "Uri == 48B");
        \\    }
        \\    if not is_seam_and_sso_alloc_ok() { return 1; }
        \\    if not is_join_beneath_and_dissection_ok() { return 2; }
        \\    if not is_russ_cox_glob_ok() { return 3; }
        \\    return 0;
        \\}
    ++ "\n";

    try assertFourTierDevAndReleasePass(allocator, io, "phase114f_gate2_path_glob", path_gate_src);
}

test "test_phase114f_gate2_four_tier_pure_batteries_diff_encoding_uri_str_and_col" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const batteries_src =
        \\/# Gate 2 `PURE` Batteries 4-Tier Parity Prover (`cx/diff`, `cx/encoding`, `cx/uri`, `cx/str`, `cx/col`)
        \\/#
        \\/# Exercises Histogram/Myers/Haggerty diffing, constant-time `RFC 4648` §10 & §3.5 Hex/Base64,
        \\/# `CVE-2025-0938` & `RFC 3986` §3.2.2 `Uri`/`file://`, `str` dedent/partition, and `col` combinators.
        \\
        \\use cx/ansi.Term;
        \\use cx/col.{Map, Vec, binary_search_by_key, chunk_by, dedup_by, zip};
        \\use cx/diff.{DiffAlgorithm, UnifiedDiffOptions, diff_slices_in, unified_diff_in};
        \\use cx/encoding.{Base64, Hex};
        \\use cx/io.{SliceWriter, Writer};
        \\use cx/mem.Arena;
        \\use cx/path.{MAIN_SEPARATOR_BYTE, Path, PathBuf};
        \\use cx/str.{String, dedent, dedent_in, indent_in, write_indented};
        \\use cx/uri.{Uri, percent_decode_in, write_percent_encoded};
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Zero-sized marker validating ZST pointer-advance safety in `chunk_by`, `dedup_by`, and `zip`.
        \\@derive(Copy, Equatable)
        \\struct EmptyMarker {}
        \\
        \\/| Non-`Copy` `AutoDrop` record tracking exact destructor invocations during `Vec.dedup_by`.
        \\struct TrackedBucket {
        \\    /| Equivalence key.
        \\    key: u32,
        \\    /| Merged sum accumulated into the retained survivor.
        \\    sum: u32,
        \\    /| Counter incremented once upon `AutoDrop.drop`.
        \\    drops_ptr: *mut usize,
        \\}
        \\
        \\impl AutoDrop for TrackedBucket {
        \\    /| Increments `*self.drops_ptr` once per destroyed element.
        \\    pub fn drop(&mut self) {
        \\        if not self.drops_ptr.is_null() {
        \\            unsafe {
        \\                self.drops_ptr.* +%= 1_usize;
        \\            }
        \\        }
        \\    }
        \\}
        \\
        \\/| Sorted lookup entry for `binary_search_by_key`.
        \\@derive(Copy, Equatable)
        \\struct OffsetEntry {
        \\    /| Byte offset key.
        \\    off: u32,
        \\    /| Associated line number.
        \\    line: u32,
        \\}
        \\
        \\// -------------------------------------- INTERNALS --------------------------------------
        \\/| Counts non-overlapping occurrences of `needle` inside `haystack`.
        \\fn count_substr(haystack: str, needle: str, /): usize {
        \\    if needle.is_empty() {
        \\        return 0_usize;
        \\    }
        \\    var hits = 0_usize;
        \\    var rem: str = haystack;
        \\    while true {
        \\        let (_, sep, after) = rem.partition(needle);
        \\        if sep.is_empty() {
        \\            break;
        \\        }
        \\        hits += 1_usize;
        \\        rem = after;
        \\    }
        \\    return hits;
        \\}
        \\
        \\/| Verifies Histogram brace alignment, `.MyersMinimal` exact LCS, `max_myers_d: 0`, slider, and EOF marker.
        \\fn is_diff_ok(): bool {
        \\    var arena = Arena.new();
        \\    defer arena.release();
        \\
        \\    // `.MyersMinimal` exact LCS count (`LCS(["a","b","c","a"], ["b","a","c","a"]) == 3` -> `["b","c","a"]`):
        \\    let old_seq: [str; 4] = ["a", "b", "c", "a"];
        \\    let new_seq: [str; 4] = ["b", "a", "c", "a"];
        \\    let myers_ops = diff_slices_in(&mut arena, old_seq[0..4], new_seq[0..4], algorithm: .MyersMinimal);
        \\    var eq_total = 0_u32;
        \\    for op in myers_ops {
        \\        if op.kind == .Equal {
        \\            eq_total +%= op.len;
        \\        }
        \\    }
        \\    if eq_total != 3_u32 {
        \\        return false;
        \\    }
        \\
        \\    // `max_myers_d: 0` midpoint-split fallback must still produce a valid edit script reconstructing `new_seq`:
        \\    let capped_ops = diff_slices_in(
        \\        &mut arena,
        \\        old_seq[0..4],
        \\        new_seq[0..4],
        \\        algorithm: .MyersMinimal,
        \\        max_myers_d: 0_u16,
        \\    );
        \\    var recon_len = 0_usize;
        \\    for cop in capped_ops {
        \\        if cop.kind is (.Equal | .Insert) {
        \\            recon_len +%= cop.len as usize;
        \\        }
        \\    }
        \\    if recon_len != 4_usize {
        \\        return false;
        \\    }
        \\
        \\    // Histogram brace alignment + Haggerty blank/indent slider + `@@` & `\ No newline at end of file`:
        \\    let old_code = "fn alpha() {\n    step_one();\n}\n";
        \\    let new_code = "fn alpha() {\n    step_one();\n}\n\nfn beta() {\n    step_two();\n}";
        \\    let patch: str = unified_diff_in(
        \\        &mut arena,
        \\        old_code,
        \\        new_code,
        \\        old_label: "a/mod.cx",
        \\        new_label: "b/mod.cx",
        \\        options: UnifiedDiffOptions {
        \\            algorithm: DiffAlgorithm.Histogram,
        \\            indent_heuristic: true,
        \\            context_lines: 2_u16,
        \\            ..
        \\        },
        \\    );
        \\    if not patch.contains("--- a/mod.cx\n+++ b/mod.cx\n@@")
        \\        or not patch.contains("+fn beta() {\n+    step_two();\n+}")
        \\        or not patch.contains("\\ No newline at end of file\n") {
        \\        return false;
        \\    }
        \\
        \\    // Slice C regressions: `context_lines: 0` single `@@ -1,2 +1,2 @@` hunk & `context_lines: 3` 6-line merge:
        \\    let patch_ctx0: str = unified_diff_in(
        \\        &mut arena,
        \\        "a\nb\nc\n",
        \\        "x\ny\nc\n",
        \\        options: UnifiedDiffOptions { context_lines: 0_u16, .. },
        \\    );
        \\    if not patch_ctx0.contains("@@ -1,2 +1,2 @@\n")
        \\        or count_substr(patch_ctx0, "@@ -") != 1_usize
        \\        or count_substr(patch_ctx0, "@@") != 2_usize {
        \\        return false;
        \\    }
        \\    let patch_ctx3: str = unified_diff_in(
        \\        &mut arena,
        \\        "e1\n1\n2\n3\n4\n5\n6\ne2\n",
        \\        "f1\n1\n2\n3\n4\n5\n6\nf2\n",
        \\        options: UnifiedDiffOptions { context_lines: 3_u16, .. },
        \\    );
        \\    return count_substr(patch_ctx3, "@@ -") == 1_usize;
        \\}
        \\
        \\/| Verifies `Hex` and `Base64` `RFC 4648` §10 vectors plus §3.5 `NonCanonicalPaddingBits` across all 4 variants.
        \\fn is_encoding_ok(): bool {
        \\    if Hex.encode(b"\xde\xad\xbe\xef").as_str() != "deadbeef" {
        \\        return false;
        \\    }
        \\    if Hex.encode(b"\xde\xad\xbe\xef", upper: true).as_str() != "DEADBEEF" {
        \\        return false;
        \\    }
        \\    let exact4 = Hex.decode_exact[4]("DeAdBeEf") catch return false;
        \\    if exact4[0..4] != b"\xde\xad\xbe\xef" {
        \\        return false;
        \\    }
        \\    let exact8 = Hex.decode_exact[8]("0123456789abcdef") catch return false;
        \\    if exact8[0..8] != b"\x01\x23\x45\x67\x89\xab\xcd\xef" {
        \\        return false;
        \\    }
        \\    let short_raw_p = Path(b"a");
        \\    let long_raw_p = Path(b"/tmp/raw\xff/a b");
        \\    let sso_pb: PathBuf = Path("src") / "mod.cx";
        \\    let from_pb_ref = Path(&sso_pb);
        \\    if short_raw_p.len() != 1_usize or long_raw_p.len() != 13_usize or from_pb_ref.len() != 10_usize {
        \\        return false;
        \\    }
        \\
        \\    // RFC 4648 §10 canonical vectors:
        \\    if Base64.encode(b"f").as_str() != "Zg=="
        \\        or Base64.encode(b"fo").as_str() != "Zm8="
        \\        or Base64.encode(b"foo").as_str() != "Zm9v"
        \\        or Base64.encode(b"foobar").as_str() != "Zm9vYmFy"
        \\        or Base64.encode(b"\xfb\xff\xbf", variant: .UrlSafe).as_str() != "-_-_"
        \\        or Base64.encode(b"\xfb\xef", variant: .UrlSafeUnpadded).as_str() != "--8" {
        \\        return false;
        \\    }
        \\
        \\    // RFC 4648 §3.5 `TR==`/`TR` and `TWF=`/`TWF` `NonCanonicalPaddingBits` rejection across ALL 4 variants:
        \\    var pad_dst: [u8; 8] = [0_u8; 8];
        \\    if Base64.decode_into("TR==", &mut pad_dst, variant: .Standard) != .Err(.NonCanonicalPaddingBits) {
        \\        return false;
        \\    }
        \\    if Base64.decode_into("TWF=", &mut pad_dst, variant: .Standard) != .Err(.NonCanonicalPaddingBits) {
        \\        return false;
        \\    }
        \\    if Base64.decode_into("TR", &mut pad_dst, variant: .StandardUnpadded) != .Err(.NonCanonicalPaddingBits) {
        \\        return false;
        \\    }
        \\    if Base64.decode_into("TWF", &mut pad_dst, variant: .StandardUnpadded) != .Err(.NonCanonicalPaddingBits) {
        \\        return false;
        \\    }
        \\    if Base64.decode_into("TR==", &mut pad_dst, variant: .UrlSafe) != .Err(.NonCanonicalPaddingBits) {
        \\        return false;
        \\    }
        \\    if Base64.decode_into("TWF=", &mut pad_dst, variant: .UrlSafe) != .Err(.NonCanonicalPaddingBits) {
        \\        return false;
        \\    }
        \\    if Base64.decode_into("TR", &mut pad_dst, variant: .UrlSafeUnpadded) != .Err(.NonCanonicalPaddingBits) {
        \\        return false;
        \\    }
        \\    if Base64.decode_into("TWF", &mut pad_dst, variant: .UrlSafeUnpadded) != .Err(.NonCanonicalPaddingBits) {
        \\        return false;
        \\    }
        \\    return Base64.decode_into("TQ==", &mut pad_dst, variant: .Standard) == .Ok(1_usize)
        \\        and Base64.decode_into("TWE=", &mut pad_dst, variant: .UrlSafe) == .Ok(2_usize);
        \\}
        \\
        \\/| Verifies `CVE-2025-0938` brackets, `RFC 3986` §3.2.2 strict IPv6, `file://`, and `%00`/`%2F`/`%5C` guards.
        \\fn is_uri_ok(): bool {
        \\    let ok_v6 = Uri.parse("https://[2001:db8::1]:8443/v1;p=1?q=2#frag") catch return false;
        \\    if ok_v6.host() != .Some("2001:db8::1")
        \\        or ok_v6.port() != .Some(8443_u16)
        \\        or ok_v6.path_raw() != "/v1;p=1" {
        \\        return false;
        \\    }
        \\
        \\    // `CVE-2025-0938` bracket spoofing + `RFC 3986` §3.2.2 strict IPv6 & authority rejections:
        \\    let bad_uris: [str; 12] = [
        \\        "http://[evil.com]/",
        \\        "http://[spoof]@good.com/",
        \\        "http://[::1/",
        \\        "http://evil]host.com/",
        \\        "http://[::1]extra/",
        \\        "http://[1:2:3]/",
        \\        "http://[12345::1]/",
        \\        "http://[..::..]/",
        \\        "http://evil.com\\@trusted.com/path",
        \\        "http://trusted.com\\evil/",
        \\        "http://evil<script>.com/",
        \\        "http://host%ZZ/",
        \\    ];
        \\    for bad_u in bad_uris {
        \\        if Uri.parse(bad_u) != .Err(.InvalidAuthority) {
        \\            return false;
        \\        }
        \\    }
        \\
        \\    // `file://` active-OS checks + `%00`/`%2F`/`%5C` smuggling rejections:
        \\    if Path.from_file_uri("file:///tmp/a%00b") != .Err(.InvalidPercentEscape)
        \\        or Path.from_file_uri("file:///tmp/a%2Fb") != .Err(.InvalidPercentEscape)
        \\        or Path.from_file_uri("file:///tmp/a%5Cb") != .Err(.InvalidPercentEscape) {
        \\        return false;
        \\    }
        \\    if MAIN_SEPARATOR_BYTE == b'\\' {
        \\        let vscode_win = Path.from_file_uri("file:///c%3A/Users/corex/main.cx") catch return false;
        \\        if vscode_win.as_str() != .Some("C:\\Users\\corex\\main.cx") {
        \\            return false;
        \\        }
        \\        let unc_path = Path("\\\\ServerA\\Share\\pkg\\lib.cx");
        \\        if unc_path.to_file_uri(host: "servera") is .Err(_) {
        \\            return false;
        \\        }
        \\        if unc_path.to_file_uri(host: "otherhost") != .Err(.InvalidFileUri) {
        \\            return false;
        \\        }
        \\    } else {
        \\        let pos_p = Path.from_file_uri("file://LOCALHOST/usr/bin/corex%20lsp") catch return false;
        \\        if pos_p.as_str() != .Some("/usr/bin/corex lsp") {
        \\            return false;
        \\        }
        \\    }
        \\
        \\    var arena = Arena.new();
        \\    defer arena.release();
        \\    var pct_buf: [u8; 32] = [0_u8; 32];
        \\    var sw = SliceWriter.new(&mut pct_buf);
        \\    var writer: Writer = sw.as_writer();
        \\    write_percent_encoded(&mut writer, b"a b/c") catch return false;
        \\    let dec = percent_decode_in(&mut arena, "a%20b%2Fc") catch return false;
        \\    if sw.written() != b"a%20b%2Fc" or dec != b"a b/c" {
        \\        return false;
        \\    }
        \\
        \\    // Slice C regression: `Term.notify_cwd_osc7` on a relative path must fail while writing `0` bytes:
        \\    var osc_buf: [u8; 64] = [0_u8; 64];
        \\    var osc_sw = SliceWriter.new(&mut osc_buf);
        \\    var osc_writer: Writer = osc_sw.as_writer();
        \\    return Term.notify_cwd_osc7(&mut osc_writer, "", Path("relative/path")) is .Err(_)
        \\        and osc_sw.written().is_empty();
        \\}
        \\
        \\/| Verifies `cx/str` (`partition`, `rpartition`, ASCII case, `dedent_in` 0-alloc fast path, `write_indented`).
        \\fn is_str_batteries_ok(): bool {
        \\    if "k=v=2".partition("=") != ("k", "=", "v=2")
        \\        or "k=v=2".rpartition("=") != ("k=v", "=", "2") {
        \\        return false;
        \\    }
        \\    if "CoreX-09".to_ascii_lowercase().as_str() != "corex-09"
        \\        or "CoreX-09".to_ascii_uppercase().as_str() != "COREX-09" {
        \\        return false;
        \\    }
        \\    var arena = Arena.new();
        \\    defer arena.release();
        \\    let already_clean = "fn main() {\n\n    ok();\n}\n";
        \\    if dedent_in(&mut arena, already_clean).as_ptr() != already_clean.as_ptr() {
        \\        return false;
        \\    }
        \\    let indented = "    line1\n  \n        line2\n";
        \\    if dedent_in(&mut arena, indented) != "line1\n\n    line2\n"
        \\        or dedent(indented).as_str() != "line1\n\n    line2\n" {
        \\        return false;
        \\    }
        \\    if indent_in(&mut arena, "a\n\nb", "> ") != "> a\n\n> b" {
        \\        return false;
        \\    }
        \\    var out_arr: [u8; 32] = [0_u8; 32];
        \\    var sw = SliceWriter.new(&mut out_arr);
        \\    var writer: Writer = sw.as_writer();
        \\    write_indented(&mut writer, "a\n\nb", "> ", indent_empty_lines: true) catch return false;
        \\    return sw.written() == b"> a\n> \n> b";
        \\}
        \\
        \\/| Verifies `cx/col` (`chunk_by`, `dedup_by`/`Vec.dedup_by` `AutoDrop` + ZST, `binary_search_by_key`, `zip`, `Map`).
        \\fn is_col_batteries_ok(): bool {
        \\    let vals: [u32; 5] = [2_u32, 4_u32, 1_u32, 3_u32, 6_u32];
        \\    var chunks = chunk_by(vals[0..5], |lhs: &u32, rhs: &u32|: bool => (lhs.* & 1_u32) == (rhs.* & 1_u32));
        \\    if (chunks.next() orelse &[]).len() != 2_usize
        \\        or (chunks.next() orelse &[]).len() != 2_usize
        \\        or (chunks.next() orelse &[]).len() != 1_usize
        \\        or chunks.next() is .Some(_) {
        \\        return false;
        \\    }
        \\
        \\    var drop_total = 0_usize;
        \\    {
        \\        var buckets = Vec[TrackedBucket].new();
        \\        buckets.push(TrackedBucket { key: 1_u32, sum: 4_u32, drops_ptr: &raw mut drop_total });
        \\        buckets.push(TrackedBucket { key: 1_u32, sum: 6_u32, drops_ptr: &raw mut drop_total });
        \\        buckets.push(TrackedBucket { key: 2_u32, sum: 5_u32, drops_ptr: &raw mut drop_total });
        \\        buckets.dedup_by(|cand: &TrackedBucket, kept: &mut TrackedBucket|: bool {
        \\            if cand.key == kept.key {
        \\                kept.sum +%= cand.sum;
        \\                return true;
        \\            }
        \\            return false;
        \\        });
        \\        let head_ok: bool = if buckets.as_slice().get(0_usize) is .Some(b0) => b0.sum == 10_u32 else false;
        \\        if drop_total != 1_usize or buckets.len() != 2_usize or not head_ok {
        \\            return false;
        \\        }
        \\    }
        \\    if drop_total != 3_usize {
        \\        return false;
        \\    }
        \\
        \\    var zsts: [EmptyMarker; 3] = [EmptyMarker {}, EmptyMarker {}, EmptyMarker {}];
        \\    if dedup_by(&mut zsts[0..3], |_: &EmptyMarker, _: &mut EmptyMarker|: bool => true) != 1_usize {
        \\        return false;
        \\    }
        \\    var non_zst_vals: [u32; 5] = [100_u32, 105_u32, 200_u32, 207_u32, 300_u32];
        \\    let uniq_non_zst: usize = dedup_by(&mut non_zst_vals[0..5], |cand: &u32, kept: &mut u32|: bool {
        \\        if (cand.* / 100_u32) == (kept.* / 100_u32) {
        \\            kept.* +%= (cand.* % 100_u32);
        \\            return true;
        \\        }
        \\        return false;
        \\    });
        \\    if uniq_non_zst != 3_usize or non_zst_vals[0] != 105_u32 or non_zst_vals[1] != 207_u32 or non_zst_vals[2] != 300_u32 {
        \\        return false;
        \\    }
        \\
        \\    let table: [OffsetEntry; 3] = [
        \\        OffsetEntry { off: 0_u32, line: 1_u32 },
        \\        OffsetEntry { off: 18_u32, line: 2_u32 },
        \\        OffsetEntry { off: 45_u32, line: 3_u32 },
        \\    ];
        \\    let target_key = 18_u32;
        \\    if binary_search_by_key(table[0..3], &target_key, |row: &OffsetEntry|: u32 => row.off) != .Ok(1_usize) {
        \\        return false;
        \\    }
        \\
        \\    let left_a: [u32; 2] = [10_u32, 20_u32];
        \\    let right_b: [u32; 3] = [1_u32, 2_u32, 3_u32];
        \\    var zipped = zip(left_a[0..2], right_b[0..3]);
        \\    var zip_sum = 0_u32;
        \\    while zipped.next() is .Some((la, rb)) {
        \\        zip_sum +%= la.* +% rb.*;
        \\    }
        \\    if zip_sum != 33_u32 {
        \\        return false;
        \\    }
        \\
        \\    var counts = Map[String, u64].new();
        \\    return counts.increment_count(String.from_str("hit")) == 1_u64
        \\        and counts.increment_count(String.from_str("hit"), 4_u64) == 5_u64;
        \\}
        \\
        \\// ---------------------------------------- MAIN -----------------------------------------
        \\pub fn main(): i32 {
        \\    if not is_diff_ok() { return 1; }
        \\    if not is_encoding_ok() { return 2; }
        \\    if not is_uri_ok() { return 3; }
        \\    if not is_str_batteries_ok() { return 4; }
        \\    if not is_col_batteries_ok() { return 5; }
        \\    return 0;
        \\}
    ++ "\n";

    try assertFourTierDevAndReleasePass(allocator, io, "phase114f_gate2_pure_batteries", batteries_src);
}

// -------------- Gate 3: 4-Tier FS & --sim Replay --------------

test "test_phase114f_gate3_four_tier_fs_walk_glob_remove_tree_which_and_temp_sandboxes" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // Pre-seed an isolated fixture workspace with 8 per-tier symlink/junction deletion slots plus a
    // symlinked `literal_prefix` probe so all 6 tier runs verify real OS link unlinking & non-traversal:
    const fixture_dir = try createIsolatedTmpDir(allocator, io, "gate3_fs_fixture");
    defer cleanupIsolatedTmpDir(allocator, io, fixture_dir);

    const protected_dir = try std.fmt.allocPrint(allocator, "{s}/protected_target", .{fixture_dir});
    defer allocator.free(protected_dir);
    try std.Io.Dir.cwd().createDirPath(io, protected_dir);
    const keep_file = try std.fmt.allocPrint(allocator, "{s}/keep.txt", .{protected_dir});
    defer allocator.free(keep_file);
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = keep_file, .data = "survives-remove-tree" });

    const glob_real_dir = try std.fmt.allocPrint(allocator, "{s}/glob_root/real_src", .{fixture_dir});
    defer allocator.free(glob_real_dir);
    try std.Io.Dir.cwd().createDirPath(io, glob_real_dir);
    const glob_real_file = try std.fmt.allocPrint(allocator, "{s}/mod.cx", .{glob_real_dir});
    defer allocator.free(glob_real_file);
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = glob_real_file, .data = "pub fn ok(): i32 => 1;\n" });
    const glob_link_dir = try std.fmt.allocPrint(allocator, "{s}/glob_root/link_src", .{fixture_dir});
    defer allocator.free(glob_link_dir);
    try createDirLinkOrJunction(allocator, io, glob_real_dir, glob_link_dir);

    const cycle_root_dir = try std.fmt.allocPrint(allocator, "{s}/glob_cycle_root", .{fixture_dir});
    defer allocator.free(cycle_root_dir);
    const cycle_ab_dir = try std.fmt.allocPrint(allocator, "{s}/glob_cycle_root/a/b", .{fixture_dir});
    defer allocator.free(cycle_ab_dir);
    try std.Io.Dir.cwd().createDirPath(io, cycle_ab_dir);
    const cycle_leaf_file = try std.fmt.allocPrint(allocator, "{s}/glob_cycle_root/a/b/leaf.cx", .{fixture_dir});
    defer allocator.free(cycle_leaf_file);
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = cycle_leaf_file, .data = "pub fn leaf(): i32 => 1;\n" });
    const cycle_back_link = try std.fmt.allocPrint(allocator, "{s}/glob_cycle_root/a/b/back", .{fixture_dir});
    defer allocator.free(cycle_back_link);
    try createDirLinkOrJunction(allocator, io, cycle_root_dir, cycle_back_link);

    var slot_idx: usize = 0;
    while (slot_idx < 8) : (slot_idx += 1) {
        const victim_dir = try std.fmt.allocPrint(allocator, "{s}/slots/slot_{d}/victim", .{ fixture_dir, slot_idx });
        defer allocator.free(victim_dir);
        try std.Io.Dir.cwd().createDirPath(io, victim_dir);
        const child_file = try std.fmt.allocPrint(allocator, "{s}/leaf.txt", .{victim_dir});
        defer allocator.free(child_file);
        try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = child_file, .data = "ephemeral" });
        const victim_link = try std.fmt.allocPrint(allocator, "{s}/linked_target", .{victim_dir});
        defer allocator.free(victim_link);
        try createDirLinkOrJunction(allocator, io, protected_dir, victim_link);
    }

    const fs_gate_src = try std.fmt.allocPrint(
        allocator,
        \\/# Gate 3 4-Tier Filesystem Suite (`TempDir`, `TempFile`, `walk`, `glob`, `remove_tree`, `Path.which`)
        \\/#
        \\/# Verifies `TempDir` (`strict_owner_acl: true`), `TempFile.persist_to`, `walk` depth/pruning,
        \\/# `glob` depth parity & `follow_symlinks: false` literal-prefix guard, symlink-safe `remove_tree`,
        \\/# and `BatBadBut` / Go `ErrDot` `Path.which` across all 6 backend/opt modes.
        \\
        \\use cx/fs.{{FilePermissions, GlobIter, PATH_LIST_SEPARATOR, TempDir, TempFile, WalkIter}};
        \\use cx/path.{{Path, PathBuf}};
        \\use cx/str.String;
        \\
        \\// --------------------------------------- CONSTS ----------------------------------------
        \\/| Pre-seeded host scratch fixture root containing symlink/junction test trees.
        \\const FIXTURE_ROOT: str = "{s}";
        \\
        \\// -------------------------------------- INTERNALS --------------------------------------
        \\/| Exercises `TempDir.create(strict_owner_acl: true)`, `TempFile.persist_to`, `walk`, and `glob`.
        \\fn is_temp_walk_and_glob_ok(): bool {{
        \\    let sandbox: TempDir = TempDir.create(
        \\        parent: .Some(Path(FIXTURE_ROOT)),
        \\        prefix: "cx-g3-",
        \\        strict_owner_acl: true,
        \\    ) catch return false;
        \\    let root: Path = sandbox.path();
        \\
        \\    // `TempFile.create` + streaming write + atomic `persist_to`:
        \\    var staged: TempFile = TempFile.create(
        \\        parent: .Some(root),
        \\        prefix: "stage-",
        \\        suffix: ".tmp",
        \\    ) catch {{
        \\        sandbox.cleanup_silent();
        \\        return false;
        \\    }};
        \\    if staged.file_mut().write_all(b"atomic-persisted") is .Err(_) {{
        \\        staged.cleanup_silent();
        \\        sandbox.cleanup_silent();
        \\        return false;
        \\    }}
        \\    let published: PathBuf = root / "published.txt";
        \\    if staged.persist_to(published.as_path(), durability: .FastLocal) is .Err(_) {{
        \\        sandbox.cleanup_silent();
        \\        return false;
        \\    }}
        \\    if (published.read_text() catch String.new()).as_str() != "atomic-persisted" {{
        \\        sandbox.cleanup_silent();
        \\        return false;
        \\    }}
        \\
        \\    // Seed directory tree for `walk` (`depth`, `skip_current_dir`, `skip_hidden`, `max_depth`) & `glob`:
        \\    let tree: PathBuf = root / "ws";
        \\    if (tree.as_path() / "src" / "deep").mkdir(parents: true) is .Err(_)
        \\        or (tree.as_path() / "skip_me").mkdir(parents: true) is .Err(_)
        \\        or (tree.as_path() / ".hidden_dir").mkdir(parents: true) is .Err(_) {{
        \\        sandbox.cleanup_silent();
        \\        return false;
        \\    }}
        \\    if (tree.as_path() / ".dot.cx").write_in_place("dot") is .Err(_)
        \\        or (tree.as_path() / "src" / "alpha.cx").write_in_place("a") is .Err(_)
        \\        or (tree.as_path() / "src" / "deep" / "beta.cx").write_in_place("b") is .Err(_)
        \\        or (tree.as_path() / "skip_me" / "skipped.cx").write_in_place("s") is .Err(_)
        \\        or (tree.as_path() / ".hidden_dir" / "secret.cx").write_in_place("h") is .Err(_) {{
        \\        sandbox.cleanup_silent();
        \\        return false;
        \\    }}
        \\
        \\    var walker: WalkIter = tree.walk(max_depth: .Some(2_usize), skip_hidden: true, sort_entries: true)
        \\        catch {{
        \\            sandbox.cleanup_silent();
        \\            return false;
        \\        }};
        \\    var seen_alpha = false;
        \\    var seen_beta_too_deep = false;
        \\    var seen_skipped = false;
        \\    var seen_hidden = false;
        \\    var alpha_walk_depth = 99_u16;
        \\    while (walker.next() catch .None) is .Some(entry) {{
        \\        let leaf: str = entry.path.as_path().name() orelse "";
        \\        if leaf == ".dot.cx" or leaf == ".hidden_dir" or leaf == "secret.cx" {{
        \\            seen_hidden = true;
        \\        }}
        \\        if entry.info.file_type == .Directory and leaf == "skip_me" {{
        \\            walker.skip_current_dir();
        \\            continue;
        \\        }}
        \\        if leaf == "skipped.cx" {{
        \\            seen_skipped = true;
        \\        }}
        \\        if leaf == "alpha.cx" {{
        \\            seen_alpha = true;
        \\            alpha_walk_depth = entry.info.depth;
        \\        }}
        \\        if leaf == "beta.cx" {{
        \\            seen_beta_too_deep = true;
        \\        }}
        \\    }}
        \\    walker.close();
        \\    if not seen_alpha
        \\        or alpha_walk_depth != 1_u16
        \\        or seen_beta_too_deep
        \\        or seen_skipped
        \\        or seen_hidden {{
        \\        sandbox.cleanup_silent();
        \\        return false;
        \\    }}
        \\
        \\    // `glob` `entry.info.depth` parity between literal-jumped `"src/*.cx"` and wildcard `"sr*/*.cx"`:
        \\    var lit_glob: GlobIter = tree.glob("src/*.cx") catch {{
        \\        sandbox.cleanup_silent();
        \\        return false;
        \\    }};
        \\    var lit_depth = 98_u16;
        \\    var lit_hits = 0_usize;
        \\    while (lit_glob.next() catch .None) is .Some(ge1) {{
        \\        lit_depth = ge1.info.depth;
        \\        lit_hits += 1_usize;
        \\    }}
        \\    lit_glob.close();
        \\
        \\    var wild_glob: GlobIter = tree.glob("sr*/*.cx") catch {{
        \\        sandbox.cleanup_silent();
        \\        return false;
        \\    }};
        \\    var wild_depth = 97_u16;
        \\    var wild_hits = 0_usize;
        \\    while (wild_glob.next() catch .None) is .Some(ge2) {{
        \\        wild_depth = ge2.info.depth;
        \\        wild_hits += 1_usize;
        \\    }}
        \\    wild_glob.close();
        \\
        \\    let cleanup_ok: bool = sandbox.cleanup() is .Ok(_);
        \\    return cleanup_ok and lit_hits == 1_usize and wild_hits == 1_usize and lit_depth == wild_depth;
        \\}}
        \\
        \\/| Verifies `glob(follow_symlinks: false)` refuses symlinked `literal_prefix` and `remove_tree` preserves targets.
        \\fn is_symlink_glob_and_remove_tree_ok(): bool {{
        \\    let glob_base: PathBuf = Path(FIXTURE_ROOT) / "glob_root";
        \\    var nofollow_it: GlobIter = glob_base.glob("link_src/*.cx", follow_symlinks: false)
        \\        catch return false;
        \\    let nofollow_hit: bool = (nofollow_it.next() catch .None) is .Some(_);
        \\    nofollow_it.close();
        \\    if nofollow_hit {{
        \\        return false;
        \\    }}
        \\
        \\    var follow_it: GlobIter = glob_base.glob("link_src/*.cx", follow_symlinks: true)
        \\        catch return false;
        \\    let follow_hit: bool = (follow_it.next() catch .None) is .Some(_);
        \\    follow_it.close();
        \\    if not follow_hit {{
        \\        return false;
        \\    }}
        \\
        \\    // Slice B regression: `glob("a/b/**", follow_symlinks: true)` with `a/b/back` -> glob root terminates cleanly:
        \\    let cycle_base: PathBuf = Path(FIXTURE_ROOT) / "glob_cycle_root";
        \\    var cycle_it: GlobIter = cycle_base.as_path().glob("a/b/**", follow_symlinks: true)
        \\        catch return false;
        \\    var cycle_steps = 0_usize;
        \\    var cycle_leaf_hits = 0_usize;
        \\    var reentered_root = false;
        \\    while cycle_steps < 16_usize and (cycle_it.next() catch .None) is .Some(c_entry) {{
        \\        cycle_steps += 1_usize;
        \\        let entry_text: str = c_entry.path.as_str() orelse "";
        \\        if entry_text.contains("back/a") or entry_text.contains("back\\a") {{
        \\            reentered_root = true;
        \\        }}
        \\        if c_entry.path.as_path().name() == .Some("leaf.cx") {{
        \\            cycle_leaf_hits += 1_usize;
        \\        }}
        \\    }}
        \\    cycle_it.close();
        \\    if cycle_steps >= 16_usize or reentered_root or cycle_leaf_hits > 1_usize {{
        \\        return false;
        \\    }}
        \\
        \\    // Claim this tier's pre-seeded `slot_k/victim` containing a link/junction to `protected_target`:
        \\    var chosen_slot = PathBuf.new();
        \\    var idx = 0_usize;
        \\    while idx < 8_usize {{
        \\        let candidate: PathBuf = Path(FIXTURE_ROOT) / "slots" / f"slot_{{idx}}" / "victim";
        \\        if candidate.exists(follow_symlinks: false) {{
        \\            chosen_slot = candidate;
        \\            break;
        \\        }}
        \\        idx += 1_usize;
        \\    }}
        \\    if chosen_slot.is_empty() {{
        \\        return false;
        \\    }}
        \\    if chosen_slot.remove_tree(missing_ok: false) is .Err(_) {{
        \\        return false;
        \\    }}
        \\    if chosen_slot.exists(follow_symlinks: false) {{
        \\        return false;
        \\    }}
        \\    if chosen_slot.remove_tree(missing_ok: false) is .Ok(_) {{
        \\        return false;
        \\    }}
        \\    if chosen_slot.remove_tree(missing_ok: true) is .Err(_) {{
        \\        return false;
        \\    }}
        \\    let protected_keep: PathBuf = Path(FIXTURE_ROOT) / "protected_target" / "keep.txt";
        \\    return (protected_keep.read_text() catch String.new()).as_str() == "survives-remove-tree";
        \\}}
        \\
        \\/| Verifies `Path.which` `BatBadBut` (`allow_scripts_on_windows`) and Go `ErrDot` (`allow_cwd_in_path`) guards.
        \\fn is_which_security_ok(): bool {{
        \\    let sandbox: TempDir = TempDir.create(parent: .Some(Path(FIXTURE_ROOT)), prefix: "which-")
        \\        catch return false;
        \\    let bin_dir: PathBuf = sandbox.path() / "bin";
        \\    let cwd_dir: PathBuf = sandbox.path() / "cwd_box";
        \\    if bin_dir.mkdir(parents: true) is .Err(_) or cwd_dir.mkdir(parents: true) is .Err(_) {{
        \\        sandbox.cleanup_silent();
        \\        return false;
        \\    }}
        \\    let exec_perms = FilePermissions {{
        \\        posix_mode: 0o755_u16,
        \\        readonly: false,
        \\        executable: true,
        \\    }};
        \\    let sep_s: str = if PATH_LIST_SEPARATOR == b';' => ";" else ":";
        \\    let bin_str: str = bin_dir.as_str() orelse {{
        \\        sandbox.cleanup_silent();
        \\        return false;
        \\    }};
        \\
        \\    @cfg(target.os == "windows")
        \\    {{
        \\        let script_only: PathBuf = bin_dir.as_path() / "deploy_hook.cmd";
        \\        let real_exe: PathBuf = bin_dir.as_path() / "corex_tool.exe";
        \\        let dot_exe: PathBuf = cwd_dir.as_path() / "sneaky_cwd.exe";
        \\        if script_only.write_in_place("@echo off\r\n", perms: exec_perms) is .Err(_)
        \\            or real_exe.write_in_place("MZ", perms: exec_perms) is .Err(_)
        \\            or dot_exe.write_in_place("MZ", perms: exec_perms) is .Err(_) {{
        \\            sandbox.cleanup_silent();
        \\            return false;
        \\        }}
        \\        // `BatBadBut` (`CVE-2024-24576`): `.cmd` refused when `allow_scripts_on_windows: false`:
        \\        if Path.which("deploy_hook", path_env: .Some(bin_str), allow_scripts_on_windows: false) is .Some(_) {{
        \\            sandbox.cleanup_silent();
        \\            return false;
        \\        }}
        \\        if Path.which("deploy_hook", path_env: .Some(bin_str), allow_scripts_on_windows: true) is .None {{
        \\            sandbox.cleanup_silent();
        \\            return false;
        \\        }}
        \\        if Path.which("corex_tool", path_env: .Some(bin_str)) is .None {{
        \\            sandbox.cleanup_silent();
        \\            return false;
        \\        }}
        \\    }}
        \\    @cfg(target.os != "windows")
        \\    {{
        \\        let real_bin: PathBuf = bin_dir.as_path() / "corex_tool";
        \\        let dot_bin: PathBuf = cwd_dir.as_path() / "sneaky_cwd";
        \\        if real_bin.write_in_place("#!/bin/sh\n", perms: exec_perms) is .Err(_)
        \\            or dot_bin.write_in_place("#!/bin/sh\n", perms: exec_perms) is .Err(_) {{
        \\            sandbox.cleanup_silent();
        \\            return false;
        \\        }}
        \\        if Path.which("corex_tool", path_env: .Some(bin_str)) is .None {{
        \\            sandbox.cleanup_silent();
        \\            return false;
        \\        }}
        \\    }}
        \\
        \\    // Go `ErrDot` (`CVE-2022-29804`): `""`, `"."`, `"./"`, `".\\"` rejected when `allow_cwd_in_path: false`:
        \\    let orig_cwd: PathBuf = Path.cwd() catch {{
        \\        sandbox.cleanup_silent();
        \\        return false;
        \\    }};
        \\    if Path.set_cwd(cwd_dir.as_path()) is .Err(_) {{
        \\        sandbox.cleanup_silent();
        \\        return false;
        \\    }}
        \\    let dot_path_env = String.fmt(f"{{sep_s}}.{{sep_s}}./{{sep_s}}.\\{{sep_s}}{{bin_str}}");
        \\    let blocked_dot: bool = Path.which(
        \\        "sneaky_cwd",
        \\        path_env: .Some(dot_path_env.as_str()),
        \\        allow_cwd_in_path: false,
        \\    ) is .None;
        \\    let allowed_dot: bool = Path.which(
        \\        "sneaky_cwd",
        \\        path_env: .Some(dot_path_env.as_str()),
        \\        allow_cwd_in_path: true,
        \\    ) is .Some(_);
        \\    Path.set_cwd(orig_cwd.as_path()) catch {{}};
        \\    let clean_ok: bool = sandbox.cleanup() is .Ok(_);
        \\    return clean_ok and blocked_dot and allowed_dot;
        \\}}
        \\
        \\// ---------------------------------------- MAIN -----------------------------------------
        \\pub fn main(): i32 {{
        \\    if not is_temp_walk_and_glob_ok() {{ return 1; }}
        \\    if not is_symlink_glob_and_remove_tree_ok() {{ return 2; }}
        \\    if not is_which_security_ok() {{ return 3; }}
        \\    return 0;
        \\}}
    ++ "\n",
        .{fixture_dir},
    );
    defer allocator.free(fs_gate_src);

    try assertFourTierDevAndReleasePass(allocator, io, "phase114f_gate3_fs", fs_gate_src);

    // Confirm on host disk that `protected_target/keep.txt` survived all 6 `remove_tree` link-unlinking runs:
    const surviving_bytes = try std.Io.Dir.cwd().readFileAlloc(io, keep_file, allocator, .limited(256));
    defer allocator.free(surviving_bytes);
    try std.testing.expectEqualStrings("survives-remove-tree", surviving_bytes);
}

test "test_phase114f_gate3_hermetic_sim_seed_replay_zero_host_artifacts" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const tmp_dir = try createIsolatedTmpDir(allocator, io, "gate3_sim_replay");
    defer cleanupIsolatedTmpDir(allocator, io, tmp_dir);

    // Dedicated empty host `TEMP`/`TMP`/`TMPDIR` watch directory so we can prove `0` host FS artifacts:
    const host_tmp_watch = try std.fmt.allocPrint(allocator, "{s}/host_tmp_watch", .{tmp_dir});
    defer allocator.free(host_tmp_watch);
    try std.Io.Dir.cwd().createDirPath(io, host_tmp_watch);

    var env_map = try initIsolatedEnvMap(allocator, io, tmp_dir);
    defer env_map.deinit();
    try env_map.put("TMPDIR", host_tmp_watch);
    try env_map.put("TEMP", host_tmp_watch);
    try env_map.put("TMP", host_tmp_watch);

    const sim_test_path = try std.fmt.allocPrint(allocator, "{s}/sim_std09_replay_test.cx", .{tmp_dir});
    defer allocator.free(sim_test_path);

    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = sim_test_path,
        .data =
        \\/# Hermetic `corex test --sim --seed=0x5EED_CAFE` `STD-09` VFS Determinism Probe
        \\/#
        \\/# Exercises `TempDir`, `TempFile`, directory trees, `walk`, `glob`, `remove_tree`, and `Path.which`
        \\/# inside `SimVfs` without creating a single host filesystem inode.
        \\
        \\use cx/fs.{FilePermissions, GlobIter, PATH_LIST_SEPARATOR, TempDir, TempFile, WalkIter};
        \\use cx/io.println;
        \\use cx/path.{Path, PathBuf};
        \\use cx/str.String;
        \\
        \\// ---------------------------------------- TESTS ----------------------------------------
        \\test "sim vfs tempdir tempfile walk glob remove_tree and which replay" {
        \\    let sim_cwd: PathBuf = Path.cwd() catch {
        \\        panic("sim Path.cwd failed");
        \\    };
        \\    assert(not sim_cwd.is_empty());
        \\    assert(Path.home() is .Some(_));
        \\    assert(Path.cache_dir() is .Some(_));
        \\    assert(not Path.temp_dir().is_empty());
        \\
        \\    let td: TempDir = TempDir.create(prefix: "sim-box-") catch {
        \\        panic("sim TempDir.create failed");
        \\    };
        \\    let td_name: str = td.path().name() orelse "";
        \\
        \\    var tf: TempFile = TempFile.create(
        \\        parent: .Some(td.path()),
        \\        prefix: "sim-f-",
        \\        suffix: ".stage",
        \\    ) catch {
        \\        td.cleanup_silent();
        \\        panic("sim TempFile.create failed");
        \\    };
        \\    let tf_name_copy = String.from_str(tf.path().name() orelse "");
        \\    tf.file_mut().write_all(b"sim-payload") catch {
        \\        tf.cleanup_silent();
        \\        td.cleanup_silent();
        \\        panic("sim TempFile write failed");
        \\    };
        \\    let dst_file: PathBuf = td.path() / "src" / "mod.cx";
        \\    (td.path() / "src").mkdir(parents: true) catch {
        \\        tf.cleanup_silent();
        \\        td.cleanup_silent();
        \\        panic("sim mkdir failed");
        \\    };
        \\    tf.persist_to(dst_file.as_path(), durability: .FastLocal) catch {
        \\        td.cleanup_silent();
        \\        panic("sim persist_to failed");
        \\    };
        \\    (td.path() / "src" / "extra.cx").write_atomic("pub fn extra_fn(): i32 => 2;") catch {
        \\        td.cleanup_silent();
        \\        panic("sim write_atomic failed");
        \\    };
        \\
        \\    var walker: WalkIter = td.path().walk(sort_entries: true) catch {
        \\        td.cleanup_silent();
        \\        panic("sim walk failed");
        \\    };
        \\    var walk_count = 0_usize;
        \\    while (walker.next() catch .None) is .Some(_) {
        \\        walk_count += 1_usize;
        \\    }
        \\    walker.close();
        \\    assert(walk_count == 3_usize);
        \\
        \\    var glob_it: GlobIter = td.path().glob("src/*.cx") catch {
        \\        td.cleanup_silent();
        \\        panic("sim glob failed");
        \\    };
        \\    var glob_count = 0_usize;
        \\    while (glob_it.next() catch .None) is .Some(g_entry) {
        \\        assert(g_entry.info.depth == 1_u16);
        \\        glob_count += 1_usize;
        \\    }
        \\    glob_it.close();
        \\    assert(glob_count == 2_usize);
        \\
        \\    // `Path.which` inside `SimVfs`:
        \\    let sim_bin: PathBuf = td.path() / "bin";
        \\    sim_bin.mkdir(parents: true) catch {
        \\        td.cleanup_silent();
        \\        panic("sim bin mkdir failed");
        \\    };
        \\    let exec_perms = FilePermissions {
        \\        posix_mode: 0o755_u16,
        \\        readonly: false,
        \\        executable: true,
        \\    };
        \\    @cfg(target.os == "windows")
        \\    let tool_path: PathBuf = sim_bin.as_path() / "sim_lld.exe";
        \\    @cfg(target.os != "windows")
        \\    let tool_path: PathBuf = sim_bin.as_path() / "sim_lld";
        \\    tool_path.write_in_place("ELF", perms: exec_perms) catch {
        \\        td.cleanup_silent();
        \\        panic("sim tool write failed");
        \\    };
        \\    let sep_s: str = if PATH_LIST_SEPARATOR == b';' => ";" else ":";
        \\    let path_override = String.fmt(f".{sep_s}{sim_bin.as_str() orelse ""}");
        \\    assert(
        \\        Path.which("sim_lld", path_env: .Some(path_override.as_str()), allow_cwd_in_path: false)
        \\            is .Some(_),
        \\    );
        \\
        \\    (td.path() / "src").remove_tree(missing_ok: false) catch {
        \\        td.cleanup_silent();
        \\        panic("sim remove_tree failed");
        \\    };
        \\    assert(not (td.path() / "src").exists());
        \\
        \\    println(f"SIM_STD09_DIGEST:{td_name}:{tf_name_copy.as_str()}");
        \\    td.cleanup() catch {
        \\        panic("sim TempDir.cleanup failed");
        \\    };
        \\}
        ++ "\n",
    });

    // Run twice with `--seed=0x5EED_CAFE` and once with `--seed=0xCAFE_114F`:
    var run_seed_a1 = try runCliCaptured(
        allocator,
        io,
        &env_map,
        &.{ "--color=never", "test", "--sim", "--seed=0x5EED_CAFE", sim_test_path },
    );
    defer run_seed_a1.deinit(allocator);
    if (run_seed_a1.exit_code != 0) {
        std.debug.print(
            "sim run A1 failed:\nstdout:\n{s}\nstderr:\n{s}\n",
            .{ run_seed_a1.stdout, run_seed_a1.stderr },
        );
    }
    try std.testing.expectEqual(@as(u8, 0), run_seed_a1.exit_code);

    var run_seed_a2 = try runCliCaptured(
        allocator,
        io,
        &env_map,
        &.{ "--color=never", "test", "--sim", "--seed=0x5EED_CAFE", sim_test_path },
    );
    defer run_seed_a2.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), run_seed_a2.exit_code);

    var run_seed_b = try runCliCaptured(
        allocator,
        io,
        &env_map,
        &.{ "--color=never", "test", "--sim", "--seed=0xCAFE_114F", sim_test_path },
    );
    defer run_seed_b.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), run_seed_b.exit_code);

    // Extract `SIM_STD09_DIGEST:<td_name>:<tf_name>` lines and assert bit-exact seed determinism:
    const marker = "SIM_STD09_DIGEST:";
    const pos_a1 = std.mem.indexOf(u8, run_seed_a1.stdout, marker) orelse return error.TestExpectedEqual;
    const end_a1 = std.mem.indexOfScalarPos(u8, run_seed_a1.stdout, pos_a1, '\n') orelse run_seed_a1.stdout.len;
    const digest_a1 = std.mem.trim(u8, run_seed_a1.stdout[pos_a1..end_a1], "\r\n ");

    const pos_a2 = std.mem.indexOf(u8, run_seed_a2.stdout, marker) orelse return error.TestExpectedEqual;
    const end_a2 = std.mem.indexOfScalarPos(u8, run_seed_a2.stdout, pos_a2, '\n') orelse run_seed_a2.stdout.len;
    const digest_a2 = std.mem.trim(u8, run_seed_a2.stdout[pos_a2..end_a2], "\r\n ");

    const pos_b = std.mem.indexOf(u8, run_seed_b.stdout, marker) orelse return error.TestExpectedEqual;
    const end_b = std.mem.indexOfScalarPos(u8, run_seed_b.stdout, pos_b, '\n') orelse run_seed_b.stdout.len;
    const digest_b = std.mem.trim(u8, run_seed_b.stdout[pos_b..end_b], "\r\n ");

    try std.testing.expectEqualStrings(digest_a1, digest_a2);
    try std.testing.expect(!std.mem.eql(u8, digest_a1, digest_b));

    // Verify `host_tmp_watch` (`TEMP`/`TMP`/`TMPDIR`) contains `0` host filesystem artifacts:
    var watch_dir = try std.Io.Dir.cwd().openDir(io, host_tmp_watch, .{ .iterate = true });
    defer watch_dir.close(io);
    var watch_it = watch_dir.iterate();
    var host_artifact_count: usize = 0;
    while (try watch_it.next(io)) |leaked_entry| {
        std.debug.print("Unexpected host artifact leaked during --sim: {s}\n", .{leaked_entry.name});
        host_artifact_count += 1;
    }
    try std.testing.expectEqual(@as(usize, 0), host_artifact_count);
}

// ----------- Gate 4: Wasm32 <10KB, PURE & corex doc -----------

test "test_phase114f_gate4_wasm32_freestanding_under_10kb_pure_caps_and_doc_parity" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const tmp_dir = try createIsolatedTmpDir(allocator, io, "gate4_wasm_pure_doc");
    defer cleanupIsolatedTmpDir(allocator, io, tmp_dir);
    var env_map = try initIsolatedEnvMap(allocator, io, tmp_dir);
    defer env_map.deinit();

    // [1] Freestanding `wasm32-unknown-freestanding` `< 10 KB` (`< 10,240 B`) zero-import `.wasm` gates:
    // Verify both CLI `corex build --release --target=wasm32-unknown-freestanding` and `-Oz` Profiles P1–P4
    // across `cx/path` (`Path`/`PathBuf`/`CompiledGlob`), `cx/encoding`, `cx/uri`, and `cx/diff`:
    const cli_wasm_src_path = try std.fmt.allocPrint(allocator, "{s}/cli_std09_pure.cx", .{tmp_dir});
    defer allocator.free(cli_wasm_src_path);
    const cli_wasm_out_path = try std.fmt.allocPrint(allocator, "{s}/cli_std09_pure.wasm", .{tmp_dir});
    defer allocator.free(cli_wasm_out_path);
    const p123_pure_src =
        \\/# Freestanding `wasm32` `cx/path` + `cx/encoding` + `cx/uri` `< 10 KB` Zero-Import Gate
        \\/#
        \\/# Verifies `Path`, `CompiledGlob`, `Hex`, `Base64`, and `Uri` link `0` host/WASI imports.
        \\
        \\use cx/encoding.{Base64, Hex};
        \\use cx/path.{CompiledGlob, Path};
        \\use cx/uri.Uri;
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\/| Freestanding Wasm entrypoint taking runtime `seed` so `-Oz` retains real pure logic.
        \\@export
        \\pub fn verify_pure_p123(seed: usize): i32 {
        \\    let choices: [str; 3] = ["src/mir/sast.cx", "src/hir/lower.cx", "src/lib.cx"];
        \\    let cand = Path(choices.get_copy(seed % 3_usize) orelse "src/lib.cx");
        \\    let glob_m = CompiledGlob.compile("src/**/*.cx") catch return 2;
        \\    if not glob_m.is_match(cand) or glob_m.can_descend_dir(Path("tests")) {
        \\        return 3;
        \\    }
        \\    var hex_dst: [u8; 4] = [0_u8; 4];
        \\    if (Hex.encode_into(b"\xca\xfe", &mut hex_dst) catch "") != "cafe" {
        \\        return 4;
        \\    }
        \\    var b64_dst: [u8; 4] = [0_u8; 4];
        \\    if Base64.decode_into("TR==", &mut b64_dst) != .Err(.NonCanonicalPaddingBits) {
        \\        return 5;
        \\    }
        \\    let parsed_u = Uri.parse("https://[2001:db8::1]:443/pkg;v=1?ok=1#top") catch return 6;
        \\    return if parsed_u.host() == .Some("2001:db8::1") and cand.len() > 0_usize => 0 else 7;
        \\}
    ++ "\n";

    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = cli_wasm_src_path, .data = p123_pure_src });
    {
        var wasm_cli = try runCliCaptured(
            allocator,
            io,
            &env_map,
            &.{
                "--color=never",
                "build",
                "--release",
                "--target=wasm32-unknown-freestanding",
                "-o",
                cli_wasm_out_path,
                cli_wasm_src_path,
            },
        );
        defer wasm_cli.deinit(allocator);
        if (wasm_cli.exit_code != 0) {
            std.debug.print("wasm32 CLI build stderr:\n{s}\n", .{wasm_cli.stderr});
        }
        try std.testing.expectEqual(@as(u8, 0), wasm_cli.exit_code);

        const cli_wasm_bytes = try std.Io.Dir.cwd().readFileAlloc(
            io,
            cli_wasm_out_path,
            allocator,
            .limited(64 * 1024),
        );
        defer allocator.free(cli_wasm_bytes);
        if (cli_wasm_bytes.len >= 10_240) {
            std.debug.print("wasm32 CLI build exceeded 10 KB: {d} B\n", .{cli_wasm_bytes.len});
        }
        try std.testing.expect(cli_wasm_bytes.len >= 8 and cli_wasm_bytes.len < 10_240);
        try std.testing.expectEqualSlices(
            u8,
            &.{ 0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00 },
            cli_wasm_bytes[0..8],
        );
        try std.testing.expect(!wasmHasAnyHostImports(cli_wasm_bytes));
    }

    // Compile all 4 `STD-09` §4.2 Gate #4 freestanding `-Oz` profiles (`P1` `cx/path` `Path`+`PathBuf`+`CompiledGlob`,
    // `P2` `cx/encoding`, `P3` `cx/uri`, and cumulative `P4` `cx/path`+`cx/encoding`+`cx/uri`+`cx/diff`):
    {
        var wasm_db = try CompilerDb.init(allocator);
        defer wasm_db.deinit();
        wasm_db.setTargetSpec(TargetSpec.WASM32_UNKNOWN_FREESTANDING);
        var wasm_vfs = VfsSourceMap.init(allocator, &wasm_db.interner);
        defer wasm_vfs.deinit(io);
        wasm_db.setVfsSourceMap(&wasm_vfs);
        const wasm_std = try mountStdCoreAndCxIntoDb(allocator, io, &wasm_db, &wasm_vfs, 10);

        const oz_profiles = [_]struct {
            name: []const u8,
            fid_raw: u32,
            max_bytes: usize,
            source: []const u8,
        }{
            .{
                .name = "p1_path_and_cox_glob",
                .fid_raw = 301,
                .max_bytes = 10_240,
                .source =
                \\/# Profile P1: Freestanding `wasm32` `Path` Dissection + Russ Cox `CompiledGlob` `< 10 KB` Gate
                \\/#
                \\/# Exercises `Path` dissection (`stem`, `suffix`, `parent`) and `CompiledGlob` with `0` imports.
                \\
                \\use cx/path.{CompiledGlob, Path};
                \\
                \\// ------------------------------------- PUBLIC API --------------------------------------
                \\/| Freestanding `cx/path` zero-heap probe.
                \\@export
                \\pub fn run_p1_path(seed: usize): usize {
                \\    let choices: [str; 3] = ["src/mir/mod.cx", "src/hir/mod.cx", "src/ast/mod.cx"];
                \\    let cand = Path(choices.get_copy(seed % 3_usize) orelse "src/mir/mod.cx");
                \\    let stem_n: usize = (cand.stem() orelse "").len();
                \\    let suf_ok: bool = cand.suffix() == ".cx";
                \\    let glob_m = CompiledGlob.compile("src/**/*.cx") catch return 0_usize;
                \\    return if suf_ok and glob_m.is_match(cand) and not glob_m.can_descend_dir(Path("tests")) => stem_n else 0_usize;
                \\}
                ++ "\n",
            },
            .{
                .name = "p2_encoding_hex_and_base64",
                .fid_raw = 302,
                .max_bytes = 10_240,
                .source =
                \\/# Profile P2: Freestanding `wasm32` Constant-Time `Hex` + Canonical `Base64` `< 10 KB` Gate
                \\/#
                \\/# Exercises `0 B`-LUT `Hex` and `RFC 4648` §3.5 canonical zero-pad-bit `Base64` (`0` imports).
                \\
                \\use cx/encoding.{Base64, Hex};
                \\
                \\// ------------------------------------- PUBLIC API --------------------------------------
                \\/| Freestanding `cx/encoding` zero-LUT probe.
                \\@export
                \\pub fn run_p2_encoding(): i32 {
                \\    var hex_dst: [u8; 4] = [0_u8; 4];
                \\    if (Hex.encode_into(b"\xca\xfe", &mut hex_dst) catch "") != "cafe" {
                \\        return 1;
                \\    }
                \\    var b64_dst: [u8; 4] = [0_u8; 4];
                \\    if Base64.decode_into("TR==", &mut b64_dst) != .Err(.NonCanonicalPaddingBits) {
                \\        return 2;
                \\    }
                \\    return if (Base64.decode_into("TQ==", &mut b64_dst) catch 0_usize) == 1_usize => 0 else 3;
                \\}
                ++ "\n",
            },
            .{
                .name = "p3_rfc3986_uri_parse",
                .fid_raw = 303,
                .max_bytes = 10_240,
                .source =
                \\/# Profile P3: Freestanding `wasm32` `CVE-2025-0938`-Hardened `RFC 3986` `Uri` `< 10 KB` Gate
                \\/#
                \\/# Exercises zero-copy `Uri.parse`, IPv6 bracket dissection, and port validation (`0` imports).
                \\
                \\use cx/uri.Uri;
                \\
                \\// ------------------------------------- PUBLIC API --------------------------------------
                \\/| Freestanding `cx/uri` probe.
                \\@export
                \\pub fn run_p3_uri(): i32 {
                \\    let parsed_u = Uri.parse("https://[2001:db8::1]:443/pkg;v=1?ok=1#top") catch return 1;
                \\    return if parsed_u.host() == .Some("2001:db8::1") and parsed_u.port() == .Some(443_u16) => 0 else 2;
                \\}
                ++ "\n",
            },
            .{
                .name = "p4_treeshake_all_pure_std09_imports",
                .fid_raw = 304,
                .max_bytes = 10_240,
                .source =
                \\/# Profile P4: Freestanding `wasm32` `use cx/{diff,encoding,path,uri}` `< 10 KB` Tree-Shaking Gate
                \\/#
                \\/# Verifies importing all four `STD-09` `PURE` modules emits `0` static initializers and stays `< 10 KB`.
                \\
                \\use cx/diff.DiffAlgorithm;
                \\use cx/encoding.{Base64, Hex};
                \\use cx/path.{CompiledGlob, Path};
                \\use cx/uri.Uri;
                \\
                \\// ------------------------------------- PUBLIC API --------------------------------------
                \\/| Freestanding `use cx/{diff,encoding,path,uri}` tree-shaking probe.
                \\@export
                \\pub fn run_p4_treeshake(seed: usize): i32 {
                \\    let alg = DiffAlgorithm.Histogram;
                \\    let cand = if seed % 2_usize == 0_usize => Path("src/mir/sast.cx") else Path("src/lib.cx");
                \\    let glob_m = CompiledGlob.compile("src/**/*.cx") catch return 2;
                \\    var hex_dst: [u8; 4] = [0_u8; 4];
                \\    let hex_ok: bool = (Hex.encode_into(b"\x11\x4f", &mut hex_dst) catch "") == "114f";
                \\    var b64_dst: [u8; 4] = [0_u8; 4];
                \\    let b64_ok: bool = Base64.decode_into("TR==", &mut b64_dst) == .Err(.NonCanonicalPaddingBits);
                \\    let uri_ok: bool = Uri.parse("https://corex.dev/p4") is .Ok(_);
                \\    return if alg == .Histogram and glob_m.is_match(cand) and hex_ok and b64_ok and uri_ok => 0 else 1;
                \\}
                ++ "\n",
            },
            .{
                .name = "p5_full_arena_diff_and_pathbuf_zero_imports",
                .fid_raw = 305,
                .max_bytes = 65_536,
                .source =
                \\/# Profile P5: Freestanding `wasm32` Full `diff_slices_in` + `PathBuf` + `Arena` Zero-Import Gate
                \\/#
                \\/# Verifies `diff_slices_in` (`Histogram` + `Myers` + `SwissTable`) and `PathBuf` `/` + `join_beneath`
                \\/# link `0` host/WASI imports and `0` `cx/fs` symbols on `wasm32-unknown-freestanding`.
                \\
                \\use cx/diff.diff_slices_in;
                \\use cx/encoding.{Base64, Hex};
                \\use cx/mem.Arena;
                \\use cx/path.{CompiledGlob, Path, PathBuf};
                \\use cx/uri.Uri;
                \\
                \\// ------------------------------------- PUBLIC API --------------------------------------
                \\/| Freestanding cumulative `STD-09` `PURE` probe with `Arena` + `SwissTable` + `PathBuf`.
                \\@export
                \\pub fn run_p5_full_std09(seed: u32): usize {
                \\    var arena = Arena.new();
                \\    let lhs: [u32; 4] = [1_u32, seed, 3_u32, 4_u32];
                \\    let rhs: [u32; 4] = [1_u32, seed +% 1_u32, 3_u32, 4_u32];
                \\    let ops_n: usize = diff_slices_in(&mut arena, lhs[0..4], rhs[0..4]).len();
                \\    let joined: PathBuf = Path("src") / "mir" / "mod.cx";
                \\    let jailed = Path("jail").join_beneath("sub/ok.cx") orelse PathBuf.new();
                \\    let hex_n: usize = Hex.encode_in(&mut arena, b"\x11\x4f").len();
                \\    let b64_n: usize = Base64.encode_in(&mut arena, b"cx").len();
                \\    let glob_m = CompiledGlob.compile("src/**/*.cx") catch {
                \\        arena.release();
                \\        return 0_usize;
                \\    };
                \\    let uri_ok: bool = Uri.parse("https://corex.dev/p5") is .Ok(_);
                \\    let score: usize = ops_n +% joined.len() +% jailed.len() +% hex_n +% b64_n
                \\        +% (if glob_m.is_match(joined.as_path()) and uri_ok => 1_usize else 0_usize);
                \\    arena.release();
                \\    return score;
                \\}
                ++ "\n",
            },
            .{
                .name = "p6_col_and_str_batteries_under_10kb",
                .fid_raw = 306,
                .max_bytes = 10_240,
                .source =
                \\/# Profile P6: Freestanding `wasm32` `STD-09` `cx/col` + `cx/str` Batteries `< 10 KB` Gate
                \\/#
                \\/# Exercises `chunk_by`, `dedup_by`, `binary_search_by_key`, `zip`, `partition`, `rpartition`,
                \\/# and `write_indented` with `0` host/WASI imports under `< 10,240 B`.
                \\
                \\use cx/col.{binary_search_by_key, chunk_by, dedup_by, zip};
                \\use cx/io.{SliceWriter, Writer};
                \\use cx/str.write_indented;
                \\
                \\// ------------------------------------- PUBLIC API --------------------------------------
                \\/| Freestanding `cx/col` and `cx/str` batteries probe.
                \\@export
                \\pub fn run_p6_col_str(seed: u32): usize {
                \\    var nums: [u32; 4] = [seed, seed, seed +% 2_u32, seed +% 4_u32];
                \\    let uniq_n: usize = dedup_by(&mut nums[0..4], |cand: &u32, kept: &mut u32|: bool => cand.* == kept.*);
                \\    let active: &[u32] = nums[0..uniq_n];
                \\    var chunks = chunk_by(active, |lhs: &u32, rhs: &u32|: bool => (lhs.* & 1_u32) == (rhs.* & 1_u32));
                \\    let first_run: usize = (chunks.next() orelse &[]).len();
                \\    let key_target: u32 = seed +% 2_u32;
                \\    let found_idx: usize = binary_search_by_key(active, &key_target, |val: &u32|: u32 => val.*)
                \\        catch 0_usize;
                \\    let weights: [u32; 3] = [1_u32, 2_u32, 3_u32];
                \\    var zipped = zip(active, weights[0..3]);
                \\    var acc = 0_usize;
                \\    while zipped.next() is .Some((lv, rw)) {
                \\        acc +%= (lv.* +% rw.*) as usize;
                \\    }
                \\    let (head, sep1, tail) = "k=v=2".partition("=");
                \\    let (rhead, sep2, rtail) = tail.rpartition("=");
                \\    var out_buf: [u8; 32] = [0_u8; 32];
                \\    var sw = SliceWriter.new(&mut out_buf);
                \\    var writer: Writer = sw.as_writer();
                \\    if write_indented(&mut writer, "a\nb", "> ") is .Err(_) {
                \\        return 0_usize;
                \\    }
                \\    return first_run +% found_idx +% acc +% head.len() +% sep1.len()
                \\        +% rhead.len() +% sep2.len() +% rtail.len() +% sw.written().len();
                \\}
                ++ "\n",
            },
        };

        for (oz_profiles) |prof| {
            const fid = FileId.fromInt(prof.fid_raw);
            const vpath = try std.fmt.allocPrint(allocator, "src/{s}.cx", .{prof.name});
            defer allocator.free(vpath);
            const wasm_out = try std.fmt.allocPrint(allocator, "{s}/{s}.wasm", .{ tmp_dir, prof.name });
            defer allocator.free(wasm_out);

            try mountUserSourceIntoDb(&wasm_db, &wasm_vfs, fid, vpath, prof.source);
            var wasm_sink = DiagnosticSink.init(allocator);
            defer wasm_sink.deinit();
            var art = wasm_db.compileModuleArtifact(
                fid,
                .{
                    .tier_b_llvm = .{
                        .target = TargetSpec.WASM32_UNKNOWN_FREESTANDING,
                        .opt_level = .release_small_oz,
                        .is_release_mode = true,
                    },
                },
                .{
                    .module_name = prof.name,
                    .artifact_kind = .executable,
                    .output_path = wasm_out,
                    .extra_file_ids = wasm_std.asSlice(),
                    .io = io,
                    .diagnostic_sink = &wasm_sink,
                },
            ) catch |compile_err| {
                dumpDiagnostics(prof.name, &wasm_sink);
                return compile_err;
            };
            defer art.deinit(allocator);

            const wasm_bytes = try std.Io.Dir.cwd().readFileAlloc(
                io,
                wasm_out,
                allocator,
                .limited(64 * 1024),
            );
            defer allocator.free(wasm_bytes);
            try std.testing.expect(wasm_bytes.len >= 8);
            try std.testing.expectEqualSlices(
                u8,
                &.{ 0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00 },
                wasm_bytes[0..8],
            );
            if (wasm_bytes.len >= prof.max_bytes) {
                std.debug.print(
                    "wasm32 `{s}` exceeded {d} B budget: {d} B\n",
                    .{ prof.name, prof.max_bytes, wasm_bytes.len },
                );
            }
            try std.testing.expect(wasm_bytes.len < prof.max_bytes);
            try std.testing.expect(!wasmHasAnyHostImports(wasm_bytes));

            for ([_][]const u8{ "wasi_snapshot_preview1", "TempDir", "TempFile", "WalkIter", "FsWatcher" }) |dead_fs| {
                try std.testing.expect(std.mem.indexOf(u8, wasm_bytes, dead_fs) == null);
            }
        }
    }

    // [2] Assert `EffectCapabilityMask == 0x0000` (`PURE`) across `cx/path`, `cx/diff`, `cx/encoding`, & `cx/uri`:
    {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setTargetSpec(TargetSpec.host());
        db.setSastStrict(true);

        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        db.setVfsSourceMap(&vfs_map);

        const std_bundle = try mountStdCoreAndCxIntoDb(allocator, io, &db, &vfs_map, 1);
        const pure_mod_paths = [_][]const u8{
            "stdlib/cx/path.cx",
            "stdlib/cx/diff.cx",
            "stdlib/cx/encoding.cx",
            "stdlib/cx/uri.cx",
        };
        const forbidden_cap_bits: u16 = EffectCapabilityMask.LOCKFILE_CAP_BITS;

        for (pure_mod_paths) |pure_path| {
            var target_fid: FileId = .none;
            for (STD_CORE_MODULES, 0..) |cand_path, idx| {
                if (std.mem.eql(u8, cand_path, pure_path)) {
                    target_fid = std_bundle.storage[idx];
                    break;
                }
            }
            try std.testing.expect(!target_fid.isNone());

            const tree = try db.extractItemTree(target_fid);
            const entries = try allocator.dupe(corex.ItemTreeEntry, tree.entries);
            defer allocator.free(entries);

            for (entries) |entry| {
                _ = try db.typecheckBody(entry.def_id);
                _ = try db.lowerDefHir(entry.def_id);
                const sast_art = try db.verifySastMir(entry.def_id);
                try std.testing.expect(sast_art.is_verified_sound);

                // Inline `test` / `bench` blocks are test-only harnesses (excluded from runtime module caps):
                if (entry.kind == .test_decl or entry.kind == .bench_decl) continue;

                const raw_caps: u16 = sast_art.summary.inferred_effects_bits & 0x0FFF;
                if ((raw_caps & forbidden_cap_bits) != 0) {
                    std.debug.print(
                        "Impure capability bits 0x{x:0>4} in `{s}` def={d} ({s} `{s}`)\n",
                        .{
                            raw_caps,
                            pure_path,
                            entry.def_id.asInt(),
                            @tagName(entry.kind),
                            entry.name_text,
                        },
                    );
                }
                try std.testing.expectEqual(@as(u16, 0x0000), raw_caps & forbidden_cap_bits);

                // Single-function items (`entry.kind == .fn_decl`; `.impl_block` unions across methods):
                if (entry.kind == .fn_decl) {
                    const contracts = corex.mir_sast.FnContractScratchMask.fromBits(
                        sast_art.summary.contracts_scratch_bits,
                    );
                    if (contracts.has_no_alloc) {
                        try std.testing.expectEqual(@as(u16, 0x0000), raw_caps & EffectCapabilityMask.ALLOC_BIT);
                    }
                    if (contracts.has_no_panic) {
                        try std.testing.expectEqual(@as(u16, 0x0000), raw_caps & EffectCapabilityMask.MAY_PANIC_BIT);
                    }
                    if (contracts.has_no_block) {
                        try std.testing.expectEqual(@as(u16, 0x0000), raw_caps & EffectCapabilityMask.BLOCKING_BITS);
                    }
                }
            }

            // Also verify individual `impl` method summaries in `db.sast_sym_summaries`:
            const live_tree = try db.extractItemTree(target_fid);
            var sym_i: u32 = 0;
            while (sym_i < db.symbol_table.countSymbols()) : (sym_i += 1) {
                const sym_rec = db.symbol_table.getSymbol(corex.symbol_resolver.SymbolIndex.fromInt(sym_i)).*;
                if (sym_rec.decl_span.file_id != target_fid) continue;
                if (!sym_rec.def_id.isNone()) {
                    if (live_tree.getEntry(sym_rec.def_id)) |own_e| {
                        if (own_e.kind == .test_decl or own_e.kind == .bench_decl) continue;
                    }
                }
                if (!sym_rec.owner_def_id.isNone()) {
                    if (live_tree.getEntry(sym_rec.owner_def_id)) |own_e| {
                        if (own_e.kind == .test_decl or own_e.kind == .bench_decl) continue;
                    }
                }
                const method_sum = db.sast_sym_summaries.get(sym_i) orelse continue;
                const method_caps: u16 = method_sum.inferred_effects_bits & 0x0FFF;
                try std.testing.expectEqual(@as(u16, 0x0000), method_caps & forbidden_cap_bits);
                const m_contracts = corex.mir_sast.FnContractScratchMask.fromBits(method_sum.contracts_scratch_bits);
                if (m_contracts.has_no_alloc) {
                    try std.testing.expectEqual(@as(u16, 0x0000), method_caps & EffectCapabilityMask.ALLOC_BIT);
                }
                if (m_contracts.has_no_panic) {
                    try std.testing.expectEqual(@as(u16, 0x0000), method_caps & EffectCapabilityMask.MAY_PANIC_BIT);
                }
                if (m_contracts.has_no_block) {
                    try std.testing.expectEqual(@as(u16, 0x0000), method_caps & EffectCapabilityMask.BLOCKING_BITS);
                }
            }
        }

        // Also verify `corex check --caps` reports `[] (pure)` on a user module calling all 4 `PURE` modules:
        const pure_probe_path = try std.fmt.allocPrint(allocator, "{s}/pure_caps_probe.cx", .{tmp_dir});
        defer allocator.free(pure_probe_path);
        try std.Io.Dir.cwd().writeFile(io, .{
            .sub_path = pure_probe_path,
            .data =
            \\/# `corex check --caps` Pure-Module Verification Probe
            \\/#
            \\/# Exercises `cx/path`, `cx/diff`, `cx/encoding`, and `cx/uri` with zero OS capabilities.
            \\
            \\use cx/diff.{diff_slices_in, unified_diff_in};
            \\use cx/encoding.{Base64, Hex};
            \\use cx/mem.Arena;
            \\use cx/path.{CompiledGlob, Path};
            \\use cx/uri.Uri;
            \\
            \\// ------------------------------------- PUBLIC API --------------------------------------
            \\/| Pure predicate calling `Path`, `CompiledGlob`, `diff_slices_in`, `Hex`, `Base64`, and `Uri`.
            \\pub fn is_pure_std09_ok(): bool {
            \\    var arena = Arena.new();
            \\    defer arena.release();
            \\    let jailed = Path("src").join_beneath("lib.cx") orelse return false;
            \\    let glob_m = CompiledGlob.compile("src/*.cx") catch return false;
            \\    let s1: &[u8] = b"\x01\x02";
            \\    let s2: &[u8] = b"\x01\x03";
            \\    let ops_n = diff_slices_in(&mut arena, s1, s2).len();
            \\    let udiff_n = unified_diff_in(&mut arena, "a\n", "b\n").len();
            \\    var hex_dst: [u8; 4] = [0_u8; 4];
            \\    let hex_s = Hex.encode_into(b"\x11\x4f", &mut hex_dst) catch return false;
            \\    var b64_dst: [u8; 4] = [0_u8; 4];
            \\    let b64_n = Base64.decode_into("TQ==", &mut b64_dst) catch return false;
            \\    let parsed_u = Uri.parse("https://corex.dev/std09") catch return false;
            \\    return glob_m.is_match(jailed.as_path())
            \\        and ops_n > 0_usize
            \\        and udiff_n > 0_usize
            \\        and hex_s == "114f"
            \\        and b64_n == 1_usize
            \\        and parsed_u.scheme() == .Some("https");
            \\}
            ++ "\n",
        });

        var caps_cli = try runCliCaptured(
            allocator,
            io,
            &env_map,
            &.{ "--color=never", "check", "--caps", pure_probe_path },
        );
        defer caps_cli.deinit(allocator);
        if (caps_cli.exit_code != 0) {
            std.debug.print("check --caps stderr:\n{s}\n", .{caps_cli.stderr});
        }
        try std.testing.expectEqual(@as(u8, 0), caps_cli.exit_code);
        try std.testing.expect(std.mem.indexOf(u8, caps_cli.stdout, "(pure)") != null);

        // [2b] `[D-02]` `DR-17` `PURE` package capability gate (`allow_caps = []`, denying `fs` and `env`):
        // Compiles `cx/{path,diff,encoding,uri}` with `0` diagnostics, while rejecting `read_text`, `walk`,
        // `TempDir.create`, `Path.cwd`, and `Path.which` with `E0324`:
        db.setPackageGraphMounted(true);
        const sandbox_pkg = corex.PackageId.fromInt(2);
        const sandbox_fid = FileId.fromInt(900);
        try db.setFilePackageId(sandbox_fid, sandbox_pkg);
        try db.setFilePath(sandbox_fid, "deps/pure_std09_pkg/src/lib.cx");
        try db.registerPackageRootFile(sandbox_pkg, sandbox_fid);

        const pure_dep_allow_bits: u16 = 0x0FFF & ~EffectCapabilityMask.LOCKFILE_CAP_BITS;
        try db.setPackageCapPolicy(sandbox_pkg, .{
            .package_name = "pure-std09-dep@1.0.0",
            .policy_span = corex.Span.init(sandbox_fid, 0, 16),
            .allowed_caps = EffectCapabilityMask.fromBits(pure_dep_allow_bits),
            .is_third_party_dependency = true,
            .enforcement_scope = .surface,
        });

        var pkg_files_map: std.AutoHashMapUnmanaged(corex.PackageId, []const FileId) = .empty;
        defer pkg_files_map.deinit(allocator);
        try pkg_files_map.put(allocator, sandbox_pkg, &.{sandbox_fid});

        const pure_pkg_ok_src =
            \\/# Sandboxed `allow_caps = []` (`PURE`) Third-Party Package Using `cx/{path,diff,encoding,uri}`
            \\
            \\use cx/diff.diff_slices_in;
            \\use cx/encoding.Base64;
            \\use cx/mem.Arena;
            \\use cx/path.{CompiledGlob, Path};
            \\use cx/uri.Uri;
            \\
            \\/| Exercises pure lexical path, glob, diff, Base64, and URI APIs under `allow_caps = []`.
            \\pub fn run_pure_dep(): bool {
            \\    var arena = Arena.new();
            \\    defer arena.release();
            \\    let joined = Path("a") / "b";
            \\    let glob_m = CompiledGlob.compile("*.cx") catch return false;
            \\    let jailed = Path("a").join_beneath("b") orelse return false;
            \\    let s1: &[u8] = b"ab";
            \\    let s2: &[u8] = b"ac";
            \\    let ops = diff_slices_in(&mut arena, s1, s2);
            \\    let b64 = Base64.encode(b"cx");
            \\    let parsed = Uri.parse("https://corex.dev/std09") catch return false;
            \\    return joined.as_path() == jailed.as_path()
            \\        and glob_m.is_match(Path("lib.cx"))
            \\        and not ops.is_empty()
            \\        and b64.as_str() == "Y3g="
            \\        and parsed.scheme() == .Some("https");
            \\}
        ++ "\n";

        _ = try db.setInput(sandbox_fid, pure_pkg_ok_src, .low);
        try db.discoverAndMountReachableUseGraph(&.{sandbox_fid}, .{
            .io = null,
            .vfs_map = &vfs_map,
        });
        var pure_body_sink = DiagnosticSink.init(allocator);
        defer pure_body_sink.deinit();
        try collectReachableAndActiveDiagnostics(allocator, &db, sandbox_fid, std_bundle.asSlice(), &pure_body_sink);
        if (pure_body_sink.diagnostics.items.len != 0) {
            dumpDiagnostics("d02_pure_pkg_ok_body", &pure_body_sink);
        }
        try std.testing.expectEqual(@as(usize, 0), pure_body_sink.diagnostics.items.len);

        var pure_cap_sink = DiagnosticSink.init(allocator);
        defer pure_cap_sink.deinit();
        const pure_cap_reports = try db.verifyWorkspaceCapabilitySandbox(
            allocator,
            &.{sandbox_pkg},
            &pkg_files_map,
            &.{},
            &pure_cap_sink,
        );
        defer allocator.free(pure_cap_reports);
        if (pure_cap_sink.diagnostics.items.len != 0) {
            dumpDiagnostics("d02_pure_pkg_ok_caps", &pure_cap_sink);
        }
        try std.testing.expectEqual(@as(usize, 0), pure_cap_sink.diagnostics.items.len);

        const denied_fs_env_cases = [_]struct {
            label: []const u8,
            source: []const u8,
        }{
            .{
                .label = "e0324_deny_path_read_text",
                .source =
                \\/# Denied `fs` read probe
                \\use cx/fs.{FsError, Path};
                \\use cx/str.String;
                \\/| Reads text without `fs` capability.
                \\pub fn bad_read_text(): String!FsError => Path("a").read_text();
                ++ "\n",
            },
            .{
                .label = "e0324_deny_path_walk",
                .source =
                \\/# Denied `fs` walk probe
                \\use cx/fs.Path;
                \\/| Walks a directory without `fs` capability.
                \\pub fn bad_walk() {
                \\    match Path("a").walk() {
                \\        .Ok(walker) => walker.close(),
                \\        .Err(_) => {},
                \\    }
                \\}
                ++ "\n",
            },
            .{
                .label = "e0324_deny_temp_dir_create",
                .source =
                \\/# Denied `fs` + `env` `TempDir` probe
                \\use cx/fs.TempDir;
                \\/| Creates a temporary directory without `fs`/`env` capabilities.
                \\pub fn bad_tempdir() {
                \\    match TempDir.create() {
                \\        .Ok(td) => td.cleanup_silent(),
                \\        .Err(_) => {},
                \\    }
                \\}
                ++ "\n",
            },
            .{
                .label = "e0324_deny_path_cwd",
                .source =
                \\/# Denied `env` + `fs` `Path.cwd` probe
                \\use cx/fs.{FsError, Path, PathBuf};
                \\/| Queries current directory without `env`/`fs` capabilities.
                \\pub fn bad_cwd(): PathBuf!FsError => Path.cwd();
                ++ "\n",
            },
            .{
                .label = "e0324_deny_path_which",
                .source =
                \\/# Denied `env` + `fs` `Path.which` probe
                \\use cx/fs.{Path, PathBuf};
                \\/| Resolves executable on `$PATH` without `env`/`fs` capabilities.
                \\pub fn bad_which(): PathBuf? => Path.which("lld");
                ++ "\n",
            },
        };

        for (denied_fs_env_cases) |denied_case| {
            _ = try db.setInput(sandbox_fid, denied_case.source, .low);
            try db.discoverAndMountReachableUseGraph(&.{sandbox_fid}, .{
                .io = io,
                .vfs_map = &vfs_map,
            });
            var body_check_sink = DiagnosticSink.init(allocator);
            defer body_check_sink.deinit();
            try collectReachableAndActiveDiagnostics(
                allocator,
                &db,
                sandbox_fid,
                std_bundle.asSlice(),
                &body_check_sink,
            );
            if (body_check_sink.diagnostics.items.len != 0) {
                dumpDiagnostics(denied_case.label, &body_check_sink);
            }
            try std.testing.expectEqual(@as(usize, 0), body_check_sink.diagnostics.items.len);

            var denied_sink = DiagnosticSink.init(allocator);
            defer denied_sink.deinit();
            const denied_reports = try db.verifyWorkspaceCapabilitySandbox(
                allocator,
                &.{sandbox_pkg},
                &pkg_files_map,
                &.{},
                &denied_sink,
            );
            defer allocator.free(denied_reports);
            if (!sinkHasCode(&denied_sink, .e0324_package_capability_violation)) {
                std.debug.print("[{s}] missing E0324 (diag_count={d})\n", .{
                    denied_case.label,
                    denied_sink.diagnostics.items.len,
                });
                dumpDiagnostics(denied_case.label, &denied_sink);
            }
            try std.testing.expect(sinkHasCode(&denied_sink, .e0324_package_capability_violation));
        }
    }

    // [3] `corex doc` parity across `cx/path.Path` (cross-file `uri.cx` + `fs.cx` `impl` methods & `@constructor`),
    // `cx/diff`, `cx/encoding`, `cx/uri`, and `--llm-guide` (`EMBEDDED_LLM_GUIDE_DEFLATE.len <= 4,096 B`):
    try std.testing.expect(corex.EMBEDDED_LLM_GUIDE_DEFLATE.len <= 4096);

    {
        var guide_cli = try runCliCaptured(
            allocator,
            io,
            &env_map,
            &.{ "--color=never", "doc", "--llm-guide" },
        );
        defer guide_cli.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), guide_cli.exit_code);
        try std.testing.expect(std.mem.indexOf(u8, guide_cli.stdout, "Path(") != null);
    }

    {
        var doc_path = try runCliCaptured(
            allocator,
            io,
            &env_map,
            &.{ "--color=never", "doc", "--format=json", "cx/path.Path" },
        );
        defer doc_path.deinit(allocator);
        if (doc_path.exit_code != 0) {
            std.debug.print("doc cx/path.Path stderr:\n{s}\n", .{doc_path.stderr});
        }
        try std.testing.expectEqual(@as(u8, 0), doc_path.exit_code);
        // Must surface `@constructor` (`"kind":"constructor"`) + lexical `path.cx` methods +
        // cross-file `uri.cx` & `fs.cx` `impl` methods:
        for ([_][]const u8{
            "cx/path.Path.Path",
            "join_beneath",
            "from_file_uri",
            "to_file_uri",
            "read_text",
            "write_atomic",
            "walk",
            "glob",
            "remove_tree",
            "which",
        }) |expected_member| {
            if (std.mem.indexOf(u8, doc_path.stdout, expected_member) == null) {
                std.debug.print(
                    "doc cx/path.Path missing `{s}` in:\n{s}\n",
                    .{ expected_member, doc_path.stdout },
                );
            }
            try std.testing.expect(std.mem.indexOf(u8, doc_path.stdout, expected_member) != null);
        }

        var doc_ctor = try runCliCaptured(
            allocator,
            io,
            &env_map,
            &.{ "--color=never", "doc", "--format=json", "cx/path.Path.Path" },
        );
        defer doc_ctor.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), doc_ctor.exit_code);
        try std.testing.expect(std.mem.indexOf(u8, doc_ctor.stdout, "\"kind\":\"constructor\"") != null);
    }

    const doc_module_checks = [_]struct {
        query: []const u8,
        expected_symbol: []const u8,
    }{
        .{ .query = "cx/path", .expected_symbol = "CompiledGlob" },
        .{ .query = "cx/diff", .expected_symbol = "diff_slices_in" },
        .{ .query = "cx/encoding", .expected_symbol = "Base64" },
        .{ .query = "cx/uri", .expected_symbol = "percent_decode_in" },
    };
    for (doc_module_checks) |chk| {
        var mod_doc = try runCliCaptured(
            allocator,
            io,
            &env_map,
            &.{ "--color=never", "doc", "--format=json", chk.query },
        );
        defer mod_doc.deinit(allocator);
        if (mod_doc.exit_code != 0) {
            std.debug.print("doc `{s}` stderr:\n{s}\n", .{ chk.query, mod_doc.stderr });
        }
        try std.testing.expectEqual(@as(u8, 0), mod_doc.exit_code);
        try std.testing.expect(std.mem.indexOf(u8, mod_doc.stdout, chk.expected_symbol) != null);
    }
}

// ---------------- Gate 5: LSP & IDE Resilience ----------------

test "test_phase114f_lsp_path_constructor_slash_hover_def_completion_colocated_rename_and_didchange" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{});
    defer session.deinit();
    session.bindInternalPointers();

    const doc_uri = "file:///workspace/src/std09_lsp_probe.cx";
    const str_only_uri = "file:///workspace/src/bare_str_completion.cx";
    const doc_src =
        \\/# Phase 11.4f (`STD-09`) LSP Verification Fixture
        \\/#
        \\/# Exercises `@constructor Path`, module-qualified `path.Path` / `cx.path.Path`,
        \\/# sealed `/` & `/=`, cross-file `Path` completions, and co-located `@constructor` `F2` rename.
        \\
        \\use cx/fs;
        \\use cx/path & .{Path, PathBuf};
        \\use cx/uri;
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Workspace route handle paired with a top-level `@constructor` function.
        \\@derive(Copy, Clone)
        \\pub struct Route {
        \\    /| Underlying route text.
        \\    pub raw: str,
        \\}
        \\
        \\/| Collision sentinel struct verifying `E0408` `.type_ns` hygiene during `@constructor` rename.
        \\pub struct TakenRoute {
        \\    /| Placeholder byte.
        \\    pub tag: u8,
        \\}
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\/| Constructs a [Route] value via top-level `@constructor` syntax.
        \\@constructor @no_alloc @no_panic @must_use
        \\pub fn Route(raw: str, /): Route => Route { raw };
        \\
        \\/| Exercises `Path`, `path.Path`, `cx.path.Path`, `/` (`join` + `join_owned`), `/=`, and `Route`.
        \\pub fn inspect_paths(seed: Route, /): usize {
        \\    let chained: PathBuf = Path("src") / "mir" / "sast.cx";
        \\    let mod_p: Path = path.Path("stdlib");
        \\    let root_p: Path = cx.path.Path("core");
        \\    var acc: PathBuf = mod_p / root_p;
        \\    acc /= "lib.cx";
        \\    let interp = f"{Path("pkg") / "mod.cx"}";
        \\    let parts = "a:b".partition(":");
        \\    let exists_flag = fs.Path("src").exists();
        \\    let parsed_uri = uri.Uri.parse("file:///a");
        \\    let built: Route = Route(seed.raw);
        \\    _ = exists_flag;
        \\    _ = parsed_uri.ok();
        \\    return chained.len() + acc.len() + interp.len() + parts.0.len() + built.raw.len();
        \\}
    ++ "\n";

    // [1] Turn 1: `initialize`, `initialized`, `didOpen`, `semanticTokens/full` (`id=2`), & `documentSymbol` (`id=3`):
    var turn1_in: std.ArrayListUnmanaged(u8) = .empty;
    defer turn1_in.deinit(allocator);
    try appendLspFrame(
        allocator,
        &turn1_in,
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":" ++
            "{\"processId\":null,\"rootUri\":\"file:///workspace\",\"capabilities\":{}}}",
    );
    try appendLspFrame(
        allocator,
        &turn1_in,
        "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}",
    );
    {
        var open_msg = std.Io.Writer.Allocating.init(allocator);
        defer open_msg.deinit();
        try open_msg.writer.writeAll(
            "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{\"textDocument\":{\"uri\":",
        );
        try writeEscapedLspJsonString(&open_msg.writer, doc_uri);
        try open_msg.writer.writeAll(",\"languageId\":\"corex\",\"version\":1,\"text\":");
        try writeEscapedLspJsonString(&open_msg.writer, doc_src);
        try open_msg.writer.writeAll("}}}");
        try appendLspFrame(allocator, &turn1_in, open_msg.written());
    }
    try appendLspFrame(
        allocator,
        &turn1_in,
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/semanticTokens/full\"," ++
            "\"params\":{\"textDocument\":{\"uri\":\"file:///workspace/src/std09_lsp_probe.cx\"}}}",
    );
    try appendLspFrame(
        allocator,
        &turn1_in,
        "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/documentSymbol\"," ++
            "\"params\":{\"textDocument\":{\"uri\":\"file:///workspace/src/std09_lsp_probe.cx\"}}}",
    );

    var turn1_out = try runLspTranscript(allocator, &session, turn1_in.items);
    defer turn1_out.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), turn1_out.exit_code);
    for (turn1_out.frames) |frame| {
        if (std.mem.indexOf(u8, frame, "\"method\":\"textDocument/publishDiagnostics\"") != null) {
            if (std.mem.indexOf(u8, frame, "\"diagnostics\":[]") == null) {
                std.debug.print("Unexpected LSP diagnostics on doc_src:\n{s}\n", .{frame});
            }
            try std.testing.expect(std.mem.indexOf(u8, frame, "\"diagnostics\":[]") != null);
        }
    }

    // Verify `SEM_TOK_STRUCT` (`2`) on `Path("src")`, `path.Path`, `cx.path.Path`, `f"{Path(…)}"`, & `Route(…)`:
    const sem_frame = findLspResponseFrameById(turn1_out.frames, 2) orelse return error.TestUnexpectedResult;
    var parsed_sem = try std.json.parseFromSlice(std.json.Value, allocator, sem_frame, .{});
    defer parsed_sem.deinit();
    const sem_result_obj = parsed_sem.value.object.get("result").?.object;
    const prev_res_id = sem_result_obj.get("resultId").?.string;
    const sem_data = sem_result_obj.get("data").?.array.items;

    const bare_path_pos = locateLspLineCol(doc_src, "Path(\"src\")", 0);
    const mod_path_pos = locateLspLineCol(doc_src, "path.Path(\"stdlib\")", "path.".len);
    const root_path_pos = locateLspLineCol(doc_src, "cx.path.Path(\"core\")", "cx.path.".len);
    const hole_path_pos = locateLspLineCol(doc_src, "Path(\"pkg\")", 0);
    const route_call_pos = locateLspLineCol(doc_src, "Route(seed.raw)", 0);

    try std.testing.expectEqual(@as(?u32, 2), findSemanticTokenTypeAt(sem_data, bare_path_pos, 4));
    try std.testing.expectEqual(@as(?u32, 2), findSemanticTokenTypeAt(sem_data, mod_path_pos, 4));
    try std.testing.expectEqual(@as(?u32, 2), findSemanticTokenTypeAt(sem_data, root_path_pos, 4));
    try std.testing.expectEqual(@as(?u32, 2), findSemanticTokenTypeAt(sem_data, hole_path_pos, 4));
    try std.testing.expectEqual(@as(?u32, 2), findSemanticTokenTypeAt(sem_data, route_call_pos, 5));

    // Verify `documentSymbol` emits both `Route` `Struct` (`kind = 23`) and `Route` `Constructor` (`kind = 9`):
    const doc_sym_frame = findLspResponseFrameById(turn1_out.frames, 3) orelse return error.TestUnexpectedResult;
    try std.testing.expect(std.mem.indexOf(u8, doc_sym_frame, "\"name\":\"Route\",\"kind\":23") != null);
    try std.testing.expect(std.mem.indexOf(u8, doc_sym_frame, "\"name\":\"Route\",\"kind\":9") != null);

    // [2] Turn 2: Hover & Definition on `@constructor Path`, first `/` (`join`), second `/` (`join_owned`),
    // `f"…"` hole `/`, and `/=` (`push`), plus `prepareRename` & `rename` (`Route` -> `Endpoint` + collision):
    const first_slash_pos = locateLspLineCol(doc_src, "Path(\"src\") / \"mir\"", "Path(\"src\") ".len);
    const second_slash_pos = locateLspLineCol(doc_src, "/ \"sast.cx\"", 0);
    const hole_slash_pos = locateLspLineCol(doc_src, "Path(\"pkg\") / \"mod.cx\"", "Path(\"pkg\") ".len);
    const slash_eq_pos = locateLspLineCol(doc_src, "acc /= \"lib.cx\"", "acc ".len);

    var turn2_in: std.ArrayListUnmanaged(u8) = .empty;
    defer turn2_in.deinit(allocator);
    for ([_]struct { id_base: u32, pos: LspLineCol }{
        .{ .id_base = 10, .pos = mod_path_pos },
        .{ .id_base = 12, .pos = first_slash_pos },
        .{ .id_base = 14, .pos = second_slash_pos },
        .{ .id_base = 16, .pos = slash_eq_pos },
        .{ .id_base = 18, .pos = hole_slash_pos },
    }) |probe| {
        const hover_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/hover\",\"params\":" ++
                "{{\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ probe.id_base, doc_uri, probe.pos.line, probe.pos.character },
        );
        defer allocator.free(hover_req);
        try appendLspFrame(allocator, &turn2_in, hover_req);

        const def_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/definition\",\"params\":" ++
                "{{\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ probe.id_base + 1, doc_uri, probe.pos.line, probe.pos.character },
        );
        defer allocator.free(def_req);
        try appendLspFrame(allocator, &turn2_in, def_req);
    }

    for ([_]struct { id: u32, method: []const u8, extra_json: []const u8 }{
        .{ .id = 20, .method = "textDocument/prepareRename", .extra_json = "" },
        .{ .id = 21, .method = "textDocument/rename", .extra_json = ",\"newName\":\"TakenRoute\"" },
        .{ .id = 22, .method = "textDocument/rename", .extra_json = ",\"newName\":\"Endpoint\"" },
    }) |ren_req| {
        const body = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"{s}\",\"params\":" ++
                "{{\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}{s}}}}}",
            .{
                ren_req.id,
                ren_req.method,
                doc_uri,
                route_call_pos.line,
                route_call_pos.character,
                ren_req.extra_json,
            },
        );
        defer allocator.free(body);
        try appendLspFrame(allocator, &turn2_in, body);
    }

    var turn2_out = try runLspTranscript(allocator, &session, turn2_in.items);
    defer turn2_out.deinit(allocator);

    try std.testing.expect(std.mem.indexOf(u8, findLspResponseFrameById(turn2_out.frames, 10).?, "fn Path") != null);
    try std.testing.expect(std.mem.indexOf(u8, findLspResponseFrameById(turn2_out.frames, 11).?, "stdlib/cx/path.cx") != null);
    try std.testing.expect(std.mem.indexOf(u8, findLspResponseFrameById(turn2_out.frames, 12).?, "fn join") != null);
    try std.testing.expect(std.mem.indexOf(u8, findLspResponseFrameById(turn2_out.frames, 13).?, "stdlib/cx/path.cx") != null);
    try std.testing.expect(std.mem.indexOf(u8, findLspResponseFrameById(turn2_out.frames, 14).?, "fn join_owned") != null);
    try std.testing.expect(std.mem.indexOf(u8, findLspResponseFrameById(turn2_out.frames, 15).?, "stdlib/cx/path.cx") != null);
    try std.testing.expect(std.mem.indexOf(u8, findLspResponseFrameById(turn2_out.frames, 16).?, "fn push") != null);
    try std.testing.expect(std.mem.indexOf(u8, findLspResponseFrameById(turn2_out.frames, 17).?, "stdlib/cx/path.cx") != null);
    try std.testing.expect(std.mem.indexOf(u8, findLspResponseFrameById(turn2_out.frames, 18).?, "fn join") != null);
    try std.testing.expect(std.mem.indexOf(u8, findLspResponseFrameById(turn2_out.frames, 19).?, "stdlib/cx/path.cx") != null);

    try std.testing.expect(
        std.mem.indexOf(u8, findLspResponseFrameById(turn2_out.frames, 20).?, "\"placeholder\":\"Route\"") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findLspResponseFrameById(turn2_out.frames, 21).?, "\"error\":") != null,
    );

    const rename_ok_frame = findLspResponseFrameById(turn2_out.frames, 22) orelse return error.TestUnexpectedResult;
    var count_endpoint_edits: usize = 0;
    var scan_pos: usize = 0;
    while (std.mem.indexOfPos(u8, rename_ok_frame, scan_pos, "\"newText\":\"Endpoint\"")) |hit_idx| {
        count_endpoint_edits += 1;
        scan_pos = hit_idx + 1;
    }
    try std.testing.expect(count_endpoint_edits >= 8);

    // [3] Turn 3: Auto-completion on `Path.`, `Path("src").`, and bare external `"abc".` (lazy `std_core` mount):
    const replace_line_start = locateLspLineCol(doc_src, "let parts = \"a:b\".partition(\":\");", 0);
    const replace_line_end = locateLspLineCol(
        doc_src,
        "let parts = \"a:b\".partition(\":\");",
        "let parts = \"a:b\".partition(\":\");".len,
    );

    var turn3_in: std.ArrayListUnmanaged(u8) = .empty;
    defer turn3_in.deinit(allocator);
    try appendLspDidChangeRangeFrame(
        allocator,
        &turn3_in,
        doc_uri,
        2,
        replace_line_start,
        replace_line_end,
        "let parts = Path.",
    );
    {
        const static_col = replace_line_start.character + @as(u32, "let parts = Path.".len);
        const comp_static = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":30,\"method\":\"textDocument/completion\",\"params\":" ++
                "{{\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ doc_uri, replace_line_start.line, static_col },
        );
        defer allocator.free(comp_static);
        try appendLspFrame(allocator, &turn3_in, comp_static);
    }

    try appendLspDidChangeRangeFrame(
        allocator,
        &turn3_in,
        doc_uri,
        3,
        replace_line_start,
        .{
            .line = replace_line_start.line,
            .character = replace_line_start.character + @as(u32, "let parts = Path.".len),
        },
        "let parts = Path(\"src\").",
    );
    {
        const inst_col = replace_line_start.character + @as(u32, "let parts = Path(\"src\").".len);
        const comp_inst = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":31,\"method\":\"textDocument/completion\",\"params\":" ++
                "{{\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ doc_uri, replace_line_start.line, inst_col },
        );
        defer allocator.free(comp_inst);
        try appendLspFrame(allocator, &turn3_in, comp_inst);
    }

    try appendLspDidChangeRangeFrame(
        allocator,
        &turn3_in,
        doc_uri,
        4,
        replace_line_start,
        .{
            .line = replace_line_start.line,
            .character = replace_line_start.character + @as(u32, "let parts = Path(\"src\").".len),
        },
        "let parts = Path(\"src\").t",
    );
    {
        const pref_t_col = replace_line_start.character + @as(u32, "let parts = Path(\"src\").t".len);
        const comp_pref_t = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":32,\"method\":\"textDocument/completion\",\"params\":" ++
                "{{\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ doc_uri, replace_line_start.line, pref_t_col },
        );
        defer allocator.free(comp_pref_t);
        try appendLspFrame(allocator, &turn3_in, comp_pref_t);
    }

    try appendLspDidChangeRangeFrame(
        allocator,
        &turn3_in,
        doc_uri,
        5,
        replace_line_start,
        .{
            .line = replace_line_start.line,
            .character = replace_line_start.character + @as(u32, "let parts = Path(\"src\").t".len),
        },
        "let parts = Path(\"src\").w",
    );
    {
        const pref_w_col = replace_line_start.character + @as(u32, "let parts = Path(\"src\").w".len);
        const comp_pref_w = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":33,\"method\":\"textDocument/completion\",\"params\":" ++
                "{{\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ doc_uri, replace_line_start.line, pref_w_col },
        );
        defer allocator.free(comp_pref_w);
        try appendLspFrame(allocator, &turn3_in, comp_pref_w);
    }

    try appendLspDidChangeRangeFrame(
        allocator,
        &turn3_in,
        doc_uri,
        6,
        replace_line_start,
        .{
            .line = replace_line_start.line,
            .character = replace_line_start.character + @as(u32, "let parts = Path(\"src\").w".len),
        },
        "let parts = \"a:b\".partition(\":\");",
    );

    var turn3_out = try runLspTranscript(allocator, &session, turn3_in.items);
    defer turn3_out.deinit(allocator);

    const static_comp_json = findLspResponseFrameById(turn3_out.frames, 30) orelse return error.TestUnexpectedResult;
    try std.testing.expect(std.mem.indexOf(u8, static_comp_json, "\"label\":\"Path\"") == null);
    for ([_][]const u8{ "\"label\":\"cwd\"", "\"label\":\"which\"", "\"label\":\"from_file_uri\"" }) |needle| {
        try std.testing.expect(std.mem.indexOf(u8, static_comp_json, needle) != null);
    }

    const inst_comp_json = findLspResponseFrameById(turn3_out.frames, 31) orelse return error.TestUnexpectedResult;
    try std.testing.expect(std.mem.indexOf(u8, inst_comp_json, "\"isIncomplete\":true") != null);
    for ([_][]const u8{
        "\"label\":\"join_beneath\"",
        "\"label\":\"glob\"",
        "\"label\":\"read_text\"",
        "\"label\":\"remove_tree\"",
    }) |needle| {
        try std.testing.expect(std.mem.indexOf(u8, inst_comp_json, needle) != null);
    }

    const pref_t_json = findLspResponseFrameById(turn3_out.frames, 32) orelse return error.TestUnexpectedResult;
    try std.testing.expect(std.mem.indexOf(u8, pref_t_json, "\"isIncomplete\":false") != null);
    try std.testing.expect(std.mem.indexOf(u8, pref_t_json, "\"label\":\"to_file_uri\"") != null);

    const pref_w_json = findLspResponseFrameById(turn3_out.frames, 33) orelse return error.TestUnexpectedResult;
    try std.testing.expect(std.mem.indexOf(u8, pref_w_json, "\"isIncomplete\":false") != null);
    for ([_][]const u8{
        "\"label\":\"walk\"",
        "\"label\":\"write_file_uri\"",
        "\"label\":\"write_atomic\"",
    }) |needle| {
        try std.testing.expect(std.mem.indexOf(u8, pref_w_json, needle) != null);
    }

    {
        var bare_session = try lsp_server.LspSession.init(allocator, io, null, null, .{});
        defer bare_session.deinit();
        bare_session.bindInternalPointers();
        bare_session.is_stdlib_in_workspace_root = false;

        var bare_in: std.ArrayListUnmanaged(u8) = .empty;
        defer bare_in.deinit(allocator);
        try appendLspFrame(
            allocator,
            &bare_in,
            "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":" ++
                "{\"processId\":null,\"rootUri\":\"file:///external_app\",\"capabilities\":{}}}",
        );
        try appendLspFrame(
            allocator,
            &bare_in,
            "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}",
        );
        try appendLspFrame(
            allocator,
            &bare_in,
            "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{\"textDocument\":{\"uri\":\"" ++
                str_only_uri ++
                "\",\"languageId\":\"corex\",\"version\":1,\"text\":\"fn main() {\\n    let piece = \\\"abc\\\".\\n}\\n\"}}}",
        );
        try appendLspFrame(
            allocator,
            &bare_in,
            "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/completion\",\"params\":" ++
                "{\"textDocument\":{\"uri\":\"" ++ str_only_uri ++ "\"},\"position\":{\"line\":1,\"character\":22}}}",
        );

        var bare_out = try runLspTranscript(allocator, &bare_session, bare_in.items);
        defer bare_out.deinit(allocator);
        const str_comp_json = findLspResponseFrameById(bare_out.frames, 2) orelse return error.TestUnexpectedResult;
        for ([_][]const u8{
            "\"label\":\"partition\"",
            "\"label\":\"rpartition\"",
            "\"label\":\"equals\"",
            "\"label\":\"to_ascii_lowercase\"",
            "\"label\":\"to_ascii_uppercase\"",
        }) |needle| {
            if (std.mem.indexOf(u8, str_comp_json, needle) == null) {
                std.debug.print("bare `\"abc\".` completion missing {s} in:\n{s}\n", .{ needle, str_comp_json });
            }
            try std.testing.expect(std.mem.indexOf(u8, str_comp_json, needle) != null);
        }
    }

    // [4] Turn 4: Ranged `didChange` break-and-restore mid-`/` expression (`Path("src") / "mir" / ;` -> restore):
    const sast_seg_start = locateLspLineCol(doc_src, "\"sast.cx\"", 0);
    const sast_seg_end = locateLspLineCol(doc_src, "\"sast.cx\"", "\"sast.cx\"".len);

    var turn4_in: std.ArrayListUnmanaged(u8) = .empty;
    defer turn4_in.deinit(allocator);
    try appendLspDidChangeRangeFrame(allocator, &turn4_in, doc_uri, 7, sast_seg_start, sast_seg_end, "");
    {
        const delta_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":40,\"method\":\"textDocument/semanticTokens/full/delta\",\"params\":" ++
                "{{\"textDocument\":{{\"uri\":\"{s}\"}},\"previousResultId\":\"{s}\"}}}}",
            .{ doc_uri, prev_res_id },
        );
        defer allocator.free(delta_req);
        try appendLspFrame(allocator, &turn4_in, delta_req);
    }
    {
        const def_broken = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":41,\"method\":\"textDocument/definition\",\"params\":" ++
                "{{\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ doc_uri, mod_path_pos.line, mod_path_pos.character },
        );
        defer allocator.free(def_broken);
        try appendLspFrame(allocator, &turn4_in, def_broken);
    }
    {
        const hover_broken = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":42,\"method\":\"textDocument/hover\",\"params\":" ++
                "{{\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ doc_uri, mod_path_pos.line, mod_path_pos.character },
        );
        defer allocator.free(hover_broken);
        try appendLspFrame(allocator, &turn4_in, hover_broken);
    }
    {
        const prep_rename_broken = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":43,\"method\":\"textDocument/prepareRename\",\"params\":" ++
                "{{\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ doc_uri, route_call_pos.line, route_call_pos.character },
        );
        defer allocator.free(prep_rename_broken);
        try appendLspFrame(allocator, &turn4_in, prep_rename_broken);
    }

    var turn4_out = try runLspTranscript(allocator, &session, turn4_in.items);
    defer turn4_out.deinit(allocator);
    var saw_broken_diag = false;
    for (turn4_out.frames) |frame| {
        try std.testing.expect(std.mem.indexOf(u8, frame, "-32603") == null);
        if (std.mem.indexOf(u8, frame, "\"method\":\"textDocument/publishDiagnostics\"") != null and
            std.mem.indexOf(u8, frame, "\"diagnostics\":[{") != null)
        {
            saw_broken_diag = true;
        }
    }
    try std.testing.expect(saw_broken_diag);
    try std.testing.expect(std.mem.indexOf(u8, findLspResponseFrameById(turn4_out.frames, 40).?, "\"result\":") != null);
    try std.testing.expect(std.mem.indexOf(u8, findLspResponseFrameById(turn4_out.frames, 41).?, "stdlib/cx/path.cx") != null);
    try std.testing.expect(std.mem.indexOf(u8, findLspResponseFrameById(turn4_out.frames, 42).?, "\"result\":") != null);
    try std.testing.expect(std.mem.indexOf(u8, findLspResponseFrameById(turn4_out.frames, 43).?, "\"result\":") != null);

    var turn5_in: std.ArrayListUnmanaged(u8) = .empty;
    defer turn5_in.deinit(allocator);
    try appendLspDidChangeRangeFrame(
        allocator,
        &turn5_in,
        doc_uri,
        8,
        sast_seg_start,
        sast_seg_start,
        "\"sast.cx\"",
    );
    try appendLspFrame(allocator, &turn5_in, "{\"jsonrpc\":\"2.0\",\"id\":50,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &turn5_in, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var turn5_out = try runLspTranscript(allocator, &session, turn5_in.items);
    defer turn5_out.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), turn5_out.exit_code);
    var saw_restored_clean_diag = false;
    for (turn5_out.frames) |frame| {
        try std.testing.expect(std.mem.indexOf(u8, frame, "-32603") == null);
        if (std.mem.indexOf(u8, frame, "\"method\":\"textDocument/publishDiagnostics\"") != null and
            std.mem.indexOf(u8, frame, "\"diagnostics\":[]") != null)
        {
            saw_restored_clean_diag = true;
        }
    }
    try std.testing.expect(saw_restored_clean_diag);
}
