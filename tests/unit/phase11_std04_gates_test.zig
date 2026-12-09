//! Phase 11.3 (`STD-04` §4) Verification, Snapshot, Simulation, Fuzzing & Footprint Suite – Gates 1–6
//!
//! Proves all six mandatory `STD-04` architectural verification gates across all four execution tiers
//! (`Pre-Opt MirVm`, `Post-Opt MirVm`, `-ofmt=c`, and `LLVM`) in both `--dev` and `--release` modes:
//! - Gate 1: `comptime` + runtime layout probes (`TomlToken == 8`, `TomlCstNode == 16`, `TapeWord == 8`,
//!   `ChoiceSpan == 12`) and 5-target `--sast-strict` zero-warning cross-compilation cleanliness,
//! - Gate 2: `cx.cli` zero-allocation (`alloc_seq == 0`) `parse_from_slice` across `@cli_command` structs
//!   & `@cli_subcommand` enums, `NO_COLOR=1` monochrome 8-lane diagnostic/table/diff snapshots, & schema `compile_fail`,
//! - Gate 3: `cx.serde` (`json`, `toml`, `bin`) 4-tier parity, Stage-1 SIMD vs SWAR `JsonTape` equivalence,
//!   `\uD83D\uDE80` surrogate decoding, Eisel–Lemire floats, LSP framing, `TomlSpec.V1_1` vs `V1_0`, lossless CST
//!   & surgical `TomlEditor`, LEB128 OOM-DoS cap rejection, `@secret` `E0402`, and `MAX_*_DEPTH = 64` bounds,
//! - Gate 4: `cx.test` `W0332` `--sim-strict` guard, 5-seed deterministic replay (`sleep`, `Map[u64, u64]`,
//!   `SimEnv`), `System` + `Arena` `0..N` OOM countdown sweep, `SimVfs` `crash_remount_vfs`, & `TORC8` shrinking,
//! - Gate 5: `cx.bench` `1.4826 * MAD` 100-sample `20 us` spike immunity, `black_box`, & `corex test`/`bench` CLI E2E,
//! - Gate 6: Minimal `@cli_command` `< 500 KB` native binary, `--emit-c`/`--emit-llvm` 100% dead-code tree-shaking,
//!   warmed cold-start wall latency, and `< 10 KB` freestanding `wasm32-unknown-freestanding` `.wasm` footprint.
//!
//! All temporary artifacts and corpora live inside `.zig-cache/std04_gates_tmp_*` and clean up via `defer`.

const std = @import("std");
const builtin = @import("builtin");
const corex = @import("corex");

const FileId = corex.FileId;
const CompilerDb = corex.CompilerDb;
const DiagnosticSink = corex.DiagnosticSink;
const DiagnosticCode = corex.DiagnosticCode;
const TargetSpec = corex.TargetSpec;
const mir_sast = corex.mir_sast;
const router = corex.router;
const type_system = corex.type_system;

// ---------------------------------------- TYPES ----------------------------------------

/// Mounted `FileId` handles for `core/**/*.cx`, `stdlib/cx/*.cx`, and optional `cx.__std04_probe`.
const MountedStdBundle = struct {
    /// Fixed storage for up to `35` mounted standard-library `FileId`s (`14` core + `20` cx + `1` probe).
    storage: [CORE_MODULE_PATHS.len + CX_STDLIB_PATHS.len + 1]FileId = undefined,
    /// Active count (`34` without probe, `35` with `cx.__std04_probe`).
    count: usize = 0,
    /// Optional `FileId` of the mounted `cx.__std04_probe` submodule.
    probe_fid: FileId = .none,

    /// Returns the active slice of mounted `FileId`s for `extra_file_ids`.
    fn asSlice(self: *const MountedStdBundle) []const FileId {
        return self.storage[0..self.count];
    }
};

// --------------------------------------- CONSTS ----------------------------------------

/// Canonical Stage-1 `core` source file paths in deterministic module order (`14` files).
const CORE_MODULE_PATHS = [_][]const u8{
    "core/root.cx",
    "core/primitives.cx",
    "core/mem.cx",
    "core/atomic.cx",
    "core/simd.cx",
    "core/panic.cx",
    "core/runtime.cx",
    "core/sys/mod.cx",
    "core/sys/linux.cx",
    "core/sys/macos.cx",
    "core/sys/windows.cx",
    "core/sys/wasi.cx",
    "core/ffi.cx",
    "core/async.cx",
};

/// Canonical mounted `stdlib/cx/` source file paths (`20` files).
const CX_STDLIB_PATHS = [_][]const u8{
    "stdlib/cx/mod.cx",
    "stdlib/cx/async.cx",
    "stdlib/cx/bench.cx",
    "stdlib/cx/cli.cx",
    "stdlib/cx/col.cx",
    "stdlib/cx/crypto.cx",
    "stdlib/cx/env.cx",
    "stdlib/cx/fs.cx",
    "stdlib/cx/http.cx",
    "stdlib/cx/io.cx",
    "stdlib/cx/math.cx",
    "stdlib/cx/mem.cx",
    "stdlib/cx/net.cx",
    "stdlib/cx/path.cx",
    "stdlib/cx/process.cx",
    "stdlib/cx/serde.cx",
    "stdlib/cx/str.cx",
    "stdlib/cx/sync.cx",
    "stdlib/cx/test.cx",
    "stdlib/cx/time.cx",
};

/// Canonical submodule names matching `CX_STDLIB_PATHS[1..]` (`19` submodules).
const CX_SUBMODULE_NAMES = [_][]const u8{
    "async",
    "bench",
    "cli",
    "col",
    "crypto",
    "env",
    "fs",
    "http",
    "io",
    "math",
    "mem",
    "net",
    "path",
    "process",
    "serde",
    "str",
    "sync",
    "test",
    "time",
};

/// Index of `"stdlib/cx/serde.cx"` inside `CX_STDLIB_PATHS` (`15`).
const SERDE_STDLIB_INDEX: usize = 15;

/// Five mandatory cross-compilation targets from `STD-04` §4 Gate 1.
const FIVE_TARGET_MATRIX = [_]TargetSpec{
    TargetSpec.X86_64_WINDOWS_MSVC,
    TargetSpec.X86_64_LINUX_GNU,
    TargetSpec.AARCH64_APPLE_DARWIN,
    TargetSpec.WASM32_UNKNOWN_WASI,
    TargetSpec.WASM32_UNKNOWN_FREESTANDING,
};

/// Forbidden dead-module symbol substrings that must never appear in a minimal `@cli_command` emission.
const FORBIDDEN_TREESHAKE_SYMBOLS = [_][]const u8{
    "serde",
    "TomlEditor",
    "JsonTape",
    "SimWorld",
    "shrink_shortlex",
    "TcpStream",
};

/// Monotonic atomic counter guaranteeing collision-free `.zig-cache/std04_gates_tmp_*` directories.
var next_tmp_seq: std.atomic.Value(u32) = .init(1);

// -------------------------------------- INTERNALS --------------------------------------

// --------------- CompilerDb Mounting & Helpers ----------------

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

/// Mounts all `14` `core/**/*.cx` and `20` `stdlib/cx/*.cx` files (plus optional `cx.__std04_probe`) into `db`.
fn mountStdCoreAndCxIntoDb(
    allocator: std.mem.Allocator,
    io: std.Io,
    db: *CompilerDb,
    base_file_id: u32,
    probe_src_opt: ?[]const u8,
) !MountedStdBundle {
    var bundle: MountedStdBundle = .{};
    for (CORE_MODULE_PATHS, 0..) |mod_path, i| {
        const raw_bytes = try std.Io.Dir.cwd().readFileAlloc(
            io,
            mod_path,
            allocator,
            .limited(2 * 1024 * 1024),
        );
        defer allocator.free(raw_bytes);
        const norm_bytes = try normalizeLfAlloc(allocator, raw_bytes);
        defer allocator.free(norm_bytes);

        const fid = FileId.fromInt(base_file_id + @as(u32, @intCast(i)));
        bundle.storage[i] = fid;
        try db.setFilePackageId(fid, .std_core);
        try db.setFilePath(fid, mod_path);
        _ = try db.setInput(fid, norm_bytes, .high);
    }

    const core_root_fid = bundle.storage[0];
    try db.registerRootModule("core", core_root_fid);
    try db.bindExternalModule(core_root_fid, "primitives", bundle.storage[1]);
    try db.bindExternalModule(core_root_fid, "mem", bundle.storage[2]);
    try db.bindExternalModule(core_root_fid, "atomic", bundle.storage[3]);
    try db.bindExternalModule(core_root_fid, "simd", bundle.storage[4]);
    try db.bindExternalModule(core_root_fid, "panic", bundle.storage[5]);
    try db.bindExternalModule(core_root_fid, "runtime", bundle.storage[6]);
    try db.bindExternalModule(core_root_fid, "sys", bundle.storage[7]);
    try db.bindExternalModule(core_root_fid, "ffi", bundle.storage[12]);
    try db.bindExternalModule(core_root_fid, "async", bundle.storage[13]);

    const sys_mod_fid = bundle.storage[7];
    try db.bindExternalModule(sys_mod_fid, "linux", bundle.storage[8]);
    try db.bindExternalModule(sys_mod_fid, "macos", bundle.storage[9]);
    try db.bindExternalModule(sys_mod_fid, "windows", bundle.storage[10]);
    try db.bindExternalModule(sys_mod_fid, "wasi", bundle.storage[11]);
    try db.markCoreKernelSubtree(core_root_fid);

    const serde_tests_divider = "\n// ---------------------------------------- TESTS ----------------------------------------\n";
    const serde_probe_shim =
        "\n/| Exposes `json.parse_tape_swar` to `cx.__std04_probe` for Stage-1 SIMD-vs-SWAR verification.\n" ++
        "pub(pkg) fn __std04_parse_tape_swar(\n" ++
        "    arena: &mut Arena,\n" ++
        "    raw_utf8: &[u8],\n" ++
        "    /,\n" ++
        ") -> json.JsonTape!SerdeError {\n" ++
        "    json.parse_tape_swar(arena, raw_utf8)\n" ++
        "}\n";

    for (CX_STDLIB_PATHS, 0..) |cx_path, i| {
        const raw_bytes = try std.Io.Dir.cwd().readFileAlloc(
            io,
            cx_path,
            allocator,
            .limited(4 * 1024 * 1024),
        );
        defer allocator.free(raw_bytes);
        const norm_bytes = try normalizeLfAlloc(allocator, raw_bytes);
        defer allocator.free(norm_bytes);

        const slot_idx = CORE_MODULE_PATHS.len + i;
        const fid = FileId.fromInt(base_file_id + @as(u32, @intCast(slot_idx)));
        bundle.storage[slot_idx] = fid;
        try db.setFilePackageId(fid, .std_core);
        try db.setFilePath(fid, cx_path);

        if (i == 0 and probe_src_opt != null) {
            const augmented_mod = try std.fmt.allocPrint(
                allocator,
                "{s}\npub mod __std04_probe;\n",
                .{norm_bytes},
            );
            defer allocator.free(augmented_mod);
            _ = try db.setInput(fid, augmented_mod, .high);
        } else if (i == SERDE_STDLIB_INDEX and probe_src_opt != null) {
            if (std.mem.indexOf(u8, norm_bytes, serde_tests_divider)) |split_idx| {
                const augmented_serde = try std.fmt.allocPrint(
                    allocator,
                    "{s}{s}{s}",
                    .{ norm_bytes[0..split_idx], serde_probe_shim, norm_bytes[split_idx..] },
                );
                defer allocator.free(augmented_serde);
                _ = try db.setInput(fid, augmented_serde, .high);
            } else {
                _ = try db.setInput(fid, norm_bytes, .high);
            }
        } else {
            _ = try db.setInput(fid, norm_bytes, .high);
        }
    }

    const cx_base = CORE_MODULE_PATHS.len;
    const cx_mod_fid = bundle.storage[cx_base];
    try db.registerRootModule("cx", cx_mod_fid);
    try db.registerCxStdlibPreludeRoot(cx_mod_fid);
    for (CX_SUBMODULE_NAMES, 0..) |sub_name, sub_idx| {
        try db.bindExternalModule(cx_mod_fid, sub_name, bundle.storage[cx_base + 1 + sub_idx]);
    }

    bundle.count = CORE_MODULE_PATHS.len + CX_STDLIB_PATHS.len;
    if (probe_src_opt) |probe_src| {
        const probe_fid = FileId.fromInt(base_file_id + @as(u32, @intCast(bundle.count)));
        bundle.storage[bundle.count] = probe_fid;
        bundle.probe_fid = probe_fid;
        bundle.count += 1;
        try db.setFilePackageId(probe_fid, .std_core);
        try db.setFilePath(probe_fid, "stdlib/cx/__std04_probe.cx");
        _ = try db.setInput(probe_fid, probe_src, .low);
        try db.bindExternalModule(cx_mod_fid, "__std04_probe", probe_fid);
    }
    return bundle;
}

/// Collects all parse, signature, body, `comptime`, and 4-pass SAST diagnostics for `fid` into `out_sink`.
fn collectAllDiagnostics(db: *CompilerDb, fid: FileId, out_sink: *DiagnosticSink) !void {
    const parsed = try db.parseCst(fid);
    for (parsed.diagnostics.diagnostics.items) |diag_item| {
        _ = try out_sink.emit(diag_item);
    }
    _ = try db.resolveSignatures(fid);
    if (db.getSignatureDiagnostics(fid)) |sig_sink| {
        for (sig_sink.diagnostics.items) |diag_item| {
            _ = try out_sink.emit(diag_item);
        }
    }
    const tree = try db.extractItemTree(fid);
    const entry_copy = try db.allocator.dupe(corex.query_db.ItemTreeEntry, tree.entries);
    defer db.allocator.free(entry_copy);
    for (entry_copy) |entry| {
        _ = try db.typecheckBody(entry.def_id);
        if (db.getBodyDiagnostics(entry.def_id)) |body_sink| {
            for (body_sink.diagnostics.items) |diag_item| {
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

/// Collects all diagnostics across `root_fid` and every active specialized definition reachable from `extra_files`.
fn collectReachableAndActiveDiagnostics(
    allocator: std.mem.Allocator,
    db: *CompilerDb,
    root_fid: FileId,
    extra_files: []const FileId,
    out_sink: *DiagnosticSink,
) !void {
    try collectAllDiagnostics(db, root_fid, out_sink);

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

/// Runs `runFourTierDiffOracleOnDb` and dumps any post-opt SAST, demand-body, or `MirVm` diagnostics on failure.
fn runOracleDiagnosed(
    allocator: std.mem.Allocator,
    label: []const u8,
    db: *CompilerDb,
    root_fid: FileId,
    options: corex.diff_oracle.DiffOracleOptions,
) !corex.diff_oracle.DiffOracleReport {
    var opt_sink = DiagnosticSink.init(allocator);
    defer opt_sink.deinit();
    var merged_opts = options;
    merged_opts.diagnostic_sink = &opt_sink;

    const report = corex.runFourTierDiffOracleOnDb(allocator, db, root_fid, merged_opts) catch |oracle_err| {
        if (opt_sink.diagnostics.items.len > 0) dumpDiagnostics(label, &opt_sink);
        var reach_list: std.ArrayListUnmanaged(FileId) = .empty;
        defer reach_list.deinit(allocator);
        db.collectReachableModuleFiles(root_fid, options.extra_file_ids, &reach_list) catch {};
        for (reach_list.items) |mod_fid| {
            if (db.parseCst(mod_fid)) |parsed_art| {
                if (parsed_art.diagnostics.hasErrors()) dumpDiagnostics(label, &parsed_art.diagnostics);
            } else |_| {}
            if (db.getSignatureDiagnostics(mod_fid)) |sig_sink| {
                if (sig_sink.hasErrors()) dumpDiagnostics(label, sig_sink);
            }
        }
        var active_defs: std.ArrayListUnmanaged(corex.DefId) = .empty;
        defer active_defs.deinit(allocator);
        db.collectActiveModuleDefIds(allocator, &.{root_fid}, reach_list.items, &active_defs) catch {};
        for (active_defs.items) |def_id| {
            if (db.getBodyDiagnostics(def_id)) |body_sink| {
                if (body_sink.hasErrors()) dumpDiagnostics(label, body_sink);
            }
            if (db.getSastDiagnostics(def_id)) |sast_sink| {
                if (sast_sink.hasErrors()) dumpDiagnostics(label, sast_sink);
            }
        }
        return oracle_err;
    };
    return report;
}

/// Creates a fresh isolated `.zig-cache/std04_gates_tmp_<label>_<seq>` directory on disk.
fn createIsolatedTmpDir(allocator: std.mem.Allocator, io: std.Io, label: []const u8) ![]u8 {
    const dir_path = try std.fmt.allocPrint(
        allocator,
        ".zig-cache/std04_gates_tmp_{s}_{d}",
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
    try env_map.put("TMPDIR", home_dir);
    try env_map.put("TEMP", home_dir);
    try env_map.put("TMP", home_dir);
    if (builtin.os.tag == .windows) {
        try env_map.put("SystemRoot", "C:\\Windows");
    }
    return env_map;
}

/// Verifies `app_src` (and optional `probe_src_opt`) across all 4 backends in BOTH `--dev` and `--release` modes.
fn verifyFourTierDevAndRelease(
    allocator: std.mem.Allocator,
    io: std.Io,
    label: []const u8,
    app_src: []const u8,
    probe_src_opt: ?[]const u8,
    expected_rc: i64,
) !void {
    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);

    const std_bundle = try mountStdCoreAndCxIntoDb(allocator, io, &db, 1, probe_src_opt);
    const app_fid = FileId.fromInt(0);
    try db.setFilePackageId(app_fid, .root);
    try db.setFilePath(app_fid, "std04_gate_app.cx");
    _ = try db.setInput(app_fid, app_src, .low);

    var front_sink = DiagnosticSink.init(allocator);
    defer front_sink.deinit();
    try collectAllDiagnostics(&db, app_fid, &front_sink);
    if (!std_bundle.probe_fid.isNone()) {
        try collectAllDiagnostics(&db, std_bundle.probe_fid, &front_sink);
    }
    if (front_sink.diagnostics.items.len > 0) {
        dumpDiagnostics(label, &front_sink);
    }
    try std.testing.expectEqual(@as(usize, 0), front_sink.diagnostics.items.len);

    // [1] `runFourTierDiffOracleOnDb`: `MirVm (--dev)`, `MirVm (--release)`, `-ofmt=c (--dev)`, `LLVM (--release)`:
    var report = try runOracleDiagnosed(
        allocator,
        label,
        &db,
        app_fid,
        .{
            .io = io,
            .extra_file_ids = std_bundle.asSlice(),
            .comptime_step_limit = 2_000_000_000,
            .comptime_mem_limit = 512 * 1024 * 1024,
        },
    );
    defer report.deinit(allocator);
    if (!report.is_all_matching) {
        std.debug.print("{s}\n", .{report.rendered_diff_table});
    }
    try std.testing.expect(report.is_all_matching);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    try std.testing.expectEqual(expected_rc, report.outcomes[0].return_scalar_i64);

    // [2] Execute remaining two native combinations: `-ofmt=c (--release)` and `LLVM (--dev)`:
    const tmp_dir = try createIsolatedTmpDir(allocator, io, label);
    defer cleanupIsolatedTmpDir(allocator, io, tmp_dir);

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

    const expected_exit_u8: u8 = @intCast(expected_rc);
    for ([_][]const u8{ c99_rel_exe, llvm_dev_exe }) |bin_path| {
        const run_res = try std.process.run(allocator, io, .{ .argv = &.{bin_path} });
        defer allocator.free(run_res.stdout);
        defer allocator.free(run_res.stderr);
        try std.testing.expect(run_res.term == .exited);
        try std.testing.expectEqual(expected_exit_u8, run_res.term.exited);
    }
}

/// Asserts that compiling `bad_src` fails at compile time (`hasErrors()`) and emits `expected_code_opt` when given.
fn expectCompileFail(
    allocator: std.mem.Allocator,
    io: std.Io,
    label: []const u8,
    bad_src: []const u8,
    expected_code_opt: ?DiagnosticCode,
) !void {
    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());

    const std_bundle = try mountStdCoreAndCxIntoDb(allocator, io, &db, 1, null);
    const app_fid = FileId.fromInt(0);
    try db.setFilePackageId(app_fid, .root);
    try db.setFilePath(app_fid, "std04_compile_fail.cx");
    _ = try db.setInput(app_fid, bad_src, .low);

    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();
    try collectReachableAndActiveDiagnostics(allocator, &db, app_fid, std_bundle.asSlice(), &sink);

    // Also run MIR specialization/comptime evaluation if front-end checks had not yet folded nested generic `comptime` blocks:
    if (!sink.hasErrors()) {
        var reach_list: std.ArrayListUnmanaged(FileId) = .empty;
        defer reach_list.deinit(allocator);
        try db.collectReachableModuleFiles(app_fid, std_bundle.asSlice(), &reach_list);

        var opt_bodies: std.ArrayListUnmanaged(corex.mir.MirBody) = .empty;
        defer {
            for (opt_bodies.items) |*body_item| body_item.deinit();
            opt_bodies.deinit(allocator);
        }
        db.collectOptimizedModuleBodies(
            allocator,
            app_fid,
            reach_list.items,
            false,
            &sink,
            &opt_bodies,
        ) catch {};
    }

    if (!sink.hasErrors()) {
        std.debug.print("[{s}] expected compile_fail error, but compilation succeeded cleanly!\n", .{label});
    }
    try std.testing.expect(sink.hasErrors());
    if (expected_code_opt) |expected_code| {
        if (!sinkHasCode(&sink, expected_code)) {
            dumpDiagnostics(label, &sink);
        }
        try std.testing.expect(sinkHasCode(&sink, expected_code));
    }
}

// ------------------------------------- PUBLIC API --------------------------------------

// --------------- Gate 1: Layout & 5-Target SAST ---------------

test "test_std04_gate1_comptime_layouts_and_five_target_sast_strict" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const gate1_consumer_src =
        \\/# Gate 1 Layout Invariants and 5-Target `--sast-strict` Consumer Probe
        \\/#
        \\/# Asserts `TomlToken == 8 B`, `TomlCstNode == 16 B`, `TapeWord == 8 B`, and `ChoiceSpan == 12 B`
        \\/# at both `comptime` and runtime while exercising `cx.cli`, `cx.serde`, `cx.test`, and `cx.bench`.
        \\
        \\use cx.bench;
        \\use cx.cli;
        \\use cx.mem.Arena;
        \\use cx.serde.{json, toml};
        \\use cx.test.{ChoiceCursor, ChoiceSpan};
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Minimal CLI command exercised across all 5 OS/Wasm targets.
        \\@derive(Copy, Equatable)
        \\@cli_command(name: "std04-gate1", version: "0.1.0", about: "Gate 1 probe")
        \\struct Gate1Cli {
        \\    /| Quiet output flag (`-q`, `--quiet`).
        \\    @flag(short: .Some('q'), long: "quiet", help: "Quiet mode")
        \\    quiet: bool = false,
        \\}
        \\
        \\// --------------------------------------- CONSTS ----------------------------------------
        \\/| Compile-time size of `toml.TomlToken` (`8 B`).
        \\const TOML_TOKEN_BYTES: usize = @size_of[toml.TomlToken]();
        \\/| Compile-time size of `toml.TomlCstNode` (`16 B`).
        \\const TOML_CST_NODE_BYTES: usize = @size_of[toml.TomlCstNode]();
        \\/| Compile-time size of `json.TapeWord` (`8 B`).
        \\const JSON_TAPE_WORD_BYTES: usize = @size_of[json.TapeWord]();
        \\/| Compile-time size of `cx.test.ChoiceSpan` (`12 B`).
        \\const TEST_CHOICE_SPAN_BYTES: usize = @size_of[ChoiceSpan]();
        \\
        \\comptime {
        \\    @compile_assert(TOML_TOKEN_BYTES == 8_usize, "TomlToken must be 8 bytes");
        \\    @compile_assert(TOML_CST_NODE_BYTES == 16_usize, "TomlCstNode must be 16 bytes");
        \\    @compile_assert(JSON_TAPE_WORD_BYTES == 8_usize, "TapeWord must be 8 bytes");
        \\    @compile_assert(TEST_CHOICE_SPAN_BYTES == 12_usize, "ChoiceSpan must be 12 bytes");
        \\}
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\/| Entrypoint verifying all 4 exact byte sizes and exercising all 4 `STD-04` modules.
        \\pub fn main() -> i32 {
        \\    if @size_of[toml.TomlToken]() != 8_usize {
        \\        return 1;
        \\    }
        \\    if @size_of[toml.TomlCstNode]() != 16_usize {
        \\        return 2;
        \\    }
        \\    if @size_of[json.TapeWord]() != 8_usize {
        \\        return 3;
        \\    }
        \\    if @size_of[ChoiceSpan]() != 12_usize {
        \\        return 4;
        \\    }
        \\
        \\    let argv: [str; 2] = ["std04-gate1", "-q"];
        \\    let parsed = cli.parse_from_slice[Gate1Cli](&argv) catch return 5;
        \\    if not parsed.quiet {
        \\        return 6;
        \\    }
        \\
        \\    var arena = Arena.new();
        \\    let num_val: i64 = json.from_str[i64](&mut arena, "42") catch {
        \\        own arena.release();
        \\        return 7;
        \\    };
        \\    own arena.release();
        \\    if num_val != 42_i64 {
        \\        return 8;
        \\    }
        \\
        \\    let seed_raw: [u8; 4] = [0_u8, 0_u8, 0_u8, 0_u8];
        \\    var cur = ChoiceCursor.fast(&seed_raw);
        \\    if cur.draw_bool() {
        \\        return 9;
        \\    }
        \\
        \\    var samples: [f64; 5] = [10.0, 10.0, 10.0, 10.0, 500.0];
        \\    let stats = bench.compute_mad_stats(&mut samples);
        \\    if bench.black_box(stats.outlier_count) != 1_u32 {
        \\        return 10;
        \\    }
        \\    0
        \\}
    ++ "\n";

    // [1] Verify 4-tier `comptime` + runtime layout parity across `--dev` and `--release`:
    try verifyFourTierDevAndRelease(allocator, io, "gate1_layouts", gate1_consumer_src, null, 0);

    // [2] Verify 5-target (`windows`, `linux`, `darwin`, `wasi`, `freestanding`) `--sast-strict` zero-warning cleanliness:
    for (FIVE_TARGET_MATRIX) |target_spec| {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setTargetSpec(target_spec);
        db.setSastStrict(true);

        const std_bundle = try mountStdCoreAndCxIntoDb(allocator, io, &db, 1, null);
        const app_fid = FileId.fromInt(0);
        try db.setFilePackageId(app_fid, .root);
        try db.setFilePath(app_fid, "gate1_five_target.cx");
        _ = try db.setInput(app_fid, gate1_consumer_src, .low);

        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        try collectReachableAndActiveDiagnostics(allocator, &db, app_fid, std_bundle.asSlice(), &sink);
        if (sink.diagnostics.items.len > 0) {
            dumpDiagnostics("gate1_five_target_sast", &sink);
        }
        try std.testing.expectEqual(@as(usize, 0), sink.diagnostics.items.len);
    }
}

// --------------- Gate 2: CLI Zero-Alloc & Snaps ---------------

test "test_std04_gate2_cli_zero_alloc_monochrome_snapshots_and_schema_compile_fail" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] 4-tier `--diff-backends` (`--dev` & `--release`) zero-allocation CLI + monochrome terminal snapshots:
    const gate2_app_src =
        \\/# Gate 2 Declarative CLI Zero-Alloc and Monochrome Terminal Snapshot Probe
        \\/#
        \\/# Verifies `alloc_seq == 0` across `parse_from_slice` (`@cli_command` structs & `@cli_subcommand` enums),
        \\/# defaults, clusters, negatable flags, `--flag=val`, `--`, OSA typos, `--help`, `--version`, and 4 shells.
        \\/#
        \\/# Renders deterministic `NO_COLOR=1` monochrome snapshots for 8-lane `render_diagnostic`, `render_box_table`,
        \\/# Myers `render_unified_diff`, and `TransactionalPatcher` with zero ANSI escapes or colored emojis.
        \\
        \\use cx.cli.{
        \\    self,
        \\    ByteTextEdit,
        \\    ColAlign,
        \\    ColumnSpec,
        \\    DiagReportView,
        \\    LabeledSpanView,
        \\    ShellKind,
        \\    SourceSpanView,
        \\    TermCaps,
        \\    TransactionalPatcher,
        \\    glyphs,
        \\};
        \\use cx.env;
        \\use cx.io.{SliceWriter, Writer};
        \\use cx.mem.Arena;
        \\use cx.str;
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Declarative build options struct exercising non-zero defaults, clusters, negatable switches, and positionals.
        \\@derive(Copy, Equatable, Clone, Debug)
        \\@cli_command(name: "cx-gate2", version: "1.4.0", about: "Gate 2 zero-alloc CLI")
        \\struct Gate2BuildOpts {
        \\    /| Negatable ANSI color switch defaulting to `true`.
        \\    @flag(short: .Some('c'), long: "color", help: "Color output", negatable: true)
        \\    color: bool = true,
        \\    /| Worker count defaulting to `4`.
        \\    @arg(short: .Some('j'), long: "jobs", value_name: "N", help: "Worker threads")
        \\    jobs: u16 = 4,
        \\    /| Output path option.
        \\    @arg(short: .Some('o'), long: "output", value_name: "PATH", help: "Output artifact")
        \\    output: str = "",
        \\    /| Quiet switch (`-q`, `--quiet`).
        \\    @flag(short: .Some('q'), long: "quiet", help: "Quiet mode")
        \\    quiet: bool = false,
        \\    /| Countable verbosity switch (`-v`, `--verbose`).
        \\    @flag(short: .Some('v'), long: "verbose", help: "Verbosity level")
        \\    verbose: u8 = 0,
        \\    /| Positional source input.
        \\    @arg(value_name: "INPUT", help: "Input source", positional: true)
        \\    input: str = "",
        \\}
        \\
        \\/| Declarative subcommand router exercising struct-payload and fieldless variants with aliases.
        \\@derive(Copy, Equatable, Clone, Debug)
        \\@cli_command(name: "cx-router", version: "1.4.0", about: "Gate 2 subcommand router")
        \\enum Gate2RouterCmd {
        \\    /| Compile workspace (`build`, `b`).
        \\    @cli_subcommand(name: "build", alias: .Some("b"), about: "Build target")
        \\    Build(Gate2BuildOpts),
        \\    /| Typecheck workspace (`check`, `c`).
        \\    @cli_subcommand(name: "check", alias: .Some("c"), about: "Check target")
        \\    Check,
        \\    /| Execute test suite (`test`, `t`).
        \\    @cli_subcommand(name: "test", alias: .Some("t"), about: "Run tests")
        \\    Test,
        \\}
        \\
        \\// -------------------------------------- INTERNALS --------------------------------------
        \\/| Returns `true` when `bytes` contains zero ANSI `ESC` (`0x1B`), zero `\r`, and zero colored emoji UTF-8 prefixes.
        \\fn is_strictly_monochrome_lf(bytes: &[u8], /) -> bool {
        \\    var idx = 0_usize;
        \\    while idx < bytes.len() {
        \\        let cur: u8 = bytes[idx];
        \\        if cur == 0x1B_u8 or cur == b'\r' {
        \\            return false;
        \\        }
        \\        let next1: usize = idx + 1_usize;
        \\        if cur == 0xF0_u8 and next1 < bytes.len() and bytes[next1] == 0x9F_u8 {
        \\            return false;
        \\        }
        \\        let next2: usize = idx + 2_usize;
        \\        if cur == 0xE2_u8 and next1 < bytes.len() and next2 < bytes.len() and bytes[next1] == 0x9C_u8 {
        \\            let third: u8 = bytes[next2];
        \\            if third == 0x85_u8 or third == 0x8C_u8 {
        \\                return false;
        \\            }
        \\        }
        \\        idx += 1_usize;
        \\    }
        \\    true
        \\}
        \\
        \\/| Verifies `parse_from_slice` zero-allocation invariants (`alloc_seq == 0`) across all `STD-04` §1 features.
        \\fn is_zero_alloc_cli_parser_ok() -> bool {
        \\    cx.mem.enable_alloc_telemetry();
        \\    cx.mem.reset_alloc_telemetry();
        \\
        \\    let min_argv: [str; 2] = ["cx-gate2", "src/main.cx"];
        \\    let def_ok: bool = match cli.parse_from_slice[Gate2BuildOpts](&min_argv) {
        \\        .Ok(opts) => opts.jobs == 4_u16
        \\            and opts.color
        \\            and opts.output.is_empty()
        \\            and not opts.quiet
        \\            and opts.verbose == 0_u8
        \\            and opts.input == "src/main.cx",
        \\        .Err(_) => false,
        \\    };
        \\
        \\    let full_argv: [str; 7] = [
        \\        "cx-gate2",
        \\        "-vvq",
        \\        "--no-color",
        \\        "--jobs=16",
        \\        "--output=out/app",
        \\        "--",
        \\        "--literal-input.cx",
        \\    ];
        \\    let full_ok: bool = match cli.parse_from_slice[Gate2BuildOpts](&full_argv) {
        \\        .Ok(opts) => opts.verbose == 2_u8
        \\            and opts.quiet
        \\            and not opts.color
        \\            and opts.jobs == 16_u16
        \\            and opts.output == "out/app"
        \\            and opts.input == "--literal-input.cx",
        \\        .Err(_) => false,
        \\    };
        \\
        \\    let sub_argv: [str; 5] = ["cx-router", "b", "-vq", "--jobs=8", "lib.cx"];
        \\    let sub_ok: bool = match cli.parse_from_slice[Gate2RouterCmd](&sub_argv) {
        \\        .Ok(cmd) => match cmd {
        \\            .Build(pay) => pay.verbose == 1_u8
        \\                and pay.quiet
        \\                and pay.jobs == 8_u16
        \\                and pay.color
        \\                and pay.input == "lib.cx",
        \\            _ => false,
        \\        },
        \\        .Err(_) => false,
        \\    };
        \\    let alias_argv: [str; 2] = ["cx-router", "c"];
        \\    let alias_ok: bool = cli.parse_from_slice[Gate2RouterCmd](&alias_argv) == .Ok(.Check);
        \\
        \\    let typo_flag_argv: [str; 2] = ["cx-gate2", "--ouptut"];
        \\    let typo_flag_ok: bool = match cli.parse_from_slice[Gate2BuildOpts](&typo_flag_argv) {
        \\        .Err(.UnknownFlag { token, suggestion }) => token == "--ouptut" and suggestion == .Some("output"),
        \\        _ => false,
        \\    };
        \\    let typo_sub_argv: [str; 2] = ["cx-router", "bulid"];
        \\    let typo_sub_ok: bool = match cli.parse_from_slice[Gate2RouterCmd](&typo_sub_argv) {
        \\        .Err(.UnknownSubcommand { token, suggestion }) => token == "bulid" and suggestion == .Some("build"),
        \\        _ => false,
        \\    };
        \\
        \\    let help_argv: [str; 2] = ["cx-gate2", "--help"];
        \\    let help_ok: bool = match cli.parse_from_slice[Gate2BuildOpts](&help_argv) {
        \\        .Err(.HelpRequested(card)) => card.contains("cx-gate2 1.4.0")
        \\            and card.contains("--[no-]color")
        \\            and card.contains(glyphs.CORNER_TL),
        \\        _ => false,
        \\    };
        \\    let ver_argv: [str; 2] = ["cx-gate2", "--version"];
        \\    let ver_ok: bool = cli.parse_from_slice[Gate2BuildOpts](&ver_argv) == .Err(.VersionRequested("1.4.0"));
        \\
        \\    let bash_argv: [str; 2] = ["cx-gate2", "--completions=bash"];
        \\    let zsh_argv: [str; 2] = ["cx-gate2", "--completions=zsh"];
        \\    let fish_argv: [str; 2] = ["cx-gate2", "--completions=fish"];
        \\    let pwsh_argv: [str; 2] = ["cx-router", "--completions=pwsh"];
        \\    let comp_ok: bool = (match cli.parse_from_slice[Gate2BuildOpts](&bash_argv) {
        \\        .Err(.CompletionsRequested { shell, script }) => shell == ShellKind.Bash
        \\            and script.contains("--no-color"),
        \\        _ => false,
        \\    }) and (match cli.parse_from_slice[Gate2BuildOpts](&zsh_argv) {
        \\        .Err(.CompletionsRequested { shell, script }) => shell == ShellKind.Zsh
        \\            and script.contains("#compdef cx-gate2"),
        \\        _ => false,
        \\    }) and (match cli.parse_from_slice[Gate2BuildOpts](&fish_argv) {
        \\        .Err(.CompletionsRequested { shell, script }) => shell == ShellKind.Fish
        \\            and script.contains("complete -c cx-gate2"),
        \\        _ => false,
        \\    }) and (match cli.parse_from_slice[Gate2RouterCmd](&pwsh_argv) {
        \\        .Err(.CompletionsRequested { shell, script }) => shell == ShellKind.Pwsh
        \\            and script.contains("Register-ArgumentCompleter"),
        \\        _ => false,
        \\    });
        \\
        \\    let snap = cx.mem.snapshot_alloc_telemetry();
        \\    cx.mem.disable_alloc_telemetry();
        \\
        \\    snap.alloc_seq == 0_u64
        \\        and snap.cumulative_allocs == 0_u64
        \\        and def_ok
        \\        and full_ok
        \\        and sub_ok
        \\        and alias_ok
        \\        and typo_flag_ok
        \\        and typo_sub_ok
        \\        and help_ok
        \\        and ver_ok
        \\        and comp_ok
        \\}
        \\
        \\/| Verifies `NO_COLOR=1` monochrome 8-lane `render_diagnostic`, `render_box_table`, and Myers `TransactionalPatcher`.
        \\fn is_monochrome_render_snapshots_ok() -> bool {
        \\    unsafe {
        \\        env.set_var("NO_COLOR", "1")
        \\    } catch {};
        \\    let caps = TermCaps.detect(1, choice: .Auto);
        \\    unsafe {
        \\        env.remove_var("NO_COLOR")
        \\    } catch {};
        \\    if caps.color_enabled {
        \\        return false;
        \\    }
        \\
        \\    var scratch: [u8; 8_192] = [0_u8; 8_192];
        \\    let src = "l0\nl1\nl2\nl3\nl4\nl5\nl6\nl7\nl8\n";
        \\    var spans: [LabeledSpanView; 8] = [LabeledSpanView {
        \\        span: SourceSpanView {
        \\            file_path: "lanes.cx",
        \\            source: src,
        \\            start_byte: 0,
        \\            end_byte: 26,
        \\            start_line: 0,
        \\            end_line: 8,
        \\        },
        \\        label: "lane",
        \\        is_primary: false,
        \\    }; 8];
        \\    var li = 0_usize;
        \\    while li < 8_usize {
        \\        let s_line = li as u32;
        \\        spans[li] = LabeledSpanView {
        \\            span: SourceSpanView {
        \\                file_path: "lanes.cx",
        \\                source: src,
        \\                start_byte: s_line * 3_u32,
        \\                end_byte: 26_u32,
        \\                start_line: s_line,
        \\                end_line: 8_u32,
        \\            },
        \\            label: if li == 0_usize => "primary bridge" else "nested bridge",
        \\            is_primary: li == 0_usize,
        \\        };
        \\        li += 1_usize;
        \\    }
        \\    let notes: [str; 1] = ["8 simultaneous multiline bridge lanes verified"];
        \\    let report = DiagReportView {
        \\        severity: .Error,
        \\        code: "E0306",
        \\        title: "region escape across nested scopes",
        \\        spans: &spans,
        \\        notes: &notes,
        \\        help: .Some("hoist arena lifetime above escaping borrow"),
        \\    };
        \\
        \\    var diag_sw = SliceWriter.new(&mut scratch);
        \\    var diag_w: Writer = diag_sw.as_writer();
        \\    cx.mem.enable_alloc_telemetry();
        \\    cx.mem.reset_alloc_telemetry();
        \\    let diag_res = cli.render_diagnostic(&mut diag_w, &report, caps: caps);
        \\    let diag_alloc = cx.mem.snapshot_alloc_telemetry();
        \\    cx.mem.disable_alloc_telemetry();
        \\    if diag_res is .Err(_) or diag_alloc.alloc_seq != 0_u64 {
        \\        return false;
        \\    }
        \\    let diag_bytes: &[u8] = diag_sw.written();
        \\    let diag_str: str = str.from_utf8(diag_bytes) catch return false;
        \\    let diag_ok: bool = is_strictly_monochrome_lf(diag_bytes)
        \\        and diag_str.starts_with("╭─ ✗ E0306 │ region escape across nested scopes\n")
        \\        and diag_str.contains("│  ▸ lanes.cx:1:1\n")
        \\        and diag_str.contains("│ │ │ │ │ │ │ ╭─l7\n")
        \\        and diag_str.contains("├─ • note: 8 simultaneous multiline bridge lanes verified\n")
        \\        and diag_str.ends_with("╰─ ▸ help: hoist arena lifetime above escaping borrow\n");
        \\
        \\    var tbl_sw = SliceWriter.new(&mut scratch);
        \\    var tbl_w: Writer = tbl_sw.as_writer();
        \\    let cols: [ColumnSpec; 3] = [
        \\        ColumnSpec { header: "Module", align: ColAlign.Left, min_width: 8, max_width: 16 },
        \\        ColumnSpec { header: "Allocs", align: ColAlign.Right, min_width: 6, max_width: 10 },
        \\        ColumnSpec { header: "Status", align: ColAlign.Center, min_width: 6, max_width: 8 },
        \\    ];
        \\    let r0: [str; 3] = ["cx.cli", "0", "PASS"];
        \\    let r1: [str; 3] = ["cx.serde", "0", "PASS"];
        \\    let rows: [&[str]; 2] = [&r0, &r1];
        \\    cx.mem.enable_alloc_telemetry();
        \\    cx.mem.reset_alloc_telemetry();
        \\    let tbl_res = cli.render_box_table(
        \\        &mut tbl_w,
        \\        &cols,
        \\        &rows,
        \\        title: .Some("STD-04 Gate"),
        \\        caps: caps,
        \\    );
        \\    let tbl_alloc = cx.mem.snapshot_alloc_telemetry();
        \\    cx.mem.disable_alloc_telemetry();
        \\    if tbl_res is .Err(_) or tbl_alloc.alloc_seq != 0_u64 {
        \\        return false;
        \\    }
        \\    let tbl_bytes: &[u8] = tbl_sw.written();
        \\    let tbl_str: str = str.from_utf8(tbl_bytes) catch return false;
        \\    let expected_tbl = "
        \\        ╭────────────────────────────╮
        \\        │ ▸ STD-04 Gate              │
        \\        ├──────────┬────────┬────────┤
        \\        │ Module   │ Allocs │ Status │
        \\        ├──────────┼────────┼────────┤
        \\        │ cx.cli   │      0 │  PASS  │
        \\        │ cx.serde │      0 │  PASS  │
        \\        ╰──────────┴────────┴────────╯\n
        \\        ";
        \\    let tbl_ok: bool = is_strictly_monochrome_lf(tbl_bytes) and tbl_str == expected_tbl;
        \\
        \\    var mem_arena = Arena.new();
        \\    let old_src = "[package]\nname = \"demo\"\nversion = \"0.1.0\"\n";
        \\    let edits: [ByteTextEdit; 1] = [
        \\        ByteTextEdit { start_byte: 35_u32, end_byte: 40_u32, replacement: "0.2.0" },
        \\    ];
        \\    let new_src: str = TransactionalPatcher.apply_in_memory(
        \\        &mut mem_arena,
        \\        old_src,
        \\        &edits,
        \\    ) catch {
        \\        own mem_arena.release();
        \\        return false;
        \\    };
        \\    var patch_arena = Arena.new();
        \\    var patcher = TransactionalPatcher.new(&mut patch_arena);
        \\    if patcher.stage_edits("corex.toml", &edits) is .Err(_) {
        \\        own patch_arena.release();
        \\        own mem_arena.release();
        \\        return false;
        \\    }
        \\    var diff_sw = SliceWriter.new(&mut scratch);
        \\    var diff_w: Writer = diff_sw.as_writer();
        \\    if patcher.preview_unified_diff(
        \\        &mut diff_w,
        \\        "corex.toml",
        \\        old_src,
        \\        new_src,
        \\        caps: caps,
        \\    ) is .Err(_) {
        \\        own patch_arena.release();
        \\        own mem_arena.release();
        \\        return false;
        \\    }
        \\    let diff_bytes: &[u8] = diff_sw.written();
        \\    let diff_str: str = str.from_utf8(diff_bytes) catch {
        \\        own patch_arena.release();
        \\        own mem_arena.release();
        \\        return false;
        \\    };
        \\    let diff_ok: bool = is_strictly_monochrome_lf(diff_bytes)
        \\        and new_src == "[package]\nname = \"demo\"\nversion = \"0.2.0\"\n"
        \\        and diff_str.contains("corex.toml")
        \\        and diff_str.contains("- version = \"0.1.0\"\n")
        \\        and diff_str.contains("+ version = \"0.2.0\"\n")
        \\        and diff_str.contains(glyphs.CORNER_TL)
        \\        and diff_str.contains(glyphs.CORNER_BL);
        \\    own patch_arena.release();
        \\    own mem_arena.release();
        \\
        \\    diag_ok and tbl_ok and diff_ok
        \\}
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\/| Entrypoint running Gate 2 zero-allocation CLI and monochrome snapshot checks.
        \\pub fn main() -> i32 {
        \\    if not is_zero_alloc_cli_parser_ok() {
        \\        return 1;
        \\    }
        \\    if not is_monochrome_render_snapshots_ok() {
        \\        return 2;
        \\    }
        \\    0
        \\}
    ++ "\n";
    try verifyFourTierDevAndRelease(allocator, io, "gate2_cli_snaps", gate2_app_src, null, 0);

    // [2] Negative `compile_fail` schema validation tests (`E0510` compile assertion failure):
    try expectCompileFail(
        allocator,
        io,
        "gate2_neg_dup_short_flag",
        \\use cx.cli;
        \\@cli_command(name: "bad-dup-short", version: "0.1.0")
        \\struct BadDupShort {
        \\    @flag(short: .Some('v'), long: "alpha")
        \\    alpha: bool = false,
        \\    @flag(short: .Some('v'), long: "verbose")
        \\    verbose: bool = false,
        \\}
        \\pub fn main() -> i32 {
        \\    let argv: [str; 1] = ["bad-dup-short"];
        \\    _ = cli.parse_from_slice[BadDupShort](&argv).ok();
        \\    0
        \\}
    ++ "\n",
        .e0510_compile_assertion_failed,
    );

    try expectCompileFail(
        allocator,
        io,
        "gate2_neg_dup_long_flag",
        \\use cx.cli;
        \\@cli_command(name: "bad-dup-long", version: "0.1.0")
        \\struct BadDupLong {
        \\    @flag(short: .Some('a'), long: "verbose")
        \\    first_v: bool = false,
        \\    @flag(short: .Some('b'), long: "verbose")
        \\    second_v: bool = false,
        \\}
        \\pub fn main() -> i32 {
        \\    let argv: [str; 1] = ["bad-dup-long"];
        \\    _ = cli.parse_from_slice[BadDupLong](&argv).ok();
        \\    0
        \\}
    ++ "\n",
        .e0510_compile_assertion_failed,
    );

    try expectCompileFail(
        allocator,
        io,
        "gate2_neg_unsorted_long_flags",
        \\use cx.cli;
        \\@cli_command(name: "bad-order", version: "0.1.0")
        \\struct BadFlagOrder {
        \\    @flag(short: .Some('z'), long: "zebra")
        \\    zebra: bool = false,
        \\    @flag(short: .Some('a'), long: "alpha")
        \\    alpha: bool = false,
        \\}
        \\pub fn main() -> i32 {
        \\    let argv: [str; 1] = ["bad-order"];
        \\    _ = cli.parse_from_slice[BadFlagOrder](&argv).ok();
        \\    0
        \\}
    ++ "\n",
        .e0510_compile_assertion_failed,
    );

    try expectCompileFail(
        allocator,
        io,
        "gate2_neg_unsorted_subcommands",
        \\use cx.cli;
        \\@cli_command(name: "bad-sub-order", version: "0.1.0")
        \\enum BadSubOrder {
        \\    @cli_subcommand(name: "zeta", about: "Zeta")
        \\    Zeta,
        \\    @cli_subcommand(name: "alpha", about: "Alpha")
        \\    Alpha,
        \\}
        \\pub fn main() -> i32 {
        \\    let argv: [str; 2] = ["bad-sub-order", "alpha"];
        \\    _ = cli.parse_from_slice[BadSubOrder](&argv).ok();
        \\    0
        \\}
    ++ "\n",
        .e0510_compile_assertion_failed,
    );

    try expectCompileFail(
        allocator,
        io,
        "gate2_neg_reserved_help_collision",
        \\use cx.cli;
        \\@cli_command(name: "bad-help", version: "0.1.0")
        \\struct BadReservedHelp {
        \\    @flag(short: .Some('h'), long: "help")
        \\    help: bool = false,
        \\}
        \\pub fn main() -> i32 {
        \\    let argv: [str; 1] = ["bad-help"];
        \\    _ = cli.parse_from_slice[BadReservedHelp](&argv).ok();
        \\    0
        \\}
    ++ "\n",
        .e0510_compile_assertion_failed,
    );

    try expectCompileFail(
        allocator,
        io,
        "gate2_neg_positional_before_flag",
        \\use cx.cli;
        \\@cli_command(name: "bad-pos", version: "0.1.0")
        \\struct BadPosBeforeFlag {
        \\    @arg(value_name: "INPUT", positional: true)
        \\    input: str = "",
        \\    @flag(short: .Some('q'), long: "quiet")
        \\    quiet: bool = false,
        \\}
        \\pub fn main() -> i32 {
        \\    let argv: [str; 1] = ["bad-pos"];
        \\    _ = cli.parse_from_slice[BadPosBeforeFlag](&argv).ok();
        \\    0
        \\}
    ++ "\n",
        .e0510_compile_assertion_failed,
    );
}

// --------------- Gate 3: Serde 4-Tier & Bounds ----------------

test "test_std04_gate3_serde_json_toml_bin_four_tier_parity_and_untrusted_bounds" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const serde_swar_probe_src =
        \\/# Gate 3 Stage-1 SIMD vs SWAR JsonTape Differential Probe (`cx.__std04_probe`)
        \\/#
        \\/# Compares `json.parse_tape` (`4 x Simd[u8, 16]`) against `json.parse_tape_swar` word-for-word.
        \\
        \\use cx.mem.Arena;
        \\use cx.serde.{__std04_parse_tape_swar, json};
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\/| Returns `true` when Stage-1 SIMD and SWAR `JsonTape` builders emit bit-identical `words` and `string_buf`.
        \\pub fn is_simd_vs_swar_tape_identical(raw_utf8: &[u8], /) -> bool {
        \\    var simd_arena = Arena.new();
        \\    var swar_arena = Arena.new();
        \\    let simd_res = json.parse_tape(&mut simd_arena, raw_utf8);
        \\    let swar_res = __std04_parse_tape_swar(&mut swar_arena, raw_utf8);
        \\    var is_equal = false;
        \\    match simd_res {
        \\        .Ok(simd_tape) => match swar_res {
        \\            .Ok(swar_tape) => {
        \\                let simd_w: &[json.TapeWord] = simd_tape.words;
        \\                let swar_w: &[json.TapeWord] = swar_tape.words;
        \\                if simd_w.len() == swar_w.len()
        \\                    and simd_tape.string_buf == swar_tape.string_buf {
        \\                    is_equal = true;
        \\                    var idx = 0_usize;
        \\                    while idx < simd_w.len() and idx < swar_w.len() {
        \\                        if simd_w[idx].raw != swar_w[idx].raw {
        \\                            is_equal = false;
        \\                            break;
        \\                        }
        \\                        idx += 1_usize;
        \\                    }
        \\                }
        \\            },
        \\            .Err(_) => {},
        \\        },
        \\        .Err(simd_err) => match swar_res {
        \\            .Ok(_) => {},
        \\            .Err(swar_err) => {
        \\                is_equal = simd_err == swar_err;
        \\            },
        \\        },
        \\    }
        \\    own swar_arena.release();
        \\    own simd_arena.release();
        \\    is_equal
        \\}
    ++ "\n";

    const gate3_app_src =
        \\/# Gate 3 Serde JSON, TOML, and Binary 4-Tier Differential & Security Bounds Probe
        \\/#
        \\/# Exercises `@derive(Serialize, Deserialize)` structs and tagged enums across JSON, TOML, and Binary,
        \\/# multi-block `> 64 B` SIMD-vs-SWAR `JsonTape`, `\uD83D\uDE80` surrogates, Eisel–Lemire floats, & LSP frames.
        \\/#
        \\/# Validates `TomlSpec.V1_1` vs `V1_0`, lossless CST token concatenation, surgical `TomlEditor` comment retention,
        \\/# LEB128/ZigZag binary round-trips, OOM-DoS prealloc cap rejection, and `MAX_*_DEPTH = 64` fail-closed bounds.
        \\
        \\use cx.__std04_probe;
        \\use cx.col.Vec;
        \\use cx.io.{BufReader, ByteReader, SliceWriter, Writer};
        \\use cx.mem.Arena;
        \\use cx.serde;
        \\use cx.str.String;
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Strict struct exercising `rename`, `skip`, `skip_if_none`, `default_if_missing`, and `deny_unknown_fields`.
        \\@derive(Equatable, Debug, Serialize, Deserialize)
        \\@serde(deny_unknown_fields: true)
        \\struct Gate3Manifest {
        \\    /| Explicit wire rename `"pkg-name"`.
        \\    @serde(rename: .Some("pkg-name"))
        \\    name: String,
        \\    /| Optional description omitted when `.None`.
        \\    @serde(skip_if_none: true, default_if_missing: true)
        \\    note: String? = .None,
        \\    /| Defaulted worker count when absent on wire (`0` via `@default_init` or explicit value).
        \\    @serde(default_if_missing: true)
        \\    workers: u32 = 0,
        \\    /| Transient field skipped on both serialize and deserialize.
        \\    @serde(skip: true)
        \\    transient_tag: u64 = 0,
        \\}
        \\
        \\/| Internally tagged enum exercising `@serde(tag: .Some("op"), rename_all: .SnakeCase)`.
        \\@derive(Equatable, Debug, Serialize, Deserialize)
        \\@serde(tag: .Some("op"), rename_all: .SnakeCase)
        \\enum Gate3RpcEvent {
        \\    /| Unit variant (`{"op":"ping_now"}`).
        \\    PingNow,
        \\    /| Struct payload variant (`{"op":"compile_unit","files":12,"release":true}`).
        \\    CompileUnit {
        \\        /| File count.
        \\        files: u32,
        \\        /| Release mode flag.
        \\        release: bool,
        \\    },
        \\}
        \\
        \\/| Minimal LSP JSON-RPC 2.0 request payload for `write_lsp_frame` / `read_lsp_frame`.
        \\@derive(Equatable, Debug, Serialize, Deserialize)
        \\struct Gate3LspPing {
        \\    /| JSON-RPC protocol version (`"2.0"`).
        \\    jsonrpc: String,
        \\    /| Request identifier.
        \\    id: u32,
        \\    /| Method name.
        \\    method: String,
        \\}
        \\
        \\// -------------------------------------- INTERNALS --------------------------------------
        \\/| Verifies `@derive(Serialize, Deserialize)` structs, enums, and `deny_unknown_fields` across JSON, TOML, and Binary.
        \\fn is_derive_and_formats_ok() -> bool {
        \\    var arena = Arena.new();
        \\    var m_name = String.new();
        \\    m_name.push_str("corex-demo");
        \\    let orig = Gate3Manifest {
        \\        name: own m_name,
        \\        note: .None,
        \\        workers: 8_u32,
        \\        transient_tag: 999_u64,
        \\    };
        \\
        \\    let json_txt: String = serde.json.to_string(&orig) catch {
        \\        own arena.release();
        \\        return false;
        \\    };
        \\    if json_txt.as_str().contains("note") or json_txt.as_str().contains("transient_tag") {
        \\        own arena.release();
        \\        return false;
        \\    }
        \\
        \\    var from_j_ok = false;
        \\    {
        \\        let from_j: Gate3Manifest = serde.json.from_str[Gate3Manifest](
        \\            &mut arena,
        \\            "{\"pkg-name\":\"corex-demo\"}",
        \\        ) catch {
        \\            own arena.release();
        \\            return false;
        \\        };
        \\        from_j_ok = from_j.name.as_str() == "corex-demo"
        \\            and from_j.note is .None
        \\            and from_j.workers == 0_u32
        \\            and from_j.transient_tag == 0_u64;
        \\    }
        \\
        \\    let reject_unk: bool = match serde.json.from_str[Gate3Manifest](
        \\        &mut arena,
        \\        "{\"pkg-name\":\"corex-demo\",\"rogue\":1}",
        \\    ) {
        \\        .Err(err_v) => err_v.kind == serde.SerdeErrorKind.UnknownField,
        \\        .Ok(_) => false,
        \\    };
        \\
        \\    let toml_txt: String = serde.toml.to_string(&orig) catch {
        \\        own arena.release();
        \\        return false;
        \\    };
        \\    var from_t_ok = false;
        \\    {
        \\        let from_t: Gate3Manifest = serde.toml.from_str[Gate3Manifest](
        \\            &mut arena,
        \\            toml_txt.as_str(),
        \\        ) catch {
        \\            own arena.release();
        \\            return false;
        \\        };
        \\        from_t_ok = from_t.name.as_str() == "corex-demo" and from_t.workers == 8_u32;
        \\    }
        \\
        \\    var bin_scratch: [u8; 128] = [0_u8; 128];
        \\    let bin_bytes: &[u8] = serde.bin.to_slice(&mut bin_scratch, &orig) catch {
        \\        own arena.release();
        \\        return false;
        \\    };
        \\    var from_b_ok = false;
        \\    {
        \\        let from_b: Gate3Manifest = serde.bin.from_slice[Gate3Manifest](
        \\            &mut arena,
        \\            bin_bytes,
        \\        ) catch {
        \\            own arena.release();
        \\            return false;
        \\        };
        \\        from_b_ok = from_b.name.as_str() == "corex-demo" and from_b.workers == 8_u32;
        \\    }
        \\
        \\    let ev = Gate3RpcEvent.CompileUnit { files: 12_u32, release: true };
        \\    let ev_json: String = serde.json.to_string(&ev) catch {
        \\        own arena.release();
        \\        return false;
        \\    };
        \\    var ev_rt_ok = false;
        \\    {
        \\        let ev_rt: Gate3RpcEvent = serde.json.from_str[Gate3RpcEvent](
        \\            &mut arena,
        \\            ev_json.as_str(),
        \\        ) catch {
        \\            own arena.release();
        \\            return false;
        \\        };
        \\        ev_rt_ok = ev_rt == ev;
        \\    }
        \\    let ev_bin: Vec[u8] = serde.bin.to_vec(&ev) catch {
        \\        own arena.release();
        \\        return false;
        \\    };
        \\    var ev_bin_ok = false;
        \\    {
        \\        let ev_bin_rt: Gate3RpcEvent = serde.bin.from_slice[Gate3RpcEvent](
        \\            &mut arena,
        \\            ev_bin.as_slice(),
        \\        ) catch {
        \\            own arena.release();
        \\            return false;
        \\        };
        \\        ev_bin_ok = ev_bin_rt == ev;
        \\    }
        \\    own arena.release();
        \\
        \\    from_j_ok
        \\        and reject_unk
        \\        and from_t_ok
        \\        and from_b_ok
        \\        and ev_json.as_str().contains("\"op\":\"compile_unit\"")
        \\        and ev_rt_ok
        \\        and ev_bin_ok
        \\}
        \\
        \\/| Verifies multi-block `> 64 B` SIMD-vs-SWAR JSON, `\uD83D\uDE80` surrogates, Eisel–Lemire floats, and LSP framing.
        \\fn is_json_surrogate_float_lsp_ok() -> bool {
        \\    var arena = Arena.new();
        \\
        \\    let multi_json = "
        \\        {
        \\          \"alpha\": \"0123456789abcdef0123456789abcdef0123456789abcdef\",
        \\          \"pair\": \"\\uD83D\\uDE80\",
        \\          \"tail\": [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
        \\        }
        \\        ";
        \\    if multi_json.len() <= 128_usize
        \\        or not __std04_probe.is_simd_vs_swar_tape_identical(multi_json.as_bytes()) {
        \\        own arena.release();
        \\        return false;
        \\    }
        \\    var tape_len = 0_usize;
        \\    {
        \\        let tape = serde.json.parse_tape(&mut arena, multi_json.as_bytes()) catch {
        \\            own arena.release();
        \\            return false;
        \\        };
        \\        tape_len = tape.words.len();
        \\    }
        \\    let exp_utf8: [u8; 4] = [0xF0_u8, 0x9F_u8, 0x9A_u8, 0x80_u8];
        \\    var surr_ok = false;
        \\    {
        \\        let decoded_pair: String = serde.json.from_str[String](
        \\            &mut arena,
        \\            "\"\\uD83D\\uDE80\"",
        \\        ) catch {
        \\            own arena.release();
        \\            return false;
        \\        };
        \\        surr_ok = decoded_pair.as_bytes() == exp_utf8[0..4];
        \\    }
        \\    if tape_len < 16_usize or not surr_ok {
        \\        own arena.release();
        \\        return false;
        \\    }
        \\
        \\    let f_pos_zero: f64 = serde.json.from_str[f64](&mut arena, "0.0") catch {
        \\        own arena.release();
        \\        return false;
        \\    };
        \\    let f_neg_zero: f64 = serde.json.from_str[f64](&mut arena, "-0.0") catch {
        \\        own arena.release();
        \\        return false;
        \\    };
        \\    let f_sub_edge: f64 = serde.json.from_str[f64](&mut arena, "1e-308") catch {
        \\        own arena.release();
        \\        return false;
        \\    };
        \\    let f_max_edge: f64 = serde.json.from_str[f64](&mut arena, "1.7976931348623157e308") catch {
        \\        own arena.release();
        \\        return false;
        \\    };
        \\    let f_mid_tie: f64 = serde.json.from_str[f64](
        \\        &mut arena,
        \\        "1.00000000000000011102230246251565404236316680908203125",
        \\    ) catch {
        \\        own arena.release();
        \\        return false;
        \\    };
        \\    let floats_ok: bool = @bit_cast[u64](f_pos_zero) == 0_u64
        \\        and @bit_cast[u64](f_neg_zero) == 0x8000_0000_0000_0000_u64
        \\        and f_sub_edge > 0.0
        \\        and f_sub_edge < 1.0e-307
        \\        and @bit_cast[u64](f_max_edge) == 0x7FEF_FFFF_FFFF_FFFF_u64
        \\        and @bit_cast[u64](f_mid_tie) == 0x3FF0_0000_0000_0000_u64;
        \\
        \\    var ver_s = String.new();
        \\    ver_s.push_str("2.0");
        \\    var meth_s = String.new();
        \\    meth_s.push_str("shutdown");
        \\    let ping = Gate3LspPing { jsonrpc: own ver_s, id: 7_u32, method: own meth_s };
        \\    var wire_buf: [u8; 256] = [0_u8; 256];
        \\    var sw = SliceWriter.new(&mut wire_buf);
        \\    var out_w: Writer = sw.as_writer();
        \\    if serde.json.write_lsp_frame(&mut out_w, &ping) is .Err(_) {
        \\        own arena.release();
        \\        return false;
        \\    }
        \\    let framed: &[u8] = sw.written();
        \\    let framed_str: str = cx.str.from_utf8(framed) catch "";
        \\    var br = ByteReader.new(framed);
        \\    var rbuf: [u8; 128] = [0_u8; 128];
        \\    var buf_rd = BufReader.over_slice(br.as_reader(), &mut rbuf);
        \\    let lsp_ok: bool = match serde.json.read_lsp_frame(&mut arena, &mut buf_rd) {
        \\        .Ok(frame_tape) => frame_tape.words.len() >= 6_usize
        \\            and framed_str.starts_with("Content-Length: "),
        \\        .Err(_) => false,
        \\    };
        \\    own arena.release();
        \\
        \\    floats_ok and lsp_ok
        \\}
        \\
        \\/| Verifies `TomlSpec.V1_1` vs `V1_0`, lossless CST token round-trip, and surgical `TomlEditor` comment preservation.
        \\fn is_toml_v11_cst_and_editor_ok() -> bool {
        \\    var cst_arena = Arena.new();
        \\
        \\    let v11_doc = "inline = {\n  alpha = \"\\e\\x41\",\n  when = 07:32,\n}\n";
        \\    let v11_ok: bool = serde.toml.parse_cst(&mut cst_arena, v11_doc, spec: .V1_1) is .Ok(_);
        \\    let v10_rej: bool = match serde.toml.parse_cst(&mut cst_arena, v11_doc, spec: .V1_0) {
        \\        .Err(err_v) => err_v.kind == serde.SerdeErrorKind.V1_0ForbiddenConstruct,
        \\        .Ok(_) => false,
        \\    };
        \\    let v10_esc_rej: bool = match serde.toml.parse_cst(&mut cst_arena, "k = \"\\e\"\n", spec: .V1_0) {
        \\        .Err(err_v) => err_v.kind == serde.SerdeErrorKind.V1_0ForbiddenConstruct,
        \\        .Ok(_) => false,
        \\    };
        \\    let v10_sec_rej: bool = match serde.toml.parse_cst(&mut cst_arena, "t = 07:32\n", spec: .V1_0) {
        \\        .Err(err_v) => err_v.kind == serde.SerdeErrorKind.V1_0ForbiddenConstruct,
        \\        .Ok(_) => false,
        \\    };
        \\
        \\    let orig_toml = "
        \\        # Workspace manifest header
        \\
        \\        [package]
        \\        name = \"corex\" # inline name comment
        \\        legacy = true # drop me
        \\        features = [\"simd\", \"old\"]
        \\
        \\        # Next section doc comment
        \\        [profile]
        \\        lto = false
        \\        ";
        \\    let cst = serde.toml.parse_cst(&mut cst_arena, orig_toml) catch {
        \\        own cst_arena.release();
        \\        return false;
        \\    };
        \\    let src_bytes: &[u8] = cst.tokens.source.as_bytes();
        \\    let offs: &[u32] = cst.tokens.tokens.byte_offset;
        \\    let lens: &[u16] = cst.tokens.tokens.byte_len;
        \\    var concat_bytes = Vec[u8].with_capacity(src_bytes.len());
        \\    var ti = 0_usize;
        \\    while ti < offs.len() and ti < lens.len() {
        \\        let start_i = offs[ti] as usize;
        \\        let end_i: usize = start_i + (lens[ti] as usize);
        \\        if start_i <= end_i and end_i <= src_bytes.len() {
        \\            concat_bytes.extend_from_slice(src_bytes[start_i..end_i]);
        \\        }
        \\        ti += 1_usize;
        \\    }
        \\    let lossless_ok: bool = concat_bytes.as_slice() == src_bytes;
        \\
        \\    var edit_arena = Arena.new();
        \\    var editor = serde.toml.TomlEditor.new(&mut edit_arena, &cst);
        \\    let pkg_sec: [str; 1] = ["package"];
        \\    editor.set_key(&pkg_sec, "name", "\"corex-next\"");
        \\    let removed_key: bool = editor.remove_key(&pkg_sec, "legacy");
        \\    let pushed_uniq: bool = editor.array_push_unique(&pkg_sec, "features", "\"tls\"");
        \\    let pushed_dup: bool = editor.array_push_unique(&pkg_sec, "features", "\"simd\"");
        \\    let removed_arr: bool = editor.array_remove(&pkg_sec, "features", "\"old\"");
        \\    let patched: str = editor.apply_to_str();
        \\    let expected_patched = "
        \\        # Workspace manifest header
        \\
        \\        [package]
        \\        name = \"corex-next\" # inline name comment
        \\        features = [\"simd\", \"tls\"]
        \\
        \\        # Next section doc comment
        \\        [profile]
        \\        lto = false
        \\        ";
        \\    let editor_ok: bool = removed_key
        \\        and pushed_uniq
        \\        and (not pushed_dup)
        \\        and removed_arr
        \\        and patched == expected_patched;
        \\    own edit_arena.release();
        \\    own cst_arena.release();
        \\
        \\    v11_ok and v10_rej and v10_esc_rej and v10_sec_rej and lossless_ok and editor_ok
        \\}
        \\
        \\/| Verifies `cx.serde.bin` LEB128+ZigZag round-trips, OOM-DoS cap rejection (`alloc_seq == 0`), and `MAX_*_DEPTH = 64` bounds.
        \\fn is_bin_and_fail_closed_bounds_ok() -> bool {
        \\    var arena = Arena.new();
        \\
        \\    let signed_edges: [i64; 5] = [i64.MIN, -123_456_789_i64, -1_i64, 0_i64, i64.MAX];
        \\    let encoded_i64: Vec[u8] = serde.bin.to_vec(&signed_edges) catch {
        \\        own arena.release();
        \\        return false;
        \\    };
        \\    var leb_ok = false;
        \\    {
        \\        let decoded_i64: [i64; 5] = serde.bin.from_slice[[i64; 5]](
        \\            &mut arena,
        \\            encoded_i64.as_slice(),
        \\        ) catch {
        \\            own arena.release();
        \\            return false;
        \\        };
        \\        leb_ok = decoded_i64 == signed_edges;
        \\    }
        \\
        \\    let do_not_alloc_frame: [u8; 4] = [0xC0_u8, 0x84_u8, 0x3D_u8, 0x00_u8];
        \\    cx.mem.enable_alloc_telemetry();
        \\    cx.mem.reset_alloc_telemetry();
        \\    let cap_rej: bool = match serde.bin.from_slice[Vec[u64]](
        \\        &mut arena,
        \\        &do_not_alloc_frame,
        \\        max_bytes: 64_usize,
        \\    ) {
        \\        .Err(err_v) => err_v.kind == serde.SerdeErrorKind.PayloadTooLarge,
        \\        .Ok(_) => false,
        \\    };
        \\    let rem_rej: bool = match serde.bin.from_slice[Vec[u64]](
        \\        &mut arena,
        \\        &do_not_alloc_frame,
        \\        max_bytes: 4_000_000_usize,
        \\    ) {
        \\        .Err(err_v) => err_v.kind == serde.SerdeErrorKind.UnexpectedToken,
        \\        .Ok(_) => false,
        \\    };
        \\    let bin_alloc_snap = cx.mem.snapshot_alloc_telemetry();
        \\    cx.mem.disable_alloc_telemetry();
        \\    let oom_dos_ok: bool = cap_rej and rem_rej and bin_alloc_snap.alloc_seq == 0_u64;
        \\
        \\    var deep_json = Vec[u8].with_capacity(132_usize);
        \\    var deep_toml = String.with_capacity(140_usize);
        \\    deep_toml.push_str("arr = ");
        \\    var di = 0_usize;
        \\    while di < 65_usize {
        \\        deep_json.push(b'[');
        \\        deep_toml.push_char('[');
        \\        di += 1_usize;
        \\    }
        \\    var dj = 0_usize;
        \\    while dj < 65_usize {
        \\        deep_json.push(b']');
        \\        deep_toml.push_char(']');
        \\        dj += 1_usize;
        \\    }
        \\    deep_toml.push_char('\n');
        \\    let json_depth_ok: bool = match serde.json.parse_tape(&mut arena, deep_json.as_slice()) {
        \\        .Err(err_v) => err_v.kind == serde.SerdeErrorKind.DepthLimitExceeded,
        \\        .Ok(_) => false,
        \\    };
        \\    let toml_depth_ok: bool = match serde.toml.parse_cst(&mut arena, deep_toml.as_str()) {
        \\        .Err(err_v) => err_v.kind == serde.SerdeErrorKind.DepthLimitExceeded,
        \\        .Ok(_) => false,
        \\    };
        \\
        \\    let raw_json_ctrl: [u8; 3] = [b'"', 0x01_u8, b'"'];
        \\    let json_ctrl_ok: bool = match serde.json.parse_tape(&mut arena, &raw_json_ctrl) {
        \\        .Err(err_v) => err_v.kind == serde.SerdeErrorKind.UnescapedControlChar,
        \\        .Ok(_) => false,
        \\    };
        \\    let raw_toml_ctrl: [u8; 9] = [b'a', b'=', b'1', b' ', b'#', 0x01_u8, b'\n', b'b', b'='];
        \\    let toml_ctrl_str: str = cx.str.from_utf8(raw_toml_ctrl[0..7]) catch "";
        \\    let toml_ctrl_ok: bool = match serde.toml.parse_cst(&mut arena, toml_ctrl_str) {
        \\        .Err(err_v) => err_v.kind == serde.SerdeErrorKind.UnescapedControlChar,
        \\        .Ok(_) => false,
        \\    };
        \\    let lone_surr_ok: bool = match serde.json.from_str[String](&mut arena, "\"\\uD800\"") {
        \\        .Err(err_v) => err_v.kind == serde.SerdeErrorKind.InvalidUnicodeSurrogate,
        \\        .Ok(_) => false,
        \\    };
        \\    let dup_key_ok: bool = match serde.toml.parse_cst(&mut arena, "dup = 1\ndup = 2\n") {
        \\        .Err(err_v) => err_v.kind == serde.SerdeErrorKind.DuplicateKey,
        \\        .Ok(_) => false,
        \\    };
        \\    let reopen_tbl_ok: bool = match serde.toml.parse_cst(
        \\        &mut arena,
        \\        "[pkg]\na = 1\n[other]\nb = 2\n[pkg]\nc = 3\n",
        \\    ) {
        \\        .Err(err_v) => err_v.kind == serde.SerdeErrorKind.ReopenedTableOrInlineExtension,
        \\        .Ok(_) => false,
        \\    };
        \\    own arena.release();
        \\
        \\    leb_ok
        \\        and oom_dos_ok
        \\        and json_depth_ok
        \\        and toml_depth_ok
        \\        and json_ctrl_ok
        \\        and toml_ctrl_ok
        \\        and lone_surr_ok
        \\        and dup_key_ok
        \\        and reopen_tbl_ok
        \\}
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\/| Entrypoint running all Gate 3 `cx.serde` 4-tier differential checks.
        \\pub fn main() -> i32 {
        \\    if not is_derive_and_formats_ok() {
        \\        return 1;
        \\    }
        \\    if not is_json_surrogate_float_lsp_ok() {
        \\        return 2;
        \\    }
        \\    if not is_toml_v11_cst_and_editor_ok() {
        \\        return 3;
        \\    }
        \\    if not is_bin_and_fail_closed_bounds_ok() {
        \\        return 4;
        \\    }
        \\    0
        \\}
    ++ "\n";

    // [1] Run 4-tier `--dev` + `--release` parity with Stage-1 SIMD vs SWAR `JsonTape` probe mounted:
    try verifyFourTierDevAndRelease(
        allocator,
        io,
        "gate3_serde",
        gate3_app_src,
        serde_swar_probe_src,
        0,
    );

    // [2] Negative `compile_fail`: `@derive(Serialize)` on a `@secret` struct must fail with `E0402`:
    try expectCompileFail(
        allocator,
        io,
        "gate3_neg_secret_serialize",
        \\@secret
        \\@derive(Serialize)
        \\struct VaultSigningKey {
        \\    bytes: [u8; 32],
        \\}
        \\pub fn main() -> i32 { 0 }
    ++ "\n",
        .e0402_unsatisfied_trait_bound,
    );
}

// ---------------- Gate 4: Sim, OOM, VFS & Fuzz ----------------

test "test_std04_gate4_sim_determinism_w0332_oom_sweep_vfs_crash_and_fuzz_torc8_shrink" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] Negative `compile_fail` `W0332` (`nondeterministic-sim-source`) in SAST + `test --sim --sim-strict`:
    const w0332_sim_src =
        \\extern "C" fn clock_gettime(clk_id: i32, tp: *mut u8) -> i32;
        \\
        \\pub fn read_host_wall_clock(tp: *mut u8) -> i32 {
        \\    unsafe { clock_gettime(0, tp) }
        \\}
        \\
        \\test "nondeterministic host clock bypass" {
        \\    let null_tp = 0 as *mut u8;
        \\    _ = read_host_wall_clock(null_tp);
        \\}
    ++ "\n";
    {
        var sim_bundle = try mir_sast.lowerAndVerifySourceMirSast(
            allocator,
            FileId.fromInt(940),
            w0332_sim_src,
            type_system.TargetLayout.NATIVE_64,
            .{ .is_sim_mode = true },
        );
        defer sim_bundle.deinit();
        try std.testing.expect(sinkHasCode(&sim_bundle.diagnostics, .w0332_nondeterministic_sim_source));
    }

    const tmp_dir = try createIsolatedTmpDir(allocator, io, "gate4_sim_fuzz");
    defer cleanupIsolatedTmpDir(allocator, io, tmp_dir);
    var env_map = try initIsolatedEnvMap(allocator, io, tmp_dir);
    defer env_map.deinit();

    const w0332_file_path = try std.fmt.allocPrint(allocator, "{s}/w0332_strict.cx", .{tmp_dir});
    defer allocator.free(w0332_file_path);
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = w0332_file_path, .data = w0332_sim_src });
    {
        var out_buf: [8192]u8 = undefined;
        var err_buf: [8192]u8 = undefined;
        var out_w = std.Io.Writer.fixed(&out_buf);
        var err_w = std.Io.Writer.fixed(&err_buf);
        const strict_rc = try router.runCli(
            allocator,
            io,
            &env_map,
            &.{ "--color=never", "test", "--sim", "--sim-strict", w0332_file_path },
            &out_w,
            &err_w,
        );
        try std.testing.expectEqual(@as(u8, 1), strict_rc);
        try std.testing.expect(std.mem.indexOf(u8, err_w.buffered(), "W0332") != null);
    }

    // [2] 4-tier `--dev` & `--release` parity on 5-seed replay, `System`+`Arena` OOM sweep, `SimVfs`, & `TORC8` shrink:
    const gate4_app_src =
        \\/# Gate 4 Deterministic Simulation, OOM Sweep, SimVfs Crash Durability & TORC8 Shrinking Probe
        \\/#
        \\/# Verifies bit-identical multi-seed `sim.run_with_seed` `ExecutionDigest` replay across virtual `sleep`,
        \\/# `Map[u64, u64]` seeded hashing, and `SimEnv`, plus `0..N_alloc` OOM sweeps across `System` and `Arena` slabs.
        \\/#
        \\/# Validates `SimVfs` `crash_remount_vfs` durability and `TORC8` `0x4358_465A_3230_3236` 5-pass shortlex shrinking.
        \\
        \\use cx.col.{Map, Vec};
        \\use cx.env;
        \\use cx.fs.File;
        \\use cx.mem.{Arena, Layout, OwnPtr};
        \\use cx.test.{ChoiceCursor, ValueProfileRings, assert_bytes_eq, fuzz, sim};
        \\use cx.time.{Duration, Instant};
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Structured `@derive(Arbitrary)` fuzz envelope wrapping a magic constant and variable byte payload.
        \\@derive(Equatable, Debug, Arbitrary)
        \\struct Gate4FuzzFrame {
        \\    /| 64-bit magic header target (`0x4358_465A_3230_3236`).
        \\    magic: u64,
        \\    /| Trailing payload shrunk toward empty by Conjecture `ChoiceSpan` passes.
        \\    padding: Vec[u8],
        \\}
        \\
        \\// -------------------------------------- INTERNALS --------------------------------------
        \\/| Runs a deterministic `--sim` workload combining virtual sleep, `Map[u64, u64]`, and `SimEnv` for `seed_val`.
        \\fn run_seeded_sim_digest(seed_val: u64, /) -> u64? {
        \\    let cfg = sim.SimConfig {
        \\        seed: seed_val,
        \\        schedule_mode: .Pct,
        \\        pct_depth: 2,
        \\        oom_mode: .Off,
        \\        max_steps: 10_000,
        \\        check_determinism: true,
        \\    };
        \\    let digest: u64 = sim.run_with_seed(
        \\        cfg,
        \\        || {
        \\            let t0 = Instant.now();
        \\            cx.time.sleep(Duration.from_millis(125));
        \\            let elapsed_ms: u64 = t0.elapsed().as_millis();
        \\            if elapsed_ms != 125_u64 {
        \\                unreachable
        \\            }
        \\            unsafe {
        \\                env.set_var("GATE4_SIM_CFG", "deterministic-ok") catch unreachable;
        \\            }
        \\            var env_buf: [u8; 32] = [0_u8; 32];
        \\            let env_val: str = env.get_var_buf("GATE4_SIM_CFG", &mut env_buf) catch unreachable;
        \\            if env_val != "deterministic-ok" {
        \\                unreachable
        \\            }
        \\            var table = Map[u64, u64].new();
        \\            var idx = 0_u64;
        \\            while idx < 16_u64 {
        \\                let k_mix: u64 = (idx *% 0x9E37_79B9_7F4A_7C15_u64) ^ 0xCAFE_BABE_u64;
        \\                _ = table.insert(k_mix, idx +% 1_000_u64);
        \\                idx += 1_u64;
        \\            }
        \\            var step = 0_u64;
        \\            for pair in table.iter() {
        \\                let (k_ref, v_ref) = pair;
        \\                _ = sim.with_active_world[unit](|world: &mut sim.SimWorld| {
        \\                    world.fold_digest(0x6400_0000_u64 +% step, k_ref.*, v_ref.*);
        \\                });
        \\                step += 1_u64;
        \\            }
        \\        },
        \\    ) catch return .None;
        \\    .Some(digest)
        \\}
        \\
        \\/| Verifies 5-seed bit-exact replay, `System` + `Arena` `0..N` OOM countdown sweep, and `SimVfs` crash durability.
        \\fn is_sim_oom_and_vfs_durability_ok() -> bool {
        \\    let seeds: [u64; 5] = [0xCAFE_u64, 0xCAFE_0001_u64, 0xCAFE_0002_u64, 0xCAFE_0003_u64, 0xCAFE_0004_u64];
        \\    var si = 0_usize;
        \\    while si < seeds.len() {
        \\        let s_val: u64 = seeds[si];
        \\        let d1: u64 = run_seeded_sim_digest(s_val) orelse return false;
        \\        let d2: u64 = run_seeded_sim_digest(s_val) orelse return false;
        \\        if d1 != d2 or d1 == 0_u64 {
        \\            return false;
        \\        }
        \\        si += 1_usize;
        \\    }
        \\
        \\    let oom_cfg = sim.SimConfig {
        \\        seed: 0x5140_004D_u64,
        \\        schedule_mode: .Pct,
        \\        pct_depth: 2,
        \\        oom_mode: .ExhaustiveCountdown,
        \\        max_steps: 10_000,
        \\        check_determinism: true,
        \\    };
        \\    let oom_res = sim.run_with_seed(
        \\        oom_cfg,
        \\        || {
        \\            if OwnPtr[u64].try_new(0xABCD_1234_u64) is .Ok(sys_box) {
        \\                var dyn_vec = Vec[u64].new();
        \\                if dyn_vec.try_reserve(8_usize) is .Ok(_) {
        \\                    dyn_vec.push(sys_box.as_ref().*);
        \\                }
        \\                sys_box.free();
        \\            }
        \\
        \\            var slab_arena = Arena.new();
        \\            if slab_arena.alloc_raw(Layout { size: 28_000_usize, alignment: 8_usize }) is .Ok(_) {
        \\                _ = slab_arena.alloc_raw(Layout { size: 48_000_usize, alignment: 8_usize }).ok();
        \\            }
        \\            own slab_arena.release();
        \\
        \\            var synced_file = File.create("wal_committed.bin") catch return;
        \\            if synced_file.write_all(b"durable-header") is .Err(_) {
        \\                synced_file.close();
        \\                return;
        \\            }
        \\            if synced_file.sync(.CrashSafe) is .Err(_) {
        \\                synced_file.close();
        \\                return;
        \\            }
        \\            _ = synced_file.write_all(b"-torn-tail").ok();
        \\            synced_file.close();
        \\
        \\            if File.create("unsynced_temp.bin") is .Ok(temp_f) {
        \\                var mut_tmp = own temp_f;
        \\                _ = mut_tmp.write_all(b"ephemeral").ok();
        \\                mut_tmp.close();
        \\            }
        \\
        \\            sim.crash_remount_vfs();
        \\
        \\            if cx.fs.exists("unsynced_temp.bin") {
        \\                unreachable
        \\            }
        \\            var reopened = File.open("wal_committed.bin") catch unreachable;
        \\            var check_buf: [u8; 32] = [0_u8; 32];
        \\            let n_read: usize = reopened.read(&mut check_buf) catch unreachable;
        \\            reopened.close();
        \\            if n_read != 14_usize {
        \\                unreachable
        \\            }
        \\            let view_14: &[u8] = (&check_buf)[0..14];
        \\            assert_bytes_eq(view_14, b"durable-header");
        \\        },
        \\    );
        \\    let post_stats = cx.mem.snapshot_alloc_telemetry();
        \\    oom_res is .Ok(_)
        \\        and post_stats.live_system_blocks == 0_u64
        \\        and post_stats.live_arena_slabs == 0_u64
        \\}
        \\
        \\/| Verifies `TORC8` I2S magic-constant (`0x4358_465A_3230_3236`) discovery and `>= 64 B` -> `<= 16 B` shortlex shrinking.
        \\fn is_torc8_and_shortlex_shrink_ok() -> bool {
        \\    let magic_const = 0x4358_465A_3230_3236_u64;
        \\    let init_obs = 0x3031_3233_3435_3637_u64;
        \\    var rings = ValueProfileRings.new();
        \\    var prng = sim.SimPrng.from_seed(0xF022_2026_u64);
        \\    var discovered_len = 0_usize;
        \\    var crash_buf: [u8; 96] = [0x5A_u8; 96];
        \\
        \\    var attempt = 0_usize;
        \\    while attempt < 256_usize and discovered_len == 0_usize {
        \\        rings.record_cmp8(attempt +% 1_usize, magic_const, init_obs);
        \\        var cand: [u8; 96] = [0x41_u8; 96];
        \\        let obs_le: [u8; 8] = @to_le_bytes(init_obs);
        \\        var bi = 0_usize;
        \\        while bi < 8_usize {
        \\            cand[bi] = obs_le[bi];
        \\            bi += 1_usize;
        \\        }
        \\        let mutated_len: usize = fuzz.mutate_havoc_and_torc(
        \\            &mut cand,
        \\            72_usize,
        \\            96_usize,
        \\            &mut prng,
        \\            &rings,
        \\            &[],
        \\        );
        \\        if mutated_len >= 8_usize and mutated_len <= cand.len() {
        \\            let head8: [u8; 8] = [
        \\                cand[0], cand[1], cand[2], cand[3], cand[4], cand[5], cand[6], cand[7],
        \\            ];
        \\            if @from_le_bytes[u64](head8) == magic_const {
        \\                var copy_i = 0_usize;
        \\                while copy_i < mutated_len {
        \\                    crash_buf[copy_i] = cand[copy_i];
        \\                    copy_i += 1_usize;
        \\                }
        \\                discovered_len = mutated_len;
        \\            }
        \\        }
        \\        attempt += 1_usize;
        \\    }
        \\    if discovered_len == 0_usize or discovered_len > crash_buf.len() {
        \\        return false;
        \\    }
        \\
        \\    let clamp_len: usize = if discovered_len < 72_usize => 72_usize else discovered_len;
        \\    if clamp_len > crash_buf.len() {
        \\        return false;
        \\    }
        \\    let bloated_crash: &[u8] = (&crash_buf)[0..clamp_len];
        \\    var rec_cur = ChoiceCursor.recording(bloated_crash);
        \\    _ = Gate4FuzzFrame.arbitrary(&mut rec_cur).ok();
        \\
        \\    let shrunk: Vec[u8] = fuzz.shrink_shortlex(
        \\        bloated_crash,
        \\        rec_cur.spans.as_slice(),
        \\        |probe: &[u8]| -> bool {
        \\            if probe.len() < 8_usize {
        \\                return false;
        \\            }
        \\            let h8: [u8; 8] = [
        \\                probe[0], probe[1], probe[2], probe[3], probe[4], probe[5], probe[6], probe[7],
        \\            ];
        \\            @from_le_bytes[u64](h8) == magic_const
        \\        },
        \\    );
        \\    let exp_magic_le: [u8; 8] = @to_le_bytes(magic_const);
        \\    bloated_crash.len() >= 64_usize
        \\        and shrunk.len() <= 16_usize
        \\        and shrunk.as_slice() == exp_magic_le[0..8]
        \\}
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\/| Entrypoint running Gate 4 simulation, OOM sweep, crash durability, and `TORC8` shrinking checks.
        \\pub fn main() -> i32 {
        \\    if not is_sim_oom_and_vfs_durability_ok() {
        \\        return 1;
        \\    }
        \\    if not is_torc8_and_shortlex_shrink_ok() {
        \\        return 2;
        \\    }
        \\    0
        \\}
    ++ "\n";
    try verifyFourTierDevAndRelease(allocator, io, "gate4_sim_oom_vfs", gate4_app_src, null, 0);

    // [3] End-to-end `router.runCli`: `test --sim --seed=0xCAFE --sim-seeds=5 --check-determinism`:
    const sim_suite_path = try std.fmt.allocPrint(allocator, "{s}/sim_five_seeds.cx", .{tmp_dir});
    defer allocator.free(sim_suite_path);
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = sim_suite_path,
        .data =
        \\use cx.col.Map;
        \\use cx.env;
        \\use cx.time.{Duration, Instant};
        \\
        \\test "deterministic sleep map and sim env" {
        \\    let t0 = Instant.now();
        \\    cx.time.sleep(Duration.from_millis(40));
        \\    assert(t0.elapsed().as_millis() == 40_u64);
        \\    unsafe {
        \\        env.set_var("CLI_SIM_KEY", "seeded") catch unreachable;
        \\    }
        \\    var buf: [u8; 16] = [0_u8; 16];
        \\    let got: str = env.get_var_buf("CLI_SIM_KEY", &mut buf) catch unreachable;
        \\    assert(got == "seeded");
        \\    var map = Map[u64, u64].new();
        \\    _ = map.insert(11_u64, 22_u64);
        \\    _ = map.insert(33_u64, 44_u64);
        \\    assert(map.len() == 2_usize);
        \\}
        ++ "\n",
    });
    {
        var out_buf: [8192]u8 = undefined;
        var err_buf: [8192]u8 = undefined;
        var out_w = std.Io.Writer.fixed(&out_buf);
        var err_w = std.Io.Writer.fixed(&err_buf);
        const sim_cli_rc = try router.runCli(
            allocator,
            io,
            &env_map,
            &.{
                "--color=never",
                "test",
                "--sim",
                "--seed=0xCAFE",
                "--sim-seeds=5",
                "--check-determinism",
                sim_suite_path,
            },
            &out_w,
            &err_w,
        );
        if (sim_cli_rc != 0) std.debug.print("sim 5-seed stderr:\n{s}\n", .{err_w.buffered()});
        try std.testing.expectEqual(@as(u8, 0), sim_cli_rc);
        try std.testing.expect(std.mem.indexOf(u8, out_w.buffered(), "(1 passed)") != null);
    }

    // [4] Native `--fuzz` `SanCov` build + `.cxfuzz` crash-artifact writer (`>= 64 B -> 8 B <= 16 B`):
    const corpus_dir = try std.fmt.allocPrint(allocator, "{s}/corpus", .{tmp_dir});
    defer allocator.free(corpus_dir);
    const fuzz_src_path = try std.fmt.allocPrint(allocator, "{s}/fuzz_torc8_artifact.cx", .{tmp_dir});
    defer allocator.free(fuzz_src_path);
    const exe_ext = if (builtin.os.tag == .windows) ".exe" else "";
    const fuzz_exe_path = try std.fmt.allocPrint(allocator, "{s}/fuzz_torc8{s}", .{ tmp_dir, exe_ext });
    defer allocator.free(fuzz_exe_path);

    const fuzz_src = try std.fmt.allocPrint(
        allocator,
        \\use cx.col.Vec;
        \\use cx.test.{{ValueProfileRings, fuzz, sim}};
        \\
        \\pub fn main() -> i32 {{
        \\    let magic = 0x4358_465A_3230_3236_u64;
        \\    let obs = 0x3031_3233_3435_3637_u64;
        \\    var rings = ValueProfileRings.new();
        \\    var prng = sim.SimPrng.from_seed(0xF022_2026_u64);
        \\    var hit_len = 0_usize;
        \\    var raw_hit: [u8; 96] = [0x5A_u8; 96];
        \\    var attempt = 0_usize;
        \\    while attempt < 256_usize and hit_len == 0_usize {{
        \\        rings.record_cmp8(attempt +% 1_usize, magic, obs);
        \\        var cand: [u8; 96] = [0x42_u8; 96];
        \\        let obs_le: [u8; 8] = @to_le_bytes(obs);
        \\        var k = 0_usize;
        \\        while k < 8_usize {{
        \\            cand[k] = obs_le[k];
        \\            k += 1_usize;
        \\        }}
        \\        let m_len: usize = fuzz.mutate_havoc_and_torc(&mut cand, 72_usize, 96_usize, &mut prng, &rings, &[]);
        \\        if m_len >= 8_usize and m_len <= cand.len() {{
        \\            let h8: [u8; 8] = [cand[0], cand[1], cand[2], cand[3], cand[4], cand[5], cand[6], cand[7]];
        \\            if @from_le_bytes[u64](h8) == magic {{
        \\                var ci = 0_usize;
        \\                while ci < m_len {{
        \\                    raw_hit[ci] = cand[ci];
        \\                    ci += 1_usize;
        \\                }}
        \\                hit_len = if m_len < 72_usize => 72_usize else m_len;
        \\            }}
        \\        }}
        \\        attempt += 1_usize;
        \\    }}
        \\    if hit_len < 64_usize or hit_len > raw_hit.len() {{
        \\        return 1;
        \\    }}
        \\    let shrunk: Vec[u8] = fuzz.shrink_shortlex(
        \\        (&raw_hit)[0..hit_len],
        \\        &[],
        \\        |probe: &[u8]| -> bool {{
        \\            if probe.len() < 8_usize {{ return false; }}
        \\            let p8: [u8; 8] = [
        \\                probe[0], probe[1], probe[2], probe[3], probe[4], probe[5], probe[6], probe[7],
        \\            ];
        \\            @from_le_bytes[u64](p8) == magic
        \\        }},
        \\    );
        \\    if shrunk.len() > 16_usize {{
        \\        return 2;
        \\    }}
        \\    let saved_path = fuzz.save_crash_artifact(
        \\        "torc8_magic",
        \\        shrunk.as_slice(),
        \\        corpus_root: "{s}",
        \\    ) catch return 3;
        \\    if not cx.fs.exists(saved_path.as_str()) {{
        \\        return 4;
        \\    }}
        \\    0
        \\}}
    ++ "\n",
        .{corpus_dir},
    );
    defer allocator.free(fuzz_src);
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = fuzz_src_path, .data = fuzz_src });

    {
        var out_buf: [8192]u8 = undefined;
        var err_buf: [8192]u8 = undefined;
        var out_w = std.Io.Writer.fixed(&out_buf);
        var err_w = std.Io.Writer.fixed(&err_buf);
        const build_fuzz_rc = try router.runCli(
            allocator,
            io,
            &env_map,
            &.{ "--color=never", "build", "--fuzz", "-o", fuzz_exe_path, fuzz_src_path },
            &out_w,
            &err_w,
        );
        if (build_fuzz_rc != 0) std.debug.print("build --fuzz stderr:\n{s}\n", .{err_w.buffered()});
        try std.testing.expectEqual(@as(u8, 0), build_fuzz_rc);

        try env_map.put("COREX_FUZZ_STATS", "1");
        const fuzz_run = try std.process.run(allocator, io, .{
            .argv = &.{fuzz_exe_path},
            .environ_map = &env_map,
        });
        defer allocator.free(fuzz_run.stdout);
        defer allocator.free(fuzz_run.stderr);
        try std.testing.expect(fuzz_run.term == .exited);
        try std.testing.expectEqual(@as(u8, 0), fuzz_run.term.exited);
        try std.testing.expect(std.mem.indexOf(u8, fuzz_run.stderr, "SANCOV_EDGES:") != null);

        const expected_crash_path = try std.fmt.allocPrint(
            allocator,
            "{s}/torc8_magic/crash-76e8b3bc48bdee1b.cxfuzz",
            .{corpus_dir},
        );
        defer allocator.free(expected_crash_path);
        const crash_bytes = try std.Io.Dir.cwd().readFileAlloc(
            io,
            expected_crash_path,
            allocator,
            .limited(1024),
        );
        defer allocator.free(crash_bytes);
        try std.testing.expect(crash_bytes.len <= 16);
        try std.testing.expectEqualSlices(u8, "6202ZFXC", crash_bytes);
    }
}

// ---------------- Gate 5: Bench MAD & CLI E2E -----------------

test "test_std04_gate5_bench_mad_spike_immunity_black_box_and_cli_e2e" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] 4-tier `--dev` & `--release` `1.4826 * MAD` 100-sample (`97` inliers + `3` `20 us` spikes) + `black_box`:
    const gate5_app_src =
        \\/# Gate 5 MAD Outlier Spike Immunity and Zero-Spill Barrier Probe
        \\/#
        \\/# Feeds 100 synthetic samples (`97` tight `~100 ns` inliers + `3` injected `20,000 ns` OS spikes)
        \\/# into `cx.bench.compute_mad_stats` under `@no_alloc` telemetry (`alloc_seq == 0`).
        \\/#
        \\/# Verifies `outlier_count == 3`, unshifted inlier `median_ns` & `stddev_ns`, and raw tail `p95_ns`/`p99_ns`.
        \\
        \\use cx.bench.{self, BenchStats};
        \\use cx.math.abs;
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Multi-word `24 B` aggregate testing `> 8 B` pointer+memory clobber path in `black_box`.
        \\@derive(Copy, Equatable)
        \\struct WideSample24 {
        \\    /| First 64-bit word.
        \\    lo: u64,
        \\    /| Middle 64-bit word.
        \\    mid: u64,
        \\    /| High 64-bit word.
        \\    hi: u64,
        \\}
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\/| Entrypoint verifying `1.4826 * MAD` spike immunity and `black_box` barriers across all 4 tiers.
        \\pub fn main() -> i32 {
        \\    var samples: [f64; 100] = [100.0; 100];
        \\    var idx = 0_usize;
        \\    while idx < 97_usize {
        \\        let jitter_mod: usize = idx % 3_usize;
        \\        samples[idx] = if jitter_mod == 0_usize => 99.5
        \\            else if jitter_mod == 1_usize => 100.0
        \\            else 100.5;
        \\        idx += 1_usize;
        \\    }
        \\    samples[97] = 20_000.0;
        \\    samples[98] = 20_500.0;
        \\    samples[99] = 21_000.0;
        \\
        \\    cx.mem.enable_alloc_telemetry();
        \\    cx.mem.reset_alloc_telemetry();
        \\    let stats: BenchStats = bench.compute_mad_stats(&mut samples);
        \\    let alloc_snap = cx.mem.snapshot_alloc_telemetry();
        \\    cx.mem.disable_alloc_telemetry();
        \\
        \\    if alloc_snap.alloc_seq != 0_u64 {
        \\        return 1;
        \\    }
        \\    if stats.sample_count != 100_u32 or stats.outlier_count != 3_u32 {
        \\        return 2;
        \\    }
        \\    if abs(stats.median_ns - 100.0) > 0.51 or stats.stddev_ns > 1.0 {
        \\        return 3;
        \\    }
        \\    if stats.p95_ns < 100.0 or stats.p99_ns < 20_000.0 {
        \\        return 4;
        \\    }
        \\
        \\    let scalar_v: u64 = bench.black_box(0x1234_5678_9ABC_DEF0_u64);
        \\    let wide_v: WideSample24 = bench.black_box(
        \\        WideSample24 { lo: 10_u64, mid: 20_u64, hi: 12_u64 },
        \\    );
        \\    if scalar_v != 0x1234_5678_9ABC_DEF0_u64 or (wide_v.lo + wide_v.mid + wide_v.hi) != 42_u64 {
        \\        return 5;
        \\    }
        \\    0
        \\}
    ++ "\n";
    try verifyFourTierDevAndRelease(allocator, io, "gate5_mad_stats", gate5_app_src, null, 0);

    // [2] End-to-end `router.runCli`: `corex test -u` + `corex test` golden `.snap` & `corex bench` baselines:
    const tmp_dir = try createIsolatedTmpDir(allocator, io, "gate5_cli_e2e");
    defer cleanupIsolatedTmpDir(allocator, io, tmp_dir);
    var env_map = try initIsolatedEnvMap(allocator, io, tmp_dir);
    defer env_map.deinit();
    _ = env_map.swapRemove("CI");

    const snap_dir = try std.fmt.allocPrint(allocator, "{s}/snapshots", .{tmp_dir});
    defer allocator.free(snap_dir);
    const snap_test_path = try std.fmt.allocPrint(allocator, "{s}/golden_snap_test.cx", .{tmp_dir});
    defer allocator.free(snap_test_path);

    const snap_test_src = try std.fmt.allocPrint(
        allocator,
        \\use cx.test.assert_snapshot;
        \\
        \\test "golden snapshot card" {{
        \\    assert_snapshot(
        \\        "gate5_card",
        \\        "╭─ ✓ STD-04\r\n╰─ ok\r\n",
        \\        snap_dir: "{s}",
        \\    );
        \\}}
    ++ "\n",
        .{snap_dir},
    );
    defer allocator.free(snap_test_src);
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = snap_test_path, .data = snap_test_src });

    var out_buf: [16384]u8 = undefined;
    var err_buf: [8192]u8 = undefined;

    // Missing `.snap` without `-u` must fail:
    {
        var out_w = std.Io.Writer.fixed(&out_buf);
        var err_w = std.Io.Writer.fixed(&err_buf);
        const rc_missing = try router.runCli(
            allocator,
            io,
            &env_map,
            &.{ "--color=never", "test", snap_test_path },
            &out_w,
            &err_w,
        );
        try std.testing.expect(rc_missing != 0);
    }

    // `corex test -u` creates LF-normalized `<snap_dir>/gate5_card.snap`, and subsequent `corex test` passes:
    {
        var out_w = std.Io.Writer.fixed(&out_buf);
        var err_w = std.Io.Writer.fixed(&err_buf);
        const rc_upd = try router.runCli(
            allocator,
            io,
            &env_map,
            &.{ "--color=never", "test", "-u", snap_test_path },
            &out_w,
            &err_w,
        );
        if (rc_upd != 0) std.debug.print("test -u stderr:\n{s}\n", .{err_w.buffered()});
        try std.testing.expectEqual(@as(u8, 0), rc_upd);

        const created_snap = try std.fmt.allocPrint(allocator, "{s}/gate5_card.snap", .{snap_dir});
        defer allocator.free(created_snap);
        const snap_bytes = try std.Io.Dir.cwd().readFileAlloc(io, created_snap, allocator, .limited(1024));
        defer allocator.free(snap_bytes);
        try std.testing.expectEqualStrings("╭─ ✓ STD-04\n╰─ ok\n", snap_bytes);
    }
    {
        var out_w = std.Io.Writer.fixed(&out_buf);
        var err_w = std.Io.Writer.fixed(&err_buf);
        const rc_verify = try router.runCli(
            allocator,
            io,
            &env_map,
            &.{ "--color=never", "test", snap_test_path },
            &out_w,
            &err_w,
        );
        if (rc_verify != 0) std.debug.print("test verify stderr:\n{s}\n", .{err_w.buffered()});
        try std.testing.expectEqual(@as(u8, 0), rc_verify);
    }

    // `corex bench` table, `--format=json`, and `--save-baseline` + `--baseline` delta comparison:
    const base_seq = next_tmp_seq.fetchAdd(1, .monotonic);
    const base_name = try std.fmt.allocPrint(allocator, "std04_gate5_base_{d}", .{base_seq});
    defer allocator.free(base_name);
    const base_json_path = try std.fmt.allocPrint(allocator, "target/bench-baselines/{s}.json", .{base_name});
    defer allocator.free(base_json_path);
    defer {
        std.Io.Dir.cwd().deleteFile(io, base_json_path) catch {};
        std.Io.Dir.cwd().deleteDir(io, "target/bench-baselines") catch {};
        std.Io.Dir.cwd().deleteDir(io, "target") catch {};
    }

    const bench_slow_path = try std.fmt.allocPrint(allocator, "{s}/bench_work.cx", .{tmp_dir});
    defer allocator.free(bench_slow_path);
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = bench_slow_path,
        .data =
        \\use cx.bench.black_box;
        \\
        \\bench "xor_fold_gate5" (bencher: &mut Bencher) {
        \\    _ = bencher;
        \\    var acc = 0_u64;
        \\    var idx = 0_u64;
        \\    while idx < 2_048_u64 {
        \\        acc ^= black_box(idx *% 0x9E37_79B9_7F4A_7C15_u64);
        \\        idx += 1_u64;
        \\    }
        \\    _ = black_box(acc);
        \\}
        ++ "\n",
    });

    const save_flag = try std.fmt.allocPrint(allocator, "--save-baseline={s}", .{base_name});
    defer allocator.free(save_flag);
    const cmp_flag = try std.fmt.allocPrint(allocator, "--baseline={s}", .{base_name});
    defer allocator.free(cmp_flag);

    {
        var out_w = std.Io.Writer.fixed(&out_buf);
        var err_w = std.Io.Writer.fixed(&err_buf);
        const rc_table_save = try router.runCli(
            allocator,
            io,
            &env_map,
            &.{
                "--color=never",
                "bench",
                "--warmup-ms=2",
                "--measurement-ms=5",
                "--sample-count=10",
                "--min-iters=2",
                save_flag,
                bench_slow_path,
            },
            &out_w,
            &err_w,
        );
        if (rc_table_save != 0) std.debug.print("bench save stderr:\n{s}\n", .{err_w.buffered()});
        try std.testing.expectEqual(@as(u8, 0), rc_table_save);
        try std.testing.expect(std.mem.indexOf(u8, out_w.buffered(), "xor_fold_gate5") != null);
        try std.testing.expect(std.mem.indexOf(u8, out_w.buffered(), "╭") != null);
    }

    // Overwrite `bench_work.cx` with a lighter `16`-step workload so `--baseline` deterministically sees no regression:
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = bench_slow_path,
        .data =
        \\use cx.bench.black_box;
        \\
        \\bench "xor_fold_gate5" (bencher: &mut Bencher) {
        \\    _ = bencher;
        \\    var acc = 0_u64;
        \\    var idx = 0_u64;
        \\    while idx < 16_u64 {
        \\        acc ^= black_box(idx *% 0x9E37_79B9_7F4A_7C15_u64);
        \\        idx += 1_u64;
        \\    }
        \\    _ = black_box(acc);
        \\}
        ++ "\n",
    });

    {
        var out_w = std.Io.Writer.fixed(&out_buf);
        var err_w = std.Io.Writer.fixed(&err_buf);
        const rc_json_cmp = try router.runCli(
            allocator,
            io,
            &env_map,
            &.{
                "--color=never",
                "bench",
                "--format=json",
                "--warmup-ms=2",
                "--measurement-ms=5",
                "--sample-count=10",
                "--min-iters=2",
                cmp_flag,
                bench_slow_path,
            },
            &out_w,
            &err_w,
        );
        if (rc_json_cmp != 0) std.debug.print("bench json cmp stderr:\n{s}\n", .{err_w.buffered()});
        try std.testing.expectEqual(@as(u8, 0), rc_json_cmp);
        try std.testing.expect(std.mem.indexOf(u8, out_w.buffered(), "\"benchmarks\":1") != null);
        try std.testing.expect(std.mem.indexOf(u8, out_w.buffered(), "\"name\":\"xor_fold_gate5\"") != null);
    }
}

// -------------- Gate 6: Tree-Shaking & Footprint --------------

test "test_std04_gate6_cli_tree_shaking_cold_start_and_wasm_footprint" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const tmp_dir = try createIsolatedTmpDir(allocator, io, "gate6_footprint");
    defer cleanupIsolatedTmpDir(allocator, io, tmp_dir);
    var env_map = try initIsolatedEnvMap(allocator, io, tmp_dir);
    defer env_map.deinit();

    const mini_cli_src_path = try std.fmt.allocPrint(allocator, "{s}/mini_cli.cx", .{tmp_dir});
    defer allocator.free(mini_cli_src_path);
    const exe_ext = if (builtin.os.tag == .windows) ".exe" else "";
    const mini_cli_exe_path = try std.fmt.allocPrint(allocator, "{s}/mini_cli{s}", .{ tmp_dir, exe_ext });
    defer allocator.free(mini_cli_exe_path);
    const mini_cli_c_path = try std.fmt.allocPrint(allocator, "{s}/mini_cli.c", .{tmp_dir});
    defer allocator.free(mini_cli_c_path);
    const mini_cli_ll_path = try std.fmt.allocPrint(allocator, "{s}/mini_cli.ll", .{tmp_dir});
    defer allocator.free(mini_cli_ll_path);

    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = mini_cli_src_path,
        .data =
        \\/# Minimal `@cli_command` Program for Tree-Shaking and Cold-Start Verification
        \\/#
        \\/# Exercises `cx.cli.parse_from_slice` without referencing `cx.serde`, `cx.test`, or `cx.net`.
        \\
        \\use cx.cli;
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Minimal declarative CLI flag struct.
        \\@derive(Copy, Equatable)
        \\@cli_command(name: "mini-cli", version: "0.1.0", about: "Minimal CLI")
        \\struct MiniCliOpts {
        \\    /| Quiet switch (`-q`, `--quiet`).
        \\    @flag(short: .Some('q'), long: "quiet", help: "Quiet mode")
        \\    quiet: bool = false,
        \\}
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\/| Parses static `argv` with zero allocations and returns exit code `0`.
        \\pub fn main() -> i32 {
        \\    let argv: [str; 2] = ["mini-cli", "-q"];
        \\    match cli.parse_from_slice[MiniCliOpts](&argv) {
        \\        .Ok(opts) => if opts.quiet => 0 else 1,
        \\        .Err(_) => 2,
        \\    }
        \\}
        ++ "\n",
    });

    var out_buf: [8192]u8 = undefined;
    var err_buf: [8192]u8 = undefined;

    // [1] Native `--release` binary size `< 500 KB` (`512,000 B`):
    {
        var out_w = std.Io.Writer.fixed(&out_buf);
        var err_w = std.Io.Writer.fixed(&err_buf);
        const rc_exe = try router.runCli(
            allocator,
            io,
            &env_map,
            &.{ "--color=never", "build", "--release", "-o", mini_cli_exe_path, mini_cli_src_path },
            &out_w,
            &err_w,
        );
        if (rc_exe != 0) std.debug.print("mini_cli build stderr:\n{s}\n", .{err_w.buffered()});
        try std.testing.expectEqual(@as(u8, 0), rc_exe);

        const exe_bytes = try std.Io.Dir.cwd().readFileAlloc(
            io,
            mini_cli_exe_path,
            allocator,
            .limited(2 * 1024 * 1024),
        );
        defer allocator.free(exe_bytes);
        try std.testing.expect(exe_bytes.len > 0);
        try std.testing.expect(exe_bytes.len < 500 * 1024);
    }

    // [2] `--emit-c` and `--emit-llvm` must contain ZERO symbols from `FORBIDDEN_TREESHAKE_SYMBOLS`:
    {
        var out_w = std.Io.Writer.fixed(&out_buf);
        var err_w = std.Io.Writer.fixed(&err_buf);
        const rc_c = try router.runCli(
            allocator,
            io,
            &env_map,
            &.{ "--color=never", "build", "--release", "--emit-c", "-o", mini_cli_c_path, mini_cli_src_path },
            &out_w,
            &err_w,
        );
        try std.testing.expectEqual(@as(u8, 0), rc_c);

        out_w = std.Io.Writer.fixed(&out_buf);
        err_w = std.Io.Writer.fixed(&err_buf);
        const rc_ll = try router.runCli(
            allocator,
            io,
            &env_map,
            &.{ "--color=never", "build", "--release", "--emit-llvm", "-o", mini_cli_ll_path, mini_cli_src_path },
            &out_w,
            &err_w,
        );
        try std.testing.expectEqual(@as(u8, 0), rc_ll);

        const emitted_c = try std.Io.Dir.cwd().readFileAlloc(io, mini_cli_c_path, allocator, .limited(32 * 1024 * 1024));
        defer allocator.free(emitted_c);
        const emitted_ll = try std.Io.Dir.cwd().readFileAlloc(io, mini_cli_ll_path, allocator, .limited(32 * 1024 * 1024));
        defer allocator.free(emitted_ll);

        for (FORBIDDEN_TREESHAKE_SYMBOLS) |forbidden_sym| {
            try std.testing.expect(std.mem.indexOf(u8, emitted_c, forbidden_sym) == null);
            try std.testing.expect(std.mem.indexOf(u8, emitted_ll, forbidden_sym) == null);
        }
    }

    // [3] Best-of-`10` (`>= 7`) warmed native cold-start latency measurement:
    {
        var warmup_i: usize = 0;
        while (warmup_i < 3) : (warmup_i += 1) {
            const warm_res = try std.process.run(allocator, io, .{ .argv = &.{mini_cli_exe_path} });
            defer allocator.free(warm_res.stdout);
            defer allocator.free(warm_res.stderr);
            try std.testing.expect(warm_res.term == .exited);
            try std.testing.expectEqual(@as(u8, 0), warm_res.term.exited);
        }

        var min_cold_start_ns: u64 = std.math.maxInt(u64);
        var sample_i: usize = 0;
        while (sample_i < 10) : (sample_i += 1) {
            const start_ts = std.Io.Clock.Timestamp.now(io, .awake);
            const run_res = try std.process.run(allocator, io, .{ .argv = &.{mini_cli_exe_path} });
            const end_ts = std.Io.Clock.Timestamp.now(io, .awake);
            defer allocator.free(run_res.stdout);
            defer allocator.free(run_res.stderr);
            try std.testing.expect(run_res.term == .exited);
            try std.testing.expectEqual(@as(u8, 0), run_res.term.exited);

            const elapsed_ns: u64 = @intCast(@max(@as(i96, 0), start_ts.durationTo(end_ts).raw.nanoseconds));
            if (elapsed_ns < min_cold_start_ns) {
                min_cold_start_ns = elapsed_ns;
            }
        }
        // Accommodate Windows `CreateProcessW` + Defender kernel floor while enforcing strict `< 25 ms` on POSIX:
        const max_allowed_ns: u64 = if (builtin.os.tag == .windows) 250_000_000 else 25_000_000;
        try std.testing.expect(min_cold_start_ns < max_allowed_ns);
    }

    // [4] Freestanding `--release --target=wasm32-unknown-freestanding` `.wasm` (`\0asm` magic & `< 10 KB`):
    const mini_wasm_src_path = try std.fmt.allocPrint(allocator, "{s}/mini_wasm.cx", .{tmp_dir});
    defer allocator.free(mini_wasm_src_path);
    const mini_wasm_out_path = try std.fmt.allocPrint(allocator, "{s}/mini_wasm.wasm", .{tmp_dir});
    defer allocator.free(mini_wasm_out_path);

    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = mini_wasm_src_path,
        .data =
        \\use cx.cli;
        \\
        \\@derive(Copy, Equatable)
        \\@cli_command(name: "mini-wasm", version: "0.1.0", about: "Freestanding CLI")
        \\struct MiniWasmOpts {
        \\    @flag(short: .Some('q'), long: "quiet", help: "Quiet mode")
        \\    quiet: bool = false,
        \\}
        \\
        \\@export
        \\pub fn run_mini_cli() -> i32 {
        \\    let argv: [str; 2] = ["mini-wasm", "-q"];
        \\    match cli.parse_from_slice[MiniWasmOpts](&argv) {
        \\        .Ok(opts) => if opts.quiet => 0 else 1,
        \\        .Err(_) => 2,
        \\    }
        \\}
        ++ "\n",
    });

    {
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
                mini_wasm_out_path,
                mini_wasm_src_path,
            },
            &out_w,
            &err_w,
        );
        if (rc_wasm != 0) std.debug.print("mini_wasm build stderr:\n{s}\n", .{err_w.buffered()});
        try std.testing.expectEqual(@as(u8, 0), rc_wasm);

        const wasm_bytes = try std.Io.Dir.cwd().readFileAlloc(
            io,
            mini_wasm_out_path,
            allocator,
            .limited(64 * 1024),
        );
        defer allocator.free(wasm_bytes);
        try std.testing.expect(wasm_bytes.len >= 8);
        try std.testing.expectEqualSlices(u8, &.{ 0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00 }, wasm_bytes[0..8]);
        try std.testing.expect(wasm_bytes.len < 10 * 1024);
    }

    // [5] Freestanding `.wasm` WITH dynamic `@arg` retains `0` shell completion scripts (`< 12 KB`):
    const arg_wasm_src_path = try std.fmt.allocPrint(allocator, "{s}/arg_wasm.cx", .{tmp_dir});
    defer allocator.free(arg_wasm_src_path);
    const arg_wasm_out_path = try std.fmt.allocPrint(allocator, "{s}/arg_wasm.wasm", .{tmp_dir});
    defer allocator.free(arg_wasm_out_path);

    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = arg_wasm_src_path,
        .data =
        \\use cx.cli;
        \\
        \\@derive(Copy, Equatable)
        \\@cli_command(name: "arg-wasm", version: "0.1.0", about: "Freestanding CLI with @arg")
        \\struct ArgWasmOpts {
        \\    @arg(short: .Some('j'), long: "jobs", value_name: "N", help: "Worker count")
        \\    jobs: u16 = 4,
        \\    @flag(short: .Some('q'), long: "quiet", help: "Quiet mode")
        \\    quiet: bool = false,
        \\}
        \\
        \\@export
        \\pub fn run_arg_cli() -> i32 {
        \\    let argv: [str; 3] = ["arg-wasm", "-j", "8"];
        \\    match cli.parse_from_slice[ArgWasmOpts](&argv) {
        \\        .Ok(opts) => if opts.jobs == 8_u16 => 0 else 1,
        \\        .Err(_) => 2,
        \\    }
        \\}
        ++ "\n",
    });

    {
        var out_w = std.Io.Writer.fixed(&out_buf);
        var err_w = std.Io.Writer.fixed(&err_buf);
        const rc_wasm_arg = try router.runCli(
            allocator,
            io,
            &env_map,
            &.{
                "--color=never",
                "build",
                "--release",
                "--target=wasm32-unknown-freestanding",
                "-o",
                arg_wasm_out_path,
                arg_wasm_src_path,
            },
            &out_w,
            &err_w,
        );
        if (rc_wasm_arg != 0) std.debug.print("arg_wasm build stderr:\n{s}\n", .{err_w.buffered()});
        try std.testing.expectEqual(@as(u8, 0), rc_wasm_arg);

        const arg_wasm_bytes = try std.Io.Dir.cwd().readFileAlloc(
            io,
            arg_wasm_out_path,
            allocator,
            .limited(64 * 1024),
        );
        defer allocator.free(arg_wasm_bytes);
        try std.testing.expect(arg_wasm_bytes.len >= 8);
        try std.testing.expectEqualSlices(u8, &.{ 0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00 }, arg_wasm_bytes[0..8]);
        if (arg_wasm_bytes.len >= 12 * 1024) {
            std.debug.print("arg_wasm.wasm exceeded 12 KB: {d} B\n", .{arg_wasm_bytes.len});
        }
        try std.testing.expect(arg_wasm_bytes.len < 12 * 1024);
        try std.testing.expect(std.mem.indexOf(u8, arg_wasm_bytes, "Register-ArgumentCompleter") == null);
        try std.testing.expect(std.mem.indexOf(u8, arg_wasm_bytes, "#compdef") == null);
        try std.testing.expect(std.mem.indexOf(u8, arg_wasm_bytes, "COMPREPLY") == null);
        try std.testing.expect(std.mem.indexOf(u8, arg_wasm_bytes, "__fish_use_subcommand") == null);
    }
}

// --------- Red-Team & Mode-A Audit Regression Guards ----------

test "test_std04_redteam_and_audit_regressions" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] 4-tier parity on explicit `u32`-tag `@derive(Arbitrary)`, borrow-free `swar_eq_byte8`, and `64`/`65` TOML depth:
    const swar_probe_src =
        \\/# Red-Team SWAR Borrow-Propagation Differential Probe (`cx.__std04_probe`)
        \\/#
        \\/# Verifies word-for-word `JsonTape` parity between SIMD `parse_tape` and `parse_tape_swar`.
        \\
        \\use cx.mem.Arena;
        \\use cx.serde.{__std04_parse_tape_swar, json};
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\/| Returns `true` iff `parse_tape` and `parse_tape_swar` succeed with identical `TapeWord`s and `string_buf`.
        \\pub fn check_swar_parity(raw_utf8: &[u8], /) -> bool {
        \\    var simd_arena = Arena.new();
        \\    var swar_arena = Arena.new();
        \\    var ok = false;
        \\    if json.parse_tape(&mut simd_arena, raw_utf8) is .Ok(st) {
        \\        if __std04_parse_tape_swar(&mut swar_arena, raw_utf8) is .Ok(wt) {
        \\            let st_w: &[json.TapeWord] = st.words;
        \\            let wt_w: &[json.TapeWord] = wt.words;
        \\            if st_w.len() == wt_w.len() and st.string_buf == wt.string_buf {
        \\                ok = true;
        \\                var i = 0_usize;
        \\                while i < st_w.len() and i < wt_w.len() {
        \\                    if st_w[i].raw != wt_w[i].raw {
        \\                        ok = false;
        \\                        break;
        \\                    }
        \\                    i += 1_usize;
        \\                }
        \\            }
        \\        }
        \\    }
        \\    own swar_arena.release();
        \\    own simd_arena.release();
        \\    ok
        \\}
    ++ "\n";

    const reg_app_src =
        \\/# Red-Team & Audit Regression Probe
        \\/#
        \\/# Covers explicit `u32`-tag `@derive(Arbitrary)` payload enums, `swar_eq_byte8` adjacent `target ^ 1` lanes,
        \\/# and `MAX_TOML_DEPTH = 64` dotted-key and section-header depth limits.
        \\
        \\use cx.__std04_probe;
        \\use cx.cli.{self, ShellKind};
        \\use cx.mem.Arena;
        \\use cx.serde;
        \\use cx.str.String;
        \\use cx.test.{Arbitrary, ChoiceCursor};
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Explicit `u32`-tag fieldless enum verifying `prim_tag_byte_size(e_info.tag_ty)` in `@derive(Arbitrary)`.
        \\@derive(Copy, Equatable, Arbitrary)
        \\enum ExplicitU32Tag: u32 {
        \\    /| First variant (`discriminant = 10`).
        \\    Alpha = 10,
        \\    /| Second variant (`discriminant = 20`).
        \\    Beta = 20,
        \\}
        \\
        \\/| Payload-carrying enum verifying `@derive(Arbitrary)` variant construction across all 4 tiers.
        \\@derive(Copy, Equatable, Arbitrary)
        \\enum ExplicitPayloadPacket {
        \\    /| Unit variant.
        \\    Ping,
        \\    /| Byte-payload variant.
        \\    Data(u8),
        \\}
        \\
        \\/| Multi-call `comptime render_completions` + bracket/quote help description regression fixture.
        \\@cli_command(name: "corex-reentrant", version: "0.1.0", about: "Reentrant completion fixture")
        \\struct ReentrantCompCli {
        \\    /| Flag with brackets and quotes inside `help` to exercise `ct_shell_escaped`.
        \\    @flag(short: .Some('v'), long: "verbose", help: "Verbose level [0..3] 'trace'", negatable: true)
        \\    verbose: bool = false,
        \\}
        \\
        \\// -------------------------------------- INTERNALS --------------------------------------
        \\/| Builds `k0.k1.…` with `seg_count` segments as `is_header` (`[k0.…]`) or `k0.… = 1\n`.
        \\fn make_dotted_toml(seg_count: usize, is_header: bool, /) -> String {
        \\    var buf = String.with_capacity(seg_count * 4_usize + 16_usize);
        \\    if is_header {
        \\        buf.push_char('[');
        \\    }
        \\    var i = 0_usize;
        \\    while i < seg_count {
        \\        if i > 0_usize {
        \\            buf.push_char('.');
        \\        }
        \\        buf.push_str(f"k{i}");
        \\        i += 1_usize;
        \\    }
        \\    if is_header {
        \\        buf.push_str("]\nv = 1\n");
        \\    } else {
        \\        buf.push_str(" = 1\n");
        \\    }
        \\    buf
        \\}
        \\
        \\// ---------------------------------------- MAIN -----------------------------------------
        \\pub fn main() -> i32 {
        \\    // [a] Explicit `u32`-tag enum + payload enum via `@derive(Arbitrary)`:
        \\    let raw_data: [u8; 16] = [1_u8, 1_u8, 0x5A_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8];
        \\    var cur = ChoiceCursor.fast(&raw_data);
        \\    let tag_v: ExplicitU32Tag = ExplicitU32Tag.arbitrary(&mut cur) catch return 10;
        \\    if tag_v != ExplicitU32Tag.Beta { return 11; }
        \\    let pkt: ExplicitPayloadPacket = ExplicitPayloadPacket.arbitrary(&mut cur) catch return 12;
        \\    match pkt {
        \\        .Ping => return 13,
        \\        .Data(byte_v) => {
        \\            if byte_v != 0x5A_u8 { return 14; }
        \\        },
        \\    }
        \\
        \\    // [b] `swar_eq_byte8` adjacent `target` + `(target ^ 1)` reproducers (`,-`, `"#`, `:;`, `\]`):
        \\    if not __std04_probe.check_swar_parity(b"[true,-0]") { return 21; }
        \\    if not __std04_probe.check_swar_parity(b"\"#\"") { return 22; }
        \\    if not __std04_probe.check_swar_parity(b"{\"a\":\";\"}") { return 23; }
        \\    if not __std04_probe.check_swar_parity(b"\"\\\\]\"") { return 24; }
        \\
        \\    // [c] `MAX_TOML_DEPTH = 64` dotted-key and section-header limits:
        \\    var arena = Arena.new();
        \\    let ok_key_64: String = make_dotted_toml(64_usize, false);
        \\    if serde.toml.parse_cst(&mut arena, ok_key_64.as_str()) is .Err(_) {
        \\        own arena.release();
        \\        return 31;
        \\    }
        \\    let bad_key_65: String = make_dotted_toml(65_usize, false);
        \\    match serde.toml.parse_cst(&mut arena, bad_key_65.as_str()) {
        \\        .Err(err_k) => {
        \\            if err_k.kind != serde.SerdeErrorKind.DepthLimitExceeded {
        \\                own arena.release();
        \\                return 32;
        \\            }
        \\        },
        \\        .Ok(_) => {
        \\            own arena.release();
        \\            return 33;
        \\        },
        \\    }
        \\    let ok_hdr_64: String = make_dotted_toml(64_usize, true);
        \\    if serde.toml.parse_cst(&mut arena, ok_hdr_64.as_str()) is .Err(_) {
        \\        own arena.release();
        \\        return 34;
        \\    }
        \\    let bad_hdr_65: String = make_dotted_toml(65_usize, true);
        \\    match serde.toml.parse_cst(&mut arena, bad_hdr_65.as_str()) {
        \\        .Err(err_h) => {
        \\            if err_h.kind != serde.SerdeErrorKind.DepthLimitExceeded {
        \\                own arena.release();
        \\                return 35;
        \\            }
        \\        },
        \\        .Ok(_) => {
        \\            own arena.release();
        \\            return 36;
        \\        },
        \\    }
        \\    own arena.release();
        \\
        \\    // [d] Back-to-back `comptime render_completions` calls in one body (`def_side_tables` reentrancy + `ct_shell_escaped`):
        \\    let comp_b: str = comptime cli.render_completions[ReentrantCompCli](ShellKind.Bash);
        \\    let comp_z: str = comptime cli.render_completions[ReentrantCompCli](ShellKind.Zsh);
        \\    let comp_f: str = comptime cli.render_completions[ReentrantCompCli](ShellKind.Fish);
        \\    if not comp_b.contains("--no-verbose") { return 41; }
        \\    if not comp_z.contains("#compdef corex-reentrant") { return 42; }
        \\    if not comp_z.contains("Verbose level  0..3   trace ") { return 43; }
        \\    if not comp_f.contains("complete -c corex-reentrant") { return 44; }
        \\    0
        \\}
    ++ "\n";
    try verifyFourTierDevAndRelease(
        allocator,
        io,
        "std04_audit_regressions",
        reg_app_src,
        swar_probe_src,
        0,
    );

    // [2] Stage-17 `projectFileDiagnostics`; `@cli_command`/`@serde` imports and `TomlEditor.new(&mut ed_arena, &cst)` emit `0` warnings:
    {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setTargetSpec(TargetSpec.host());
        db.setSastStrict(true);
        _ = try mountStdCoreAndCxIntoDb(allocator, io, &db, 1, null);

        const clean_lint_src =
            \\use cx.cli;
            \\use cx.mem.Arena;
            \\use cx.serde.{self, json, toml};
            \\
            \\@cli_command(name: "lint-clean", version: "0.1.0")
            \\pub struct LintCleanCli {
            \\    @flag(short: .Some('q'), long: "quiet")
            \\    pub quiet: bool = false,
            \\}
            \\
            \\@derive(Serialize, Deserialize)
            \\@serde(deny_unknown_fields: true)
            \\pub struct LintCleanPayload {
            \\    @serde(rename: .Some("item-id"))
            \\    pub id: u32,
            \\}
            \\
            \\pub fn verify_editor_and_json() -> i32 {
            \\    var parse_arena = Arena.new();
            \\    var ed_arena = Arena.new();
            \\    let payload = LintCleanPayload { id: 7_u32 };
            \\    let encoded = json.to_string(&payload) catch {
            \\        own ed_arena.release();
            \\        own parse_arena.release();
            \\        return 1;
            \\    };
            \\    if toml.parse_cst(&mut parse_arena, "k = 1\n") is .Ok(cst) {
            \\        let editor = toml.TomlEditor.new(&mut ed_arena, &cst);
            \\        _ = editor;
            \\    }
            \\    own ed_arena.release();
            \\    own parse_arena.release();
            \\    if encoded.as_str().is_empty() => 2 else 0
            \\}
        ++ "\n";

        const lint_fid = FileId.fromInt(0);
        try db.setFilePackageId(lint_fid, .root);
        try db.setFilePath(lint_fid, "std04_lint_clean.cx");
        _ = try db.setInput(lint_fid, clean_lint_src, .low);
        try db.setExplicitLintTargetFiles(&.{lint_fid});

        const proj_sink = try db.projectFileDiagnostics(lint_fid);
        if (proj_sink.diagnostics.items.len > 0) {
            dumpDiagnostics("std04_w0404_w0308_clean", proj_sink);
        }
        try std.testing.expectEqual(@as(usize, 0), proj_sink.diagnostics.items.len);
    }

    // [3] Negative `for` loop directly over `Map[K, V]` without `.iter()` emits `E0401`:
    try expectCompileFail(
        allocator,
        io,
        "for_map_without_iter_e0401",
        \\use cx.col.Map;
        \\pub fn bad_map_for() -> u32 {
        \\    var table = Map[u32, u32].new();
        \\    _ = table.insert(1_u32, 2_u32);
        \\    var sum = 0_u32;
        \\    for item in table {
        \\        _ = item;
        \\        sum += 1_u32;
        \\    }
        \\    sum
        \\}
    ++ "\n",
        .e0401_type_mismatch,
    );

    // [4] Nominal trait isolation: inherent method with matching name never duck-matches an unimplemented nominal trait (`E0402`):
    try expectCompileFail(
        allocator,
        io,
        "nominal_trait_no_duck_typing_e0402",
        \\pub trait Ticker {
        \\    fn tick(&self) -> i32;
        \\}
        \\@derive(Copy)
        \\pub struct FakeTraitDuck {
        \\    pub val: i32,
        \\}
        \\impl FakeTraitDuck {
        \\    pub fn tick(&self) -> i32 = self.val;
        \\}
        \\fn run_ticker[T: Ticker + Copy](item: T, /) -> i32 = item.tick();
        \\comptime {
        \\    @compile_assert(not @implements[FakeTraitDuck, Ticker](), "inherent method must not duck-match nominal trait");
        \\}
        \\pub fn bad_duck_call() -> i32 {
        \\    run_ticker(FakeTraitDuck { val: 9 })
        \\}
    ++ "\n",
        .e0402_unsatisfied_trait_bound,
    );
}

test "test_std04_tier1_security_soundness_and_four_tier_regressions" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const closed_fd_probe_src =
        \\/# Closed-FD SimVfs Reactor Probe (`cx.__std04_probe`)
        \\/#
        \\/# Verifies `SIM_OP_FS_CLOSE` and `SIM_OP_FS_RENAME_ATOMIC` (`abort`) return `SIM_FAULT_EBADF` (`-9`)
        \\/# on already-closed `SimVfs` descriptors while keeping `__std04_parse_tape_swar` live.
        \\
        \\use core.async.{IoSubmission, SIM_OP_FS_CLOSE, SIM_OP_FS_RENAME_ATOMIC};
        \\use cx.mem.Arena;
        \\use cx.serde.__std04_parse_tape_swar;
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Typed callback signature matching word `3` (`submit_io`) of `ReactorVTable`.
        \\type ProbeSubmitFn = extern "C" fn(*mut opaque, *IoSubmission) -> i64;
        \\
        \\// -------------------------------------- INTERNALS --------------------------------------
        \\/| Submits `(op_kind, op_flags, fd_val)` directly to `context.reactor.vtable.submit_io`.
        \\@std_cap_boundary(clears: [ffi, unsafe_op, indirect_opaque])
        \\fn submit_raw_sim_op(op_kind: u8, op_flags: u8, fd_val: i32, /) -> i64 {
        \\    let reactor_slot = context.reactor;
        \\    let vt_ptr: *u8 = unsafe {
        \\        (&raw reactor_slot as **u8).read()
        \\    };
        \\    if vt_ptr.is_null() {
        \\        return 0_i64;
        \\    }
        \\    let slot_ptr = unsafe {
        \\        vt_ptr.add(3_usize * @size_of[usize]()) as *(ProbeSubmitFn?)
        \\    };
        \\    if slot_ptr.is_null() {
        \\        return 0_i64;
        \\    }
        \\    let opt_submit: ProbeSubmitFn? = unsafe {
        \\        slot_ptr.read()
        \\    };
        \\    let submit_cb: ProbeSubmitFn = opt_submit orelse return 0_i64;
        \\    let sub = IoSubmission {
        \\        kind: op_kind,
        \\        flags: op_flags,
        \\        worker_id: 0_u16,
        \\        fd_or_handle: fd_val,
        \\        offset_or_ns: 0_u64,
        \\        buf_ptr: @default_init[*mut u8](),
        \\        buf_len: 0_u32,
        \\        slot_index: 0_u32,
        \\    };
        \\    let reactor_ctx_slot = context.reactor_ctx;
        \\    let state_ptr: *mut opaque = unsafe {
        \\        (&raw reactor_ctx_slot as **mut opaque).read()
        \\    };
        \\    unsafe {
        \\        submit_cb(state_ptr, &raw sub)
        \\    }
        \\}
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\/| Returns `true` iff `SIM_OP_FS_CLOSE` and `SIM_OP_FS_RENAME_ATOMIC` (`abort`) return `-9` (`EBADF`) on `closed_fd`.
        \\pub fn is_closed_fd_close_and_abort_ebadf(closed_fd: i32, /) -> bool {
        \\    var tape_arena = Arena.new();
        \\    let swar_ok: bool = __std04_parse_tape_swar(&mut tape_arena, b"0") is .Ok(_);
        \\    own tape_arena.release();
        \\    swar_ok
        \\        and submit_raw_sim_op(SIM_OP_FS_CLOSE, 0_u8, closed_fd) == -9_i64
        \\        and submit_raw_sim_op(SIM_OP_FS_RENAME_ATOMIC, 2_u8, closed_fd) == -9_i64
        \\}
    ++ "\n";

    const tier1_app_src =
        \\/# STD-04 Tier-1 Security, Soundness, and Boundary Regression Probe
        \\/#
        \\/# Exercises `[T1-01]` through `[T1-08]` across `cx.cli`, `cx.serde`, `cx.test`, and `cx.mem`:
        \\/# UTF-8-safe ANSI truncation, `125`/`324`/`1100`-digit TOML floats, nested inline-table sealing,
        \\/# `TomlEditor` edit coalescing, `apply_in_memory` OOM/bounds guards, `>= 10,000`-line diagnostic
        \\/# gutter alignment, `SimVfs` `64 MiB` + `EBADF` enforcement, `exempt_depth` resets, and `align: 32` `Arbitrary`.
        \\
        \\use cx.__std04_probe;
        \\use cx.cli.{
        \\    self,
        \\    ByteTextEdit,
        \\    ColAlign,
        \\    ColumnSpec,
        \\    DiagReportView,
        \\    LabeledSpanView,
        \\    SourceSpanView,
        \\    TermCaps,
        \\    TransactionalPatcher,
        \\};
        \\use cx.env;
        \\use cx.fs.{File, Mmap, StagedAtomicFile};
        \\use cx.io.{IoErrorKind, SliceWriter, Writer};
        \\use cx.mem.Arena;
        \\use cx.serde;
        \\use cx.str.{self, String};
        \\use cx.test.{ChoiceCursor, sim};
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Decoded TOML float quadruple verifying `125`-digit, `324`-digit subnormal, and `1100`-digit lossless parsing.
        \\@derive(Copy, Equatable, Deserialize)
        \\struct LongFloatDoc {
        \\    /| `125`-digit mantissa float (`0.000…005e124 == 5.0`).
        \\    f125: f64,
        \\    /| `324`-digit subnormal float (`5e-324`, raw IEEE-754 bits `0x1`).
        \\    f324: f64,
        \\    /| `1100`-digit heap-fallback float (`0.000…025e1100 == 25.0`).
        \\    f1100: f64,
        \\    /| `> 64`-bit integer literal with underscores read as `f64` (`1e20`).
        \\    big_int: f64,
        \\}
        \\
        \\/| Leaf `{ x, y }` table inside `NestedInlineMid`.
        \\@derive(Copy, Equatable, Deserialize)
        \\struct NestedInlineLeaf {
        \\    /| First integer field.
        \\    x: i64,
        \\    /| Second integer field.
        \\    y: i64,
        \\}
        \\
        \\/| Outer `{ a }` inline table wrapper.
        \\@derive(Copy, Equatable, Deserialize)
        \\struct NestedInlineMid {
        \\    /| Dotted-key sub-table `a`.
        \\    a: NestedInlineLeaf,
        \\}
        \\
        \\/| Root document `{ tbl = { a.x = 1, a.y = 2 } }`.
        \\@derive(Copy, Equatable, Deserialize)
        \\struct NestedInlineDoc {
        \\    /| Outer inline table `tbl`.
        \\    tbl: NestedInlineMid,
        \\}
        \\
        \\/| `32 B`-aligned scalar pair exercising over-aligned `[T; N]` and enum `@derive(Arbitrary)` staging.
        \\@repr(C, align: 32) @derive(Copy, Equatable, Arbitrary)
        \\struct AlignedPair32 {
        \\    /| Low 64-bit word.
        \\    lo: u64,
        \\    /| High 64-bit word.
        \\    hi: u64,
        \\}
        \\
        \\/| `32 B`-aligned array-field struct exercising `@derive(Arbitrary)` struct + `[u64; 4]` composition.
        \\@repr(C, align: 32) @derive(Copy, Equatable, Arbitrary)
        \\struct AlignedBlock32 {
        \\    /| Four 64-bit lanes inside a `32 B`-aligned struct.
        \\    lanes: [u64; 4],
        \\}
        \\
        \\/| Fixed-array wrapper exercising `impl[T: Arbitrary, const N: usize] Arbitrary for [T; N]` at `align: 32`.
        \\@derive(Copy, Equatable, Arbitrary)
        \\struct AlignedArrayHolder {
        \\    /| Two `32 B`-aligned pairs staged via `Arbitrary` array buffer.
        \\    pairs: [AlignedPair32; 2],
        \\}
        \\
        \\/| `32 B`-aligned payload enum exercising `derive_arbitrary` `.Enum` staging alignment.
        \\@repr(C, align: 32) @derive(Copy, Equatable, Arbitrary)
        \\enum AlignedPacket32 {
        \\    /| Empty idle state.
        \\    Idle,
        \\    /| `32 B`-aligned pair payload variant.
        \\    Frame(AlignedPair32),
        \\}
        \\
        \\/| Minimal CLI schema testing `env.get_var_buf` `.BufferTooSmall` rejection vs `.NotPresent` default.
        \\@derive(Copy, Equatable)
        \\@cli_command(name: "t108-env", version: "0.1.0", about: "Env buffer guard probe")
        \\struct EnvBufGuardCli {
        \\    /| Port option backed by `COREX_T108_OVERSIZED_ENV`.
        \\    @arg(long: "port", value_name: "PORT", help: "Port", env: .Some("COREX_T108_OVERSIZED_ENV"))
        \\    port: u16 = 8080,
        \\}
        \\
        \\// -------------------------------------- INTERNALS --------------------------------------
        \\/| Verifies `[T1-01]`: `skip_ansi_escape` never splits multi-byte UTF-8 scalars after bare `0x1B`.
        \\fn is_ansi_utf8_truncation_ok() -> bool {
        \\    var scratch: [u8; 2_048] = [0_u8; 2_048];
        \\    let mono_caps = TermCaps {
        \\        color_enabled: false,
        \\        is_tty: false,
        \\        sync_output_2026: false,
        \\        width_cols: 80,
        \\    };
        \\    let cols: [ColumnSpec; 1] = [
        \\        ColumnSpec { header: "Cell", align: ColAlign.Left, min_width: 4, max_width: 4 },
        \\    ];
        \\    let row0: [str; 1] = ["\x1Béabcdef"];
        \\    let row1: [str; 1] = ["\x1B╭──────"];
        \\    let row2: [str; 1] = ["\x1B(Bhello"];
        \\    let rows: [&[str]; 3] = [&row0, &row1, &row2];
        \\
        \\    var tbl_sw = SliceWriter.new(&mut scratch);
        \\    var tbl_writer: Writer = tbl_sw.as_writer();
        \\    if cli.render_box_table(&mut tbl_writer, &cols, &rows, caps: mono_caps) is .Err(_) {
        \\        return false;
        \\    }
        \\    let written: &[u8] = tbl_sw.written();
        \\    if not str.is_valid_utf8(written) {
        \\        return false;
        \\    }
        \\    let rendered: str = str.from_utf8(written) catch return false;
        \\    rendered.contains("éab\x1B[0m…")
        \\        and rendered.contains("╭──\x1B[0m…")
        \\        and rendered.contains("\x1B(Bhel\x1B[0m…")
        \\}
        \\
        \\/| Verifies `[T1-02]`: lossless `125`-digit, `324`-digit subnormal, and `1100`-digit TOML floats.
        \\fn is_arbitrary_toml_floats_ok() -> bool {
        \\    var doc_buf = String.with_capacity(1_800_usize);
        \\    doc_buf.push_str("f125 = 0.");
        \\    var idx = 0_usize;
        \\    while idx < 123_usize {
        \\        doc_buf.push_char('0');
        \\        idx += 1_usize;
        \\    }
        \\    doc_buf.push_str("5e124\nf324 = 0.");
        \\    var sub_i = 0_usize;
        \\    while sub_i < 323_usize {
        \\        doc_buf.push_char('0');
        \\        sub_i += 1_usize;
        \\    }
        \\    doc_buf.push_str("5\nf1100 = +0.");
        \\    var big_i = 0_usize;
        \\    while big_i < 1_098_usize {
        \\        doc_buf.push_char('0');
        \\        big_i += 1_usize;
        \\    }
        \\    doc_buf.push_str("2_5e1100\nbig_int = +100_000_000_000_000_000_000\n");
        \\
        \\    var arena = Arena.new();
        \\    let parsed: LongFloatDoc = serde.toml.from_str[LongFloatDoc](&mut arena, doc_buf.as_str()) catch {
        \\        own arena.release();
        \\        return false;
        \\    };
        \\    own arena.release();
        \\
        \\    @bit_cast[u64](parsed.f125) == @bit_cast[u64](5.0)
        \\        and @bit_cast[u64](parsed.f324) == 1_u64
        \\        and @bit_cast[u64](parsed.f1100) == @bit_cast[u64](25.0)
        \\        and @bit_cast[u64](parsed.big_int) == @bit_cast[u64](1e20)
        \\}
        \\
        \\/| Verifies `[T1-03]`: nested closed inline-table extension rejection vs dotted-key inline acceptance.
        \\fn is_nested_inline_sealing_ok() -> bool {
        \\    var arena = Arena.new();
        \\    let rejected_ok: bool = match serde.toml.parse_cst(
        \\        &mut arena,
        \\        "tbl = { a = { x = 1 }, a.y = 2 }\n",
        \\    ) {
        \\        .Err(err) => err.kind == serde.SerdeErrorKind.ReopenedTableOrInlineExtension,
        \\        .Ok(_) => false,
        \\    };
        \\    let accepted_ok: bool = match serde.toml.from_str[NestedInlineDoc](
        \\        &mut arena,
        \\        "tbl = { a.x = 1, a.y = 2 }\n",
        \\    ) {
        \\        .Ok(doc) => doc.tbl.a.x == 1_i64 and doc.tbl.a.y == 2_i64,
        \\        .Err(_) => false,
        \\    };
        \\    own arena.release();
        \\    rejected_ok and accepted_ok
        \\}
        \\
        \\/| Verifies `[T1-04]`: `TomlEditor` overlapping deletion coalescing, `set_key`+`remove_key`, and escaped keys.
        \\fn is_toml_editor_coalescing_ok() -> bool {
        \\    var cst_arena = Arena.new();
        \\    var ed_arena = Arena.new();
        \\    var patch_arena = Arena.new();
        \\
        \\    let source_doc = "[package]\n\"esc\\nkey\" = \"old\"\ntags = [\"alpha\", \"beta\", \"gamma\"]\nobsolete = \"v1\" # note\n";
        \\    let cst = serde.toml.parse_cst(&mut cst_arena, source_doc) catch {
        \\        own patch_arena.release();
        \\        own ed_arena.release();
        \\        own cst_arena.release();
        \\        return false;
        \\    };
        \\    var editor = serde.toml.TomlEditor.new(&mut ed_arena, &cst);
        \\    let pkg_sec: [str; 1] = ["package"];
        \\
        \\    editor.set_key(&pkg_sec, "esc\nkey", "\"new\"");
        \\    let rm_beta: bool = editor.array_remove(&pkg_sec, "tags", "\"beta\"");
        \\    let rm_gamma: bool = editor.array_remove(&pkg_sec, "tags", "\"gamma\"");
        \\    editor.set_key(&pkg_sec, "obsolete", "\"v2\"");
        \\    let rm_obs: bool = editor.remove_key(&pkg_sec, "obsolete");
        \\
        \\    let edits: &[ByteTextEdit] = editor.finish_edits();
        \\    var patcher = TransactionalPatcher.new(&mut patch_arena);
        \\    let stage_ok: bool = patcher.stage_edits("corex.toml", edits) is .Ok(_);
        \\    let patched: str = TransactionalPatcher.apply_in_memory(&mut patch_arena, source_doc, edits) catch {
        \\        own patch_arena.release();
        \\        own ed_arena.release();
        \\        own cst_arena.release();
        \\        return false;
        \\    };
        \\    let reparse_ok: bool = serde.toml.parse_cst(&mut cst_arena, patched) is .Ok(_);
        \\    let content_ok: bool = rm_beta
        \\        and rm_gamma
        \\        and rm_obs
        \\        and stage_ok
        \\        and reparse_ok
        \\        and patched.contains("\"esc\\nkey\" = \"new\"")
        \\        and patched.contains("\"alpha\"")
        \\        and not patched.contains("beta")
        \\        and not patched.contains("gamma")
        \\        and not patched.contains("obsolete");
        \\
        \\    own patch_arena.release();
        \\    own ed_arena.release();
        \\    own cst_arena.release();
        \\    content_ok
        \\}
        \\
        \\/| Verifies `[T1-05]`: `TransactionalPatcher.apply_in_memory` OOM error return (`0` panic) and bounds guard.
        \\fn is_patcher_oom_and_bounds_ok() -> bool {
        \\    let valid_edits: [ByteTextEdit; 1] = [
        \\        ByteTextEdit { start_byte: 0_u32, end_byte: 5_u32, replacement: "world" },
        \\    ];
        \\    var oom_arena = Arena.new();
        \\    cx.mem.configure_sim_fault_allocator(0_u64);
        \\    let oom_res = TransactionalPatcher.apply_in_memory(&mut oom_arena, "hello", &valid_edits);
        \\    cx.mem.disable_alloc_telemetry();
        \\    own oom_arena.release();
        \\
        \\    let oom_ok: bool = match oom_res {
        \\        .Err(patch_err) => match patch_err {
        \\            .Io(io_err) => io_err.kind() == IoErrorKind.OutOfMemory,
        \\            _ => false,
        \\        },
        \\        .Ok(_) => false,
        \\    };
        \\
        \\    var bounds_arena = Arena.new();
        \\    let oob_edits: [ByteTextEdit; 1] = [
        \\        ByteTextEdit { start_byte: 2_u32, end_byte: 99_u32, replacement: "x" },
        \\    ];
        \\    let oob_ok: bool = match TransactionalPatcher.apply_in_memory(
        \\        &mut bounds_arena,
        \\        "hello",
        \\        &oob_edits,
        \\    ) {
        \\        .Err(patch_err) => match patch_err {
        \\            .OutOfBoundsEdit { end_byte, source_len } => end_byte == 99_u32 and source_len == 5_u32,
        \\            _ => false,
        \\        },
        \\        .Ok(_) => false,
        \\    };
        \\    own bounds_arena.release();
        \\    oom_ok and oob_ok
        \\}
        \\
        \\/| Verifies `[T1-06]`: `>= 10,000`-line diagnostic gutter alignment across source, caret, and multiline rows.
        \\fn is_high_line_gutter_aligned_ok() -> bool {
        \\    var big_src = String.with_capacity(14_600_usize);
        \\    var line_idx = 0_usize;
        \\    while line_idx < 14_500_usize {
        \\        big_src.push_char('\n');
        \\        line_idx += 1_usize;
        \\    }
        \\    let fn_start_byte = big_src.len() as u32;
        \\    big_src.push_str("fn big_file() {\n");
        \\    let body_line_byte = big_src.len() as u32;
        \\    big_src.push_str("    let broken = 42;\n");
        \\    big_src.push_str("}\n");
        \\    let fn_end_byte = (big_src.len() - 1_usize) as u32;
        \\
        \\    let spans: [LabeledSpanView; 2] = [
        \\        LabeledSpanView {
        \\            span: SourceSpanView {
        \\                file_path: "mega.cx",
        \\                source: big_src.as_str(),
        \\                start_byte: fn_start_byte,
        \\                end_byte: fn_end_byte,
        \\                start_line: 14_500_u32,
        \\                end_line: 14_502_u32,
        \\            },
        \\            label: "enclosing high-line scope",
        \\            is_primary: false,
        \\        },
        \\        LabeledSpanView {
        \\            span: SourceSpanView {
        \\                file_path: "mega.cx",
        \\                source: big_src.as_str(),
        \\                start_byte: body_line_byte + 8_u32,
        \\                end_byte: body_line_byte + 14_u32,
        \\                start_line: 14_501_u32,
        \\                end_line: 14_501_u32,
        \\            },
        \\            label: "primary high-line caret",
        \\            is_primary: true,
        \\        },
        \\    ];
        \\    let report = DiagReportView {
        \\        severity: .Error,
        \\        code: "E0401",
        \\        title: "high line number alignment check",
        \\        spans: &spans,
        \\        ..
        \\    };
        \\    let mono_caps = TermCaps {
        \\        color_enabled: false,
        \\        is_tty: false,
        \\        sync_output_2026: false,
        \\        width_cols: 100,
        \\    };
        \\    var scratch: [u8; 2_048] = [0_u8; 2_048];
        \\    var diag_sw = SliceWriter.new(&mut scratch);
        \\    var diag_writer: Writer = diag_sw.as_writer();
        \\    if cli.render_diagnostic(&mut diag_writer, &report, caps: mono_caps) is .Err(_) {
        \\        return false;
        \\    }
        \\    let rendered: str = str.from_utf8(diag_sw.written()) catch return false;
        \\    rendered.contains("mega.cx:14502:9\n")
        \\        and rendered.contains("\n14501 │ ╭─fn big_file() {\n")
        \\        and rendered.contains("\n14502 │ │     let broken = 42;\n")
        \\        and rendered.contains(
        \\            "\n      │ │         ────── ▸ primary high-line caret\n",
        \\        )
        \\        and rendered.contains("\n14503 │ ╰─}\n")
        \\        and rendered.contains("\n      │ ╰▸")
        \\}
        \\
        \\/| Verifies `[T1-07]`: `SimVfs` `pwrite` wraparound, `128 MiB` `set_len` cap, and closed-FD `EBADF` checks.
        \\fn is_sim_vfs_caps_and_ebadf_ok() -> bool {
        \\    let sim_cfg = sim.SimConfig {
        \\        seed: 0x7107_2026_u64,
        \\        schedule_mode: .Pct,
        \\        pct_depth: 1,
        \\        oom_mode: .Off,
        \\        max_steps: 10_000,
        \\        check_determinism: false,
        \\    };
        \\    let sim_res = sim.run_with_seed(
        \\        sim_cfg,
        \\        || {
        \\            var vfs_file = File.create("vfs_bounds.bin") catch unreachable;
        \\            let staged = StagedAtomicFile.create("staged_ebadf.bin") catch {
        \\                vfs_file.close();
        \\                unreachable
        \\            };
        \\            let wrap_ok: bool = match vfs_file.pwrite_all(b"wrap", u64.MAX - 2_u64) {
        \\                .Err(io_err) => io_err.os_error() == .Some(28),
        \\                .Ok(_) => false,
        \\            };
        \\            let cap_ok: bool = match vfs_file.pwrite_all(b"overcap!", 67_108_860_u64) {
        \\                .Err(io_err) => io_err.os_error() == .Some(28),
        \\                .Ok(_) => false,
        \\            };
        \\            let setlen_cap_ok: bool = match vfs_file.set_len(134_217_728_u64) {
        \\                .Err(fs_err) => fs_err.os_error() == .Some(28),
        \\                .Ok(_) => false,
        \\            };
        \\            let setlen_small_ok: bool = vfs_file.set_len(32_u64) is .Ok(_);
        \\            let raw_fd_val = (vfs_file.as_raw_fd() as isize) as i32;
        \\
        \\            sim.crash_remount_vfs();
        \\
        \\            let close_abort_ebadf: bool = __std04_probe.is_closed_fd_close_and_abort_ebadf(
        \\                raw_fd_val,
        \\            );
        \\            let sync_ebadf: bool = match vfs_file.sync(.CrashSafe) {
        \\                .Err(fs_err) => fs_err.os_error() == .Some(9),
        \\                .Ok(_) => false,
        \\            };
        \\            let stat_ebadf: bool = match vfs_file.metadata() {
        \\                .Err(fs_err) => fs_err.os_error() == .Some(9),
        \\                .Ok(_) => false,
        \\            };
        \\            let mmap_ebadf: bool = match Mmap.open_read_only(&vfs_file) {
        \\                .Err(fs_err) => fs_err.os_error() == .Some(9),
        \\                .Ok(mapped) => {
        \\                    mapped.close();
        \\                    false
        \\                },
        \\            };
        \\            let publish_ebadf: bool = match staged.publish() {
        \\                .Err(fs_err) => fs_err.os_error() == .Some(9),
        \\                .Ok(_) => false,
        \\            };
        \\            vfs_file.close();
        \\
        \\            if not (
        \\                wrap_ok
        \\                    and cap_ok
        \\                    and setlen_cap_ok
        \\                    and setlen_small_ok
        \\                    and close_abort_ebadf
        \\                    and sync_ebadf
        \\                    and stat_ebadf
        \\                    and mmap_ebadf
        \\                    and publish_ebadf
        \\            ) {
        \\                unreachable
        \\            }
        \\        },
        \\    );
        \\    sim_res is .Ok(_)
        \\}
        \\
        \\/| Verifies `[T1-08]`: `exempt_depth` resets, `align: 32` `@derive(Arbitrary)`, and `env` `BufferTooSmall`.
        \\fn is_exempt_reset_and_align32_ok() -> bool {
        \\    cx.mem.enter_alloc_exempt();
        \\    if cx.mem.snapshot_alloc_telemetry().exempt_depth != 1_u8 {
        \\        cx.mem.disable_alloc_telemetry();
        \\        return false;
        \\    }
        \\    cx.mem.enable_alloc_telemetry();
        \\    let reset_on_enable: bool = cx.mem.snapshot_alloc_telemetry().exempt_depth == 0_u8;
        \\
        \\    cx.mem.enter_alloc_exempt();
        \\    cx.mem.configure_sim_fault_allocator(u64.MAX);
        \\    let reset_on_sim: bool = cx.mem.snapshot_alloc_telemetry().exempt_depth == 0_u8;
        \\
        \\    cx.mem.enter_alloc_exempt();
        \\    cx.mem.disable_alloc_telemetry();
        \\    let reset_on_disable: bool = cx.mem.snapshot_alloc_telemetry().exempt_depth == 0_u8;
        \\
        \\    if @align_of[AlignedPair32]() != 32_usize
        \\        or @align_of[AlignedBlock32]() != 32_usize
        \\        or @align_of[AlignedPacket32]() != 32_usize {
        \\        return false;
        \\    }
        \\    var raw_choices: [u8; 128] = [0_u8; 128];
        \\    raw_choices[0] = 1_u8;
        \\    var cur = ChoiceCursor.fast(&raw_choices);
        \\    let pkt: AlignedPacket32 = AlignedPacket32.arbitrary(&mut cur) catch return false;
        \\    let holder: AlignedArrayHolder = AlignedArrayHolder.arbitrary(&mut cur) catch return false;
        \\    let blk: AlignedBlock32 = AlignedBlock32.arbitrary(&mut cur) catch return false;
        \\    let pkt_addr = (&raw pkt) as usize;
        \\    let holder_addr = (&raw holder) as usize;
        \\    let blk_addr = (&raw blk) as usize;
        \\    let align_ok: bool = (pkt_addr % 32_usize) == 0_usize
        \\        and (holder_addr % 32_usize) == 0_usize
        \\        and (blk_addr % 32_usize) == 0_usize
        \\        and (
        \\            match pkt {
        \\                .Idle => false,
        \\                .Frame(pair) => pair.lo == 0_u64 and pair.hi == 0_u64,
        \\            }
        \\        )
        \\        and holder.pairs[0].lo == 0_u64
        \\        and holder.pairs[1].hi == 0_u64
        \\        and blk.lanes[0] == 0_u64;
        \\
        \\    var long_env = String.with_capacity(300_usize);
        \\    var env_i = 0_usize;
        \\    while env_i < 300_usize {
        \\        long_env.push_char('9');
        \\        env_i += 1_usize;
        \\    }
        \\    unsafe {
        \\        env.set_var("COREX_T108_OVERSIZED_ENV", long_env.as_str())
        \\    } catch {};
        \\    let bare_argv: [str; 1] = ["t108-env"];
        \\    let env_guard_ok: bool = match cli.parse_from_slice[EnvBufGuardCli](&bare_argv) {
        \\        .Err(cli_err) => match cli_err {
        \\            .InvalidValue { flag, raw, reason } => {
        \\                _ = raw;
        \\                _ = reason;
        \\                flag == "COREX_T108_OVERSIZED_ENV"
        \\            },
        \\            _ => false,
        \\        },
        \\        .Ok(_) => false,
        \\    };
        \\    unsafe {
        \\        env.remove_var("COREX_T108_OVERSIZED_ENV")
        \\    } catch {};
        \\
        \\    reset_on_enable and reset_on_sim and reset_on_disable and align_ok and env_guard_ok
        \\}
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\/| Entrypoint verifying `[T1-01]` through `[T1-08]` across all 4 tiers in `--dev` and `--release`.
        \\pub fn main() -> i32 {
        \\    if not is_ansi_utf8_truncation_ok() {
        \\        return 1;
        \\    }
        \\    if not is_arbitrary_toml_floats_ok() {
        \\        return 2;
        \\    }
        \\    if not is_nested_inline_sealing_ok() {
        \\        return 3;
        \\    }
        \\    if not is_toml_editor_coalescing_ok() {
        \\        return 4;
        \\    }
        \\    if not is_patcher_oom_and_bounds_ok() {
        \\        return 5;
        \\    }
        \\    if not is_high_line_gutter_aligned_ok() {
        \\        return 6;
        \\    }
        \\    if not is_sim_vfs_caps_and_ebadf_ok() {
        \\        return 7;
        \\    }
        \\    if not is_exempt_reset_and_align32_ok() {
        \\        return 8;
        \\    }
        \\    0
        \\}
    ++ "\n";

    try verifyFourTierDevAndRelease(
        allocator,
        io,
        "std04_tier1_security_regressions",
        tier1_app_src,
        closed_fd_probe_src,
        0,
    );

    try expectCompileFail(
        allocator,
        io,
        "std04_t108_overaligned_cli_subcommand_e0510",
        \\use cx.cli;
        \\@repr(C, align: 32)
        \\@cli_command(name: "run", version: "0.1.0")
        \\struct Align32SubOpts {
        \\    @flag(long: "fast")
        \\    fast: bool = false,
        \\}
        \\@cli_command(name: "bad-align32-cli", version: "0.1.0")
        \\enum BadAlign32SubCmd {
        \\    @cli_subcommand(name: "run")
        \\    Run(Align32SubOpts),
        \\}
        \\pub fn main() -> i32 {
        \\    let argv: [str; 2] = ["bad-align32-cli", "run"];
        \\    _ = cli.parse_from_slice[BadAlign32SubCmd](&argv).ok();
        \\    0
        \\}
    ++ "\n",
        .e0510_compile_assertion_failed,
    );
}
