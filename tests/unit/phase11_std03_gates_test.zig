//! Phase 11.2b (`STD-03` §4) Verification, Loopback & Negative Safety Suite – Gates 1–3
//!
//! Proves all mandatory `STD-03` cryptographic, concurrency, simulation, networking, TLS 1.3, and
//! HTTP/1.1 verification gates across all four execution tiers (`Pre-Opt MirVm`, `Post-Opt MirVm`,
//! `-ofmt=c`, and `LLVM`) in both `--dev` (`is_release = false`) and `--release` (`is_release = true`):
//! - Gate 1A: BLAKE3 (`C-06` boundaries + XOF + `.obao` `BaoVerifier`), FIPS 180-4 SHA-2, RFC 4231
//!   HMAC, RFC 5869 HKDF, RFC 8032 + Wycheproof Ed25519 (`tcId: 49`), RFC 9162 Merkle, Wyhash v4.3
//!   `Fingerprint128`, X25519, P-256/P-384, RSA-2048 PSS & PKCS#1v1.5, AEADs, & RFC 8448 TLS 1.3 HKDF,
//! - Gate 1B: `cx.sync`, `cx.async`, `SimReactor` `1h` virtual sleep (`< 50 ms` wall) + seeded
//!   schedule replay + `csprng.fill` routing, and `Fix-08B` `64 B` `CompletionReaper` quarantine,
//! - Gate 1C: `Ipv4Addr`/`Ipv6Addr`/`SocketAddr`, DNS `H-06`, 3-cert X.509v3 SAN/IP/expiry, `Span16`
//!   HTTP/1.1 anti-smuggling, `fsm: match` chunked decoding, & cross-origin redirect sanitization,
//! - Gate 2: Live loopback `UdpSocket`, `TcpListener`/`TcpStream` Happy Eyeballs, TLS 1.3 1-RTT
//!   handshake, and `cx.http.Client` keep-alive + `fetch_blake3_verified` + `fetch_bao_verified`,
//! - Gate 3: Negative `compile_fail` matrix (`E0304`, `E0306`/`E0309`, `E0317`, `E0322`, `E0324`,
//!   `E0402`) and 5-target `--sast-strict` zero-diagnostic cross-compilation matrix.
//!
//! Temporary native binaries live inside `.zig-cache/std03_gates_tmp_*` and clean up via `defer`.

const std = @import("std");
const builtin = @import("builtin");
const corex = @import("corex");

const FileId = corex.FileId;
const PackageId = corex.PackageId;
const Span = corex.Span;
const CompilerDb = corex.CompilerDb;
const DiagnosticSink = corex.DiagnosticSink;
const DiagnosticCode = corex.DiagnosticCode;
const TargetSpec = corex.TargetSpec;
const mir_sast = corex.mir_sast;

// ---------------------------------------- TYPES ----------------------------------------

/// Mounted `FileId` handles for `core/**/*.cx`, `stdlib/cx/*.cx`, and optional `__std03_probe`.
const MountedStdBundle = struct {
    /// Fixed storage for up to `31` mounted standard-library `FileId`s.
    storage: [CORE_MODULE_PATHS.len + CX_STDLIB_PATHS.len + 1]FileId = undefined,
    /// Active count (`30` without probe, `31` with `__std03_probe`).
    count: usize = 0,
    /// Optional `FileId` of the mounted `cx.__std03_probe` submodule.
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
    "stdlib/cx/str.cx",
    "stdlib/cx/sync.cx",
    "stdlib/cx/time.cx",
    "stdlib/cx/bench.cx",
    "stdlib/cx/cli.cx",
    "stdlib/cx/serde.cx",
    "stdlib/cx/test.cx",
};

/// Cross-compilation targets covering all 5 OS `@cfg` branches (`windows`, `linux`, `macos`, `wasi`, `freestanding`).
const FIVE_TARGET_MATRIX = [_]TargetSpec{
    TargetSpec.X86_64_WINDOWS_MSVC,
    TargetSpec.X86_64_LINUX_GNU,
    TargetSpec.AARCH64_LINUX_GNU,
    TargetSpec.AARCH64_APPLE_DARWIN,
    TargetSpec.WASM32_UNKNOWN_WASI,
    TargetSpec.WASM32_UNKNOWN_FREESTANDING,
};

/// Monotonic atomic counter guaranteeing collision-free `.zig-cache/std03_gates_tmp_*` directories.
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

/// Mounts all 14 `core/**/*.cx` and 16 `stdlib/cx/*.cx` files (plus optional `cx.__std03_probe`) into `db`.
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

    const net_tests_divider = "\n// ---------------------------------------- TESTS ----------------------------------------\n";
    const net_probe_shim =
        "\n/| Exposes `decode_dns_wire_name` to `cx.__std03_probe` for `H-06` verification.\n" ++
        "pub(pkg) fn __std03_decode_dns_wire_name(\n" ++
        "    packet: &[u8],\n" ++
        "    start_offset: usize,\n" ++
        "    out_name: &mut [u8],\n" ++
        "    /,\n" ++
        ") -> (usize, usize)!IoError {\n" ++
        "    decode_dns_wire_name(packet, start_offset, out_name)\n" ++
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
                "{s}\npub mod __std03_probe;\n",
                .{norm_bytes},
            );
            defer allocator.free(augmented_mod);
            _ = try db.setInput(fid, augmented_mod, .high);
        } else if (i == 10 and probe_src_opt != null) {
            if (std.mem.indexOf(u8, norm_bytes, net_tests_divider)) |split_idx| {
                const augmented_net = try std.fmt.allocPrint(
                    allocator,
                    "{s}{s}{s}",
                    .{ norm_bytes[0..split_idx], net_probe_shim, norm_bytes[split_idx..] },
                );
                defer allocator.free(augmented_net);
                _ = try db.setInput(fid, augmented_net, .high);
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
    try db.bindExternalModule(cx_mod_fid, "async", bundle.storage[cx_base + 1]);
    try db.bindExternalModule(cx_mod_fid, "col", bundle.storage[cx_base + 2]);
    try db.bindExternalModule(cx_mod_fid, "crypto", bundle.storage[cx_base + 3]);
    try db.bindExternalModule(cx_mod_fid, "env", bundle.storage[cx_base + 4]);
    try db.bindExternalModule(cx_mod_fid, "fs", bundle.storage[cx_base + 5]);
    try db.bindExternalModule(cx_mod_fid, "http", bundle.storage[cx_base + 6]);
    try db.bindExternalModule(cx_mod_fid, "io", bundle.storage[cx_base + 7]);
    try db.bindExternalModule(cx_mod_fid, "math", bundle.storage[cx_base + 8]);
    try db.bindExternalModule(cx_mod_fid, "mem", bundle.storage[cx_base + 9]);
    try db.bindExternalModule(cx_mod_fid, "net", bundle.storage[cx_base + 10]);
    try db.bindExternalModule(cx_mod_fid, "path", bundle.storage[cx_base + 11]);
    try db.bindExternalModule(cx_mod_fid, "process", bundle.storage[cx_base + 12]);
    try db.bindExternalModule(cx_mod_fid, "str", bundle.storage[cx_base + 13]);
    try db.bindExternalModule(cx_mod_fid, "sync", bundle.storage[cx_base + 14]);
    try db.bindExternalModule(cx_mod_fid, "time", bundle.storage[cx_base + 15]);
    try db.bindExternalModule(cx_mod_fid, "bench", bundle.storage[cx_base + 16]);
    try db.bindExternalModule(cx_mod_fid, "cli", bundle.storage[cx_base + 17]);
    try db.bindExternalModule(cx_mod_fid, "serde", bundle.storage[cx_base + 18]);
    try db.bindExternalModule(cx_mod_fid, "test", bundle.storage[cx_base + 19]);

    bundle.count = CORE_MODULE_PATHS.len + CX_STDLIB_PATHS.len;
    if (probe_src_opt) |probe_src| {
        const probe_fid = FileId.fromInt(base_file_id + @as(u32, @intCast(bundle.count)));
        bundle.storage[bundle.count] = probe_fid;
        bundle.probe_fid = probe_fid;
        bundle.count += 1;
        try db.setFilePackageId(probe_fid, .std_core);
        try db.setFilePath(probe_fid, "stdlib/cx/__std03_probe.cx");
        _ = try db.setInput(probe_fid, probe_src, .low);
        try db.bindExternalModule(cx_mod_fid, "__std03_probe", probe_fid);
    }
    return bundle;
}

/// Collects all parse, signature, body, and 4-pass SAST diagnostics for `fid` into `out_sink`.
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
    const def_ids = try db.allocator.alloc(corex.DefId, tree.entries.len);
    defer db.allocator.free(def_ids);
    for (tree.entries, 0..) |entry, i| {
        def_ids[i] = entry.def_id;
    }
    for (def_ids) |def_id| {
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
            if (db.parseCst(mod_fid)) |p_art| {
                if (p_art.diagnostics.hasErrors()) dumpDiagnostics(label, &p_art.diagnostics);
            } else |_| {}
            if (db.getSignatureDiagnostics(mod_fid)) |sig_s| {
                if (sig_s.hasErrors()) dumpDiagnostics(label, sig_s);
            }
        }
        var act_defs: std.ArrayListUnmanaged(corex.DefId) = .empty;
        defer act_defs.deinit(allocator);
        db.collectActiveModuleDefIds(allocator, &.{root_fid}, reach_list.items, &act_defs) catch {};
        for (act_defs.items) |def_id| {
            if (db.getBodyDiagnostics(def_id)) |b_sink| {
                if (b_sink.hasErrors()) dumpDiagnostics(label, b_sink);
            }
            if (db.getSastDiagnostics(def_id)) |s_sink| {
                if (s_sink.hasErrors()) dumpDiagnostics(label, s_sink);
            }
        }
        return oracle_err;
    };
    return report;
}

/// Creates a fresh isolated `.zig-cache/std03_gates_tmp_<label>_<seq>` directory on disk.
fn createIsolatedTmpDir(allocator: std.mem.Allocator, io: std.Io, label: []const u8) ![]u8 {
    const dir_path = try std.fmt.allocPrint(
        allocator,
        ".zig-cache/std03_gates_tmp_{s}_{d}",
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

    const std_bundle = try mountStdCoreAndCxIntoDb(allocator, io, &db, 1, probe_src_opt);
    const app_fid = FileId.fromInt(0);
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

    // [2] Execute remaining two combinations natively: `-ofmt=c (--release)` and `LLVM (--dev)`:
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

/// Verifies live OS-socket `app_src` across all 4 native host configurations (`-ofmt=c` & `LLVM`, `--dev` & `--release`).
fn verifyNativeHostDevAndRelease(
    allocator: std.mem.Allocator,
    io: std.Io,
    label: []const u8,
    app_src: []const u8,
    expected_rc: u8,
) !void {
    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());

    const std_bundle = try mountStdCoreAndCxIntoDb(allocator, io, &db, 1, null);
    const app_fid = FileId.fromInt(0);
    _ = try db.setInput(app_fid, app_src, .low);

    var front_sink = DiagnosticSink.init(allocator);
    defer front_sink.deinit();
    try collectAllDiagnostics(&db, app_fid, &front_sink);
    if (front_sink.diagnostics.items.len > 0) {
        dumpDiagnostics(label, &front_sink);
    }
    try std.testing.expectEqual(@as(usize, 0), front_sink.diagnostics.items.len);

    const tmp_dir = try createIsolatedTmpDir(allocator, io, label);
    defer cleanupIsolatedTmpDir(allocator, io, tmp_dir);

    const exe_ext = if (builtin.os.tag == .windows) ".exe" else "";
    const c99_dev_exe = try std.fmt.allocPrint(allocator, "{s}/c99_dev{s}", .{ tmp_dir, exe_ext });
    defer allocator.free(c99_dev_exe);
    const c99_rel_exe = try std.fmt.allocPrint(allocator, "{s}/c99_rel{s}", .{ tmp_dir, exe_ext });
    defer allocator.free(c99_rel_exe);
    const llvm_dev_exe = try std.fmt.allocPrint(allocator, "{s}/llvm_dev{s}", .{ tmp_dir, exe_ext });
    defer allocator.free(llvm_dev_exe);
    const llvm_rel_exe = try std.fmt.allocPrint(allocator, "{s}/llvm_rel{s}", .{ tmp_dir, exe_ext });
    defer allocator.free(llvm_rel_exe);

    var native_sink = DiagnosticSink.init(allocator);
    defer native_sink.deinit();

    const configs = [_]struct { path: []const u8, backend: corex.codegen_abi.CodegenBackend }{
        .{
            .path = c99_dev_exe,
            .backend = .{
                .tier_a_c99 = .{
                    .target = TargetSpec.host(),
                    .is_release_mode = false,
                    .has_line_directives = false,
                },
            },
        },
        .{
            .path = c99_rel_exe,
            .backend = .{
                .tier_a_c99 = .{
                    .target = TargetSpec.host(),
                    .is_release_mode = true,
                    .has_line_directives = false,
                },
            },
        },
        .{
            .path = llvm_dev_exe,
            .backend = .{
                .tier_b_llvm = .{
                    .target = TargetSpec.host(),
                    .opt_level = .debug_o0,
                    .is_release_mode = false,
                },
            },
        },
        .{
            .path = llvm_rel_exe,
            .backend = .{
                .tier_b_llvm = .{
                    .target = TargetSpec.host(),
                    .is_release_mode = true,
                },
            },
        },
    };

    for (configs) |cfg| {
        var art = db.compileModuleArtifact(
            app_fid,
            cfg.backend,
            .{
                .artifact_kind = .executable,
                .output_path = cfg.path,
                .extra_file_ids = std_bundle.asSlice(),
                .io = io,
                .diagnostic_sink = &native_sink,
            },
        ) catch |compile_err| {
            dumpDiagnostics(label, &native_sink);
            return compile_err;
        };
        defer art.deinit(allocator);

        const run_res = try std.process.run(allocator, io, .{ .argv = &.{cfg.path} });
        defer allocator.free(run_res.stdout);
        defer allocator.free(run_res.stderr);
        try std.testing.expect(run_res.term == .exited);
        try std.testing.expectEqual(expected_rc, run_res.term.exited);
    }
}

// ------------------------------------- PUBLIC API --------------------------------------

// ----------------- Gate 1A: Crypto KAT Suite ------------------

test "test_phase11_std03_gate1a_blake3_bao_sha2_merkle_wyhash_and_tls13_kats" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // Cross-compute Zig `CompilerDb` `Fingerprint128.hashBytes` reference digests for Wyhash v4.3 parity:
    const zig_fp_empty = corex.query_db.Fingerprint128.hashBytes("");
    const zig_fp_abc = corex.query_db.Fingerprint128.hashBytes("abc");
    var pat257: [257]u8 = undefined;
    for (&pat257, 0..) |*slot, i| {
        slot.* = @intCast((i * 29 + 7) % 251);
    }
    const zig_fp_257 = corex.query_db.Fingerprint128.hashBytes(&pat257);

    const gate1a_part1_src = try std.fmt.allocPrint(
        allocator,
        "use cx.col.{{Map, Vec, wyhash_bytes}};\n" ++
            "use cx.crypto.{{\n" ++
            "    CryptoError,\n" ++
            "    blake3,\n" ++
            "    merkle,\n" ++
            "    sha256,\n" ++
            "    sha512,\n" ++
            "    wyhash,\n" ++
            "}};\n" ++
            "use cx.net.tls13_hkdf_expand_label;\n\n" ++
            "fn hex_nibble(ch: u8) -> u8 {{\n" ++
            "    match ch {{\n" ++
            "        b'0'..=b'9' => ch -% b'0',\n" ++
            "        b'a'..=b'f' => (ch -% b'a') +% 10_u8,\n" ++
            "        b'A'..=b'F' => (ch -% b'A') +% 10_u8,\n" ++
            "        _ => 0_u8,\n" ++
            "    }}\n" ++
            "}}\n\n" ++
            "fn decode_hex32(hex_text: str) -> [u8; 32] {{\n" ++
            "    let raw: &[u8] = hex_text.as_bytes();\n" ++
            "    var out: [u8; 32] = [0; 32];\n" ++
            "    var i: usize = 0;\n" ++
            "    while i < 32_usize and (i *% 2_usize) +% 1_usize < raw.len() {{\n" ++
            "        out[i] = (hex_nibble(raw[i *% 2_usize]) << 4_u8)\n" ++
            "            | hex_nibble(raw[(i *% 2_usize) +% 1_usize]);\n" ++
            "        i += 1_usize;\n" ++
            "    }}\n" ++
            "    out\n" ++
            "}}\n\n" ++
            "fn decode_hex_into(hex_text: str, out: &mut [u8]) -> usize {{\n" ++
            "    let raw: &[u8] = hex_text.as_bytes();\n" ++
            "    let pairs: usize = raw.len() / 2_usize;\n" ++
            "    let count: usize = if pairs < out.len() => pairs else out.len();\n" ++
            "    var i: usize = 0;\n" ++
            "    while i < count {{\n" ++
            "        out[i] = (hex_nibble(raw[i *% 2_usize]) << 4_u8)\n" ++
            "            | hex_nibble(raw[(i *% 2_usize) +% 1_usize]);\n" ++
            "        i += 1_usize;\n" ++
            "    }}\n" ++
            "    count\n" ++
            "}}\n\n" ++
            "fn is_blake3_case_valid(\n" ++
            "    pat: &[u8],\n" ++
            "    len_val: usize,\n" ++
            "    key32: &[u8; 32],\n" ++
            "    ctx_str: str,\n" ++
            "    exp_hash: str,\n" ++
            "    exp_keyed: str,\n" ++
            "    exp_derive: str,\n" ++
            ") -> bool {{\n" ++
            "    let slice: &[u8] = pat[0..len_val];\n" ++
            "    if blake3.hash(slice) != decode_hex32(exp_hash) {{ return false; }}\n" ++
            "    if blake3.keyed_hash(key32, slice) != decode_hex32(exp_keyed) {{ return false; }}\n" ++
            "    if blake3.derive_key(ctx_str, slice) != decode_hex32(exp_derive) {{ return false; }}\n" ++
            "    if len_val > 2_049_usize {{ return true; }}\n" ++
            "    var inc = blake3.Hasher.new();\n" ++
            "    var pos: usize = 0;\n" ++
            "    while pos < len_val {{\n" ++
            "        let step: usize = if len_val -% pos > 509_usize => 509_usize else len_val -% pos;\n" ++
            "        inc.update(slice[pos..pos +% step]);\n" ++
            "        pos += step;\n" ++
            "    }}\n" ++
            "    inc.finalize() == decode_hex32(exp_hash)\n" ++
            "}}\n\n" ++
            "pub fn main() -> i32 {{\n" ++
            "    var score = 0;\n\n" ++
            "    // [1] Official BLAKE3 KATs (`0, 1, 64, 65, 1024, 1025, 2049, 8192, 16384` `C-06` + XOF):\n" ++
            "    var pat = Vec[u8].with_capacity(16_384_usize);\n" ++
            "    var idx = 0_usize;\n" ++
            "    while idx < 16_384_usize {{\n" ++
            "        pat.push((idx % 251_usize) as u8);\n" ++
            "        idx += 1_usize;\n" ++
            "    }}\n" ++
            "    let b3_key: [u8; 32] = b\"whats the Elvish word for friend\".*;\n" ++
            "    let b3_ctx = \"BLAKE3 2019-12-27 16:29:52 test vectors context\";\n" ++
            "    let ps: &[u8] = pat.as_slice();\n" ++
            "    let b3_ok: bool = is_blake3_case_valid(\n" ++
            "        ps, 0_usize, &b3_key, b3_ctx,\n" ++
            "        \"af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262\",\n" ++
            "        \"92b2b75604ed3c761f9d6f62392c8a9227ad0ea3f09573e783f1498a4ed60d26\",\n" ++
            "        \"2cc39783c223154fea8dfb7c1b1660f2ac2dcbd1c1de8277b0b0dd39b7e50d7d\",\n" ++
            "    ) and is_blake3_case_valid(\n" ++
            "        ps, 1_usize, &b3_key, b3_ctx,\n" ++
            "        \"2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213\",\n" ++
            "        \"6d7878dfff2f485635d39013278ae14f1454b8c0a3a2d34bc1ab38228a80c95b\",\n" ++
            "        \"b3e2e340a117a499c6cf2398a19ee0d29cca2bb7404c73063382693bf66cb06c\",\n" ++
            "    ) and is_blake3_case_valid(\n" ++
            "        ps, 64_usize, &b3_key, b3_ctx,\n" ++
            "        \"4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98\",\n" ++
            "        \"ba8ced36f327700d213f120b1a207a3b8c04330528586f414d09f2f7d9ccb7e6\",\n" ++
            "        \"a5c4a7053fa86b64746d4bb688d06ad1f02a18fce9afd3e818fefaa7126bf73e\",\n" ++
            "    ) and is_blake3_case_valid(\n" ++
            "        ps, 65_usize, &b3_key, b3_ctx,\n" ++
            "        \"de1e5fa0be70df6d2be8fffd0e99ceaa8eb6e8c93a63f2d8d1c30ecb6b263dee\",\n" ++
            "        \"c0a4edefa2d2accb9277c371ac12fcdbb52988a86edc54f0716e1591b4326e72\",\n" ++
            "        \"51fd05c3c1cfbc8ed67d139ad76f5cf8236cd2acd26627a30c104dfd9d3ff8a8\",\n" ++
            "    ) and is_blake3_case_valid(\n" ++
            "        ps, 1_024_usize, &b3_key, b3_ctx,\n" ++
            "        \"42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7\",\n" ++
            "        \"75c46f6f3d9eb4f55ecaaee480db732e6c2105546f1e675003687c31719c7ba4\",\n" ++
            "        \"7356cd7720d5b66b6d0697eb3177d9f8d73a4a5c5e968896eb6a689684302706\",\n" ++
            "    ) and is_blake3_case_valid(\n" ++
            "        ps, 1_025_usize, &b3_key, b3_ctx,\n" ++
            "        \"d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444\",\n" ++
            "        \"357dc55de0c7e382c900fd6e320acc04146be01db6a8ce7210b7189bd664ea69\",\n" ++
            "        \"effaa245f065fbf82ac186839a249707c3bddf6d3fdda22d1b95a3c970379bcb\",\n" ++
            "    ) and is_blake3_case_valid(\n" ++
            "        ps, 2_049_usize, &b3_key, b3_ctx,\n" ++
            "        \"5f4d72f40d7a5f82b15ca2b2e44b1de3c2ef86c426c95c1af0b6879522563030\",\n" ++
            "        \"9f29700902f7c86e514ddc4df1e3049f258b2472b6dd5267f61bf13983b78dd5\",\n" ++
            "        \"2ea477c5515cc3dd606512ee72bb3e0e758cfae7232826f35fb98ca1bcbdf273\",\n" ++
            "    ) and is_blake3_case_valid(\n" ++
            "        ps, 8_192_usize, &b3_key, b3_ctx,\n" ++
            "        \"aae792484c8efe4f19e2ca7d371d8c467ffb10748d8a5a1ae579948f718a2a63\",\n" ++
            "        \"dc9637c8845a770b4cbf76b8daec0eebf7dc2eac11498517f08d44c8fc00d58a\",\n" ++
            "        \"ad01d7ae4ad059b0d33baa3c01319dcf8088094d0359e5fd45d6aeaa8b2d0c3d\",\n" ++
            "    ) and is_blake3_case_valid(\n" ++
            "        ps, 16_384_usize, &b3_key, b3_ctx,\n" ++
            "        \"f875d6646de28985646f34ee13be9a576fd515f76b5b0a26bb324735041ddde4\",\n" ++
            "        \"9e9fc4eb7cf081ea7c47d1807790ed211bfec56aa25bb7037784c13c4b707b0d\",\n" ++
            "        \"160e18b5878cd0df1c3af85eb25a0db5344d43a6fbd7a8ef4ed98d0714c3f7e1\",\n" ++
            "    );\n" ++
            "    var xof_h = blake3.Hasher.new();\n" ++
            "    xof_h.update(ps[0..65]);\n" ++
            "    var xof_out: [u8; 64] = [0; 64];\n" ++
            "    xof_h.finalize_xof(&mut xof_out);\n" ++
            "    var exp_xof: [u8; 64] = [0; 64];\n" ++
            "    _ = decode_hex_into(\n" ++
            "        \"de1e5fa0be70df6d2be8fffd0e99ceaa8eb6e8c93a63f2d8d1c30ecb6b263dee\", exp_xof[0..32],\n" ++
            "    );\n" ++
            "    _ = decode_hex_into(\n" ++
            "        \"0e16e0a4749d6811dd1d6d1265c29729b1b75a9ac346cf93f0e1d7296dfcfd43\", exp_xof[32..64],\n" ++
            "    );\n" ++
            "    if b3_ok and xof_out == exp_xof {{\n" ++
            "        score += 1;\n" ++
            "    }}\n\n" ++
            "    // [2] `.obao` `BaoVerifier`: `[0x00; 2049]` root, `verified_len()` withheld before `finish()`,\n" ++
            "    //     truncation -> `.UnexpectedEof`, trailing -> `.TrailingBytes`, tamper BEFORE `out_plain`:\n" ++
            "    var zeros_2049 = Vec[u8].with_capacity(2_049_usize);\n" ++
            "    var z_i = 0_usize;\n" ++
            "    while z_i < 2_049_usize {{ zeros_2049.push(0_u8); z_i += 1_usize; }}\n" ++
            "    var obao_vec = Vec[u8].new();\n" ++
            "    let bao_root: [u8; 32] = blake3.encode_obao(zeros_2049.as_slice(), &mut obao_vec);\n" ++
            "    let exp_bao_root: [u8; 32] = decode_hex32(\n" ++
            "        \"b982335435308f3f5f5f51f5d45ecae6194641975e7b0bcaa1facd48ebabb28e\",\n" ++
            "    );\n" ++
            "    var spec_obao: [u8; 136] = [0; 136];\n" ++
            "    _ = decode_hex_into(\"0108000000000000\", spec_obao[0..8]);\n" ++
            "    _ = decode_hex_into(\n" ++
            "        \"a04fc7e7e6831a11965e686a56952b0830aadd1555beabcc79b8db5c93e680d3\", spec_obao[8..40],\n" ++
            "    );\n" ++
            "    _ = decode_hex_into(\n" ++
            "        \"c37466bfff693873425adf2590fc7058f0f99b3d33103f87431d6fd1823e58da\", spec_obao[40..72],\n" ++
            "    );\n" ++
            "    _ = decode_hex_into(\n" ++
            "        \"91715ad631c858232d522cc2ff678052288c8c540fc6ab6c5fa5104cb63e0d39\", spec_obao[72..104],\n" ++
            "    );\n" ++
            "    _ = decode_hex_into(\n" ++
            "        \"f0eef3b0033abb623278828fcc75f90c65bde353141ec7c6854eae1c515b93ca\", spec_obao[104..136],\n" ++
            "    );\n" ++
            "    let spec_obao_ref: &[u8] = (&spec_obao)[0..136];\n" ++
            "    var ver_ok = blake3.BaoVerifier.new(&spec_obao, exp_bao_root) catch return 201;\n" ++
            "    let withheld_0: bool = ver_ok.verified_len() == .None;\n" ++
            "    var plain_chunk: [u8; 1_024] = [0xAA_u8; 1_024];\n" ++
            "    let z_slice: &[u8] = zeros_2049.as_slice();\n" ++
            "    let c0_n: usize = ver_ok.verify_chunk(&spec_obao, z_slice[0..1_024], &mut plain_chunk) catch return 202;\n" ++
            "    let c1_n: usize = ver_ok.verify_chunk(&spec_obao, z_slice[1_024..2_048], &mut plain_chunk) catch return 203;\n" ++
            "    let withheld_mid: bool = ver_ok.verified_len() == .None;\n" ++
            "    var trunc_ver = ver_ok;\n" ++
            "    let trunc_eof_ok: bool = trunc_ver.finish(&spec_obao) == .Err(.UnexpectedEof);\n" ++
            "    let c2_n: usize = ver_ok.verify_chunk(&spec_obao, z_slice[2_048..2_049], &mut plain_chunk) catch return 204;\n" ++
            "    let withheld_pre_fin: bool = ver_ok.verified_len() == .None;\n" ++
            "    var trail_obao = Vec[u8].new();\n" ++
            "    trail_obao.extend_from_slice(&spec_obao);\n" ++
            "    trail_obao.push(0x99_u8);\n" ++
            "    var trail_ver = ver_ok;\n" ++
            "    let trail_ok: bool = trail_ver.finish(trail_obao.as_slice()) == .Err(.TrailingBytes);\n" ++
            "    let fin_len: u64 = ver_ok.finish(&spec_obao) catch return 205;\n" ++
            "    let post_fin_ok: bool = ver_ok.verified_len() == .Some(2_049_u64) and fin_len == 2_049_u64;\n" ++
            "    // Mid-stream tamper in chunk 1 MUST fail BEFORE touching `guard_plain`:\n" ++
            "    var tamper_ver = blake3.BaoVerifier.new(&spec_obao, exp_bao_root) catch return 206;\n" ++
            "    _ = tamper_ver.verify_chunk(&spec_obao, z_slice[0..1_024], &mut plain_chunk) catch return 207;\n" ++
            "    var bad_chunk1: [u8; 1_024] = [0_u8; 1_024];\n" ++
            "    bad_chunk1[511] = 0x01_u8;\n" ++
            "    var guard_plain: [u8; 1_024] = [0x5A_u8; 1_024];\n" ++
            "    let tamper_res: usize!CryptoError = tamper_ver.verify_chunk(&spec_obao, &bad_chunk1, &mut guard_plain);\n" ++
            "    var guard_untouched = true;\n" ++
            "    var g_i = 0_usize;\n" ++
            "    while g_i < 1_024_usize {{\n" ++
            "        if guard_plain[g_i] != 0x5A_u8 {{ guard_untouched = false; }}\n" ++
            "        g_i += 1_usize;\n" ++
            "    }}\n" ++
            "    if bao_root == exp_bao_root and obao_vec.as_slice() == spec_obao_ref\n" ++
            "        and withheld_0 and withheld_mid and withheld_pre_fin\n" ++
            "        and c0_n == 1_024_usize and c1_n == 1_024_usize and c2_n == 1_usize\n" ++
            "        and trunc_eof_ok and trail_ok and post_fin_ok\n" ++
            "        and tamper_res == .Err(.AuthenticationFailed) and guard_untouched\n" ++
            "    {{\n" ++
            "        score += 2;\n" ++
            "    }}\n\n" ++
            "    // [3] FIPS 180-4 SHA-256/384/512 + RFC 4231 HMAC-SHA256/512 + RFC 5869 HKDF-SHA256:\n" ++
            "    let s256_ok: bool = sha256.hash(b\"\") == decode_hex32(\n" ++
            "        \"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\",\n" ++
            "    ) and sha256.hash(b\"abc\") == decode_hex32(\n" ++
            "        \"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad\",\n" ++
            "    ) and sha256.hash(b\"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq\") == decode_hex32(\n" ++
            "        \"248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1\",\n" ++
            "    );\n" ++
            "    var exp_384_abc: [u8; 48] = [0; 48];\n" ++
            "    _ = decode_hex_into(\n" ++
            "        \"cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed\", exp_384_abc[0..32],\n" ++
            "    );\n" ++
            "    _ = decode_hex_into(\"8086072ba1e7cc2358baeca134c825a7\", exp_384_abc[32..48]);\n" ++
            "    var exp_512_abc: [u8; 64] = [0; 64];\n" ++
            "    _ = decode_hex_into(\n" ++
            "        \"ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a\", exp_512_abc[0..32],\n" ++
            "    );\n" ++
            "    _ = decode_hex_into(\n" ++
            "        \"2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f\", exp_512_abc[32..64],\n" ++
            "    );\n" ++
            "    let hmac256_ok: bool = sha256.hmac(b\"Jefe\", b\"what do ya want for nothing?\") == decode_hex32(\n" ++
            "        \"5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843\",\n" ++
            "    );\n" ++
            "    var exp_hmac512: [u8; 64] = [0; 64];\n" ++
            "    _ = decode_hex_into(\n" ++
            "        \"164b7a7bfcf819e2e395fbe73b56e0a387bd64222e831fd610270cd7ea250554\", exp_hmac512[0..32],\n" ++
            "    );\n" ++
            "    _ = decode_hex_into(\n" ++
            "        \"9758bf75c05a994a6d034f65f8f0e6fdcaeab1a34d4a6b4b636e070a38bce737\", exp_hmac512[32..64],\n" ++
            "    );\n" ++
            "    let hmac512_ok: bool = sha512.hmac(b\"Jefe\", b\"what do ya want for nothing?\") == exp_hmac512;\n" ++
            "    let hkdf_ikm: [u8; 22] = [0x0B_u8; 22];\n" ++
            "    let hkdf_salt: [u8; 13] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];\n" ++
            "    let hkdf_info: [u8; 10] = [0xF0, 0xF1, 0xF2, 0xF3, 0xF4, 0xF5, 0xF6, 0xF7, 0xF8, 0xF9];\n" ++
            "    let hkdf_prk: [u8; 32] = sha256.hkdf_extract(&hkdf_salt, &hkdf_ikm);\n" ++
            "    var hkdf_okm: [u8; 42] = [0; 42];\n" ++
            "    let hkdf_exp_res = sha256.hkdf_expand(&hkdf_prk, &hkdf_info, &mut hkdf_okm);\n" ++
            "    var exp_okm: [u8; 42] = [0; 42];\n" ++
            "    _ = decode_hex_into(\n" ++
            "        \"3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf\", exp_okm[0..32],\n" ++
            "    );\n" ++
            "    _ = decode_hex_into(\"34007208d5b887185865\", exp_okm[32..42]);\n" ++
            "    if s256_ok and sha512.hash_384(b\"abc\") == exp_384_abc and sha512.hash(b\"abc\") == exp_512_abc\n" ++
            "        and hmac256_ok and hmac512_ok\n" ++
            "        and hkdf_prk == decode_hex32(\"077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5\")\n" ++
            "        and hkdf_exp_res == .Ok(()) and hkdf_okm == exp_okm\n" ++
            "    {{\n" ++
            "        score += 4;\n" ++
            "    }}\n\n" ++
            "    // [4] RFC 9162 Merkle 7-leaf inclusion & consistency (`3 -> 7` & `4 -> 7`) + tamper rejections:\n" ++
            "    let leaf4: [u8; 32] = merkle.leaf_hash(&[4_u8]);\n" ++
            "    let root3: [u8; 32] = decode_hex32(\n" ++
            "        \"3b6cccd7e3e023ff393006f030315ee7ad9eb111b022b41fba7e5b7a3973f688\",\n" ++
            "    );\n" ++
            "    let root4: [u8; 32] = decode_hex32(\n" ++
            "        \"9bcd51240af4005168f033121ba85be5a6ed4f0e6a5fac262066729b8fbfdecb\",\n" ++
            "    );\n" ++
            "    let root7: [u8; 32] = decode_hex32(\n" ++
            "        \"3560191803028444b232018ac047fdb561c09c23a7a6876c85e08b5e4d48e9f3\",\n" ++
            "    );\n" ++
            "    let inc_path: [[u8; 32]; 3] = [\n" ++
            "        decode_hex32(\"9f1afa4dc124cba73134e82ff50f17c8f7164257c79fed9a13f5943a6acb8e3d\"),\n" ++
            "        decode_hex32(\"40d88127d4d31a3891f41598eeed41174e5bc89b1eb9bbd66a8cbfc09956a3fd\"),\n" ++
            "        root4,\n" ++
            "    ];\n" ++
            "    let cons_3_7: [[u8; 32]; 4] = [\n" ++
            "        decode_hex32(\"fcf0a6c700dd13e274b6fba8deea8dd9b26e4eedde3495717cac8408c9c5177f\"),\n" ++
            "        decode_hex32(\"583c7dfb7b3055d99465544032a571e10a134b1b6f769422bbb71fd7fa167a5d\"),\n" ++
            "        decode_hex32(\"a20bf9a7cc2dc8a08f5f415a71b19f6ac427bab54d24eec868b5d3103449953a\"),\n" ++
            "        decode_hex32(\"89c929834ed1459b07f65b5e1a2143a8cf5d8efdf30f49ffffa328bb1d9133bb\"),\n" ++
            "    ];\n" ++
            "    let cons_4_7: [[u8; 32]; 1] = [\n" ++
            "        decode_hex32(\"89c929834ed1459b07f65b5e1a2143a8cf5d8efdf30f49ffffa328bb1d9133bb\"),\n" ++
            "    ];\n" ++
            "    var bad_inc: [[u8; 32]; 3] = inc_path;\n" ++
            "    bad_inc[1][0] ^= 0x01_u8;\n" ++
            "    if leaf4 == decode_hex32(\"4f35212d12f9ad2036492c95f1fe79baf4ec7bd9bef3dffa7579f2293ff546a4\")\n" ++
            "        and merkle.verify_inclusion(&leaf4, 4_u64, 7_u64, &inc_path, &root7) == .Ok(())\n" ++
            "        and merkle.verify_inclusion(&leaf4, 4_u64, 7_u64, inc_path[0..2], &root7) == .Err(.InvalidProof)\n" ++
            "        and merkle.verify_inclusion(&leaf4, 7_u64, 7_u64, &inc_path, &root7) == .Err(.InvalidProof)\n" ++
            "        and merkle.verify_inclusion(&leaf4, 4_u64, 7_u64, &bad_inc, &root7) == .Err(.InvalidProof)\n" ++
            "        and merkle.verify_consistency(3_u64, 7_u64, &cons_3_7, &root3, &root7) == .Ok(())\n" ++
            "        and merkle.verify_consistency(4_u64, 7_u64, &cons_4_7, &root4, &root7) == .Ok(())\n" ++
            "        and merkle.verify_consistency(8_u64, 7_u64, &cons_4_7, &root4, &root7) == .Err(.InvalidProof)\n" ++
            "    {{\n" ++
            "        score += 8;\n" ++
            "    }}\n\n" ++
            "    // [5] Wyhash v4.3 64-bit KATs & 128-bit `Fingerprint128` parity vs Stage-0 `query_db.zig`:\n" ++
            "    var wy_pat257: [u8; 257] = [0; 257];\n" ++
            "    var w_i: usize = 0;\n" ++
            "    while w_i < 257_usize {{\n" ++
            "        wy_pat257[w_i] = ((w_i *% 29_usize +% 7_usize) % 251_usize) as u8;\n" ++
            "        w_i += 1_usize;\n" ++
            "    }}\n" ++
            "    let fp_e = wyhash.hash128(b\"\");\n" ++
            "    let fp_abc = wyhash.hash128(b\"abc\");\n" ++
            "    let fp_257 = wyhash.hash128(&wy_pat257);\n" ++
            "    let fp_hi_diff = wyhash.Fingerprint128 {{ low: fp_abc.low, high: fp_abc.high ^ 1_u64 }};\n" ++
            "    let fp_lo_diff = wyhash.Fingerprint128 {{ low: fp_abc.low ^ 1_u64, high: fp_abc.high }};\n" ++
            "    var fp_map = Map[wyhash.Fingerprint128, u32].new();\n" ++
            "    _ = fp_map.insert(fp_e, 10_u32);\n" ++
            "    _ = fp_map.insert(fp_abc, 20_u32);\n" ++
            "    _ = fp_map.insert(fp_257, 30_u32);\n" ++
            "    _ = fp_map.insert(fp_hi_diff, 40_u32);\n" ++
            "    _ = fp_map.insert(fp_lo_diff, 50_u32);\n" ++
            "    let got_abc: u32 = if fp_map.get(&fp_abc) is .Some(val_ref) => val_ref.* else 0_u32;\n" ++
            "    let got_hi: u32 = if fp_map.get(&fp_hi_diff) is .Some(val_ref) => val_ref.* else 0_u32;\n" ++
            "    let got_lo: u32 = if fp_map.get(&fp_lo_diff) is .Some(val_ref) => val_ref.* else 0_u32;\n" ++
            "    if wyhash.SEED_HIGH == 0x9E37_79B9_7F4A_7C15_u64\n" ++
            "        and wyhash.hash(b\"\", 0_u64) == 0x9322_8A4D_E0EE_C5A2_u64\n" ++
            "        and wyhash.hash(b\"a\", 1_u64) == 0xC5BA_C3DB_1787_13C4_u64\n" ++
            "        and wyhash.hash(b\"abc\", 2_u64) == 0xA97F_2F7B_1D9B_3314_u64\n" ++
            "        and wyhash.hash(b\"message digest\", 3_u64) == 0x786D_1F1D_F380_1DF4_u64\n" ++
            "        and wyhash.hash(b\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789\", 5_u64)\n" ++
            "            == 0xB9E7_34F1_17CF_AF70_u64\n" ++
            "        and wyhash_bytes(b\"abc\", 0_u64) == fp_abc.low\n" ++
            "        and fp_e.low == 0x{X}_u64 and fp_e.high == 0x{X}_u64\n" ++
            "        and fp_abc.low == 0x{X}_u64 and fp_abc.high == 0x{X}_u64\n" ++
            "        and fp_257.low == 0x{X}_u64 and fp_257.high == 0x{X}_u64\n" ++
            "        and fp_map.len() == 5_usize and got_abc == 20_u32\n" ++
            "        and got_hi == 40_u32 and got_lo == 50_u32\n" ++
            "    {{\n" ++
            "        score += 16;\n" ++
            "    }}\n\n" ++
            "    // [6] RFC 8448 §3 TLS 1.3 Key Schedule & `cx.net.tls13_hkdf_expand_label`:\n" ++
            "    let zeros32: [u8; 32] = [0; 32];\n" ++
            "    let empty_sha: [u8; 32] = sha256.hash(&[]);\n" ++
            "    let early_sec: [u8; 32] = sha256.hkdf_extract(&zeros32, &zeros32);\n" ++
            "    var derived1: [u8; 32] = [0; 32];\n" ++
            "    tls13_hkdf_expand_label(&early_sec, \"derived\", &empty_sha, &mut derived1) catch return 208;\n" ++
            "    let rfc_shared: [u8; 32] = decode_hex32(\n" ++
            "        \"8bd4054fb55b9d63fdfbacf9f04b9f0d35e6d63f537563efd46272900f89492d\",\n" ++
            "    );\n" ++
            "    let hs_sec: [u8; 32] = sha256.hkdf_extract(&derived1, &rfc_shared);\n" ++
            "    var derived2: [u8; 32] = [0; 32];\n" ++
            "    tls13_hkdf_expand_label(&hs_sec, \"derived\", &empty_sha, &mut derived2) catch return 209;\n" ++
            "    let master_sec: [u8; 32] = sha256.hkdf_extract(&derived2, &zeros32);\n" ++
            "    let s_hs_sec: [u8; 32] = decode_hex32(\n" ++
            "        \"b67b7d690cc16c4e75e54213cb2d37b4e9c912bcded9105d42befd59d391ad38\",\n" ++
            "    );\n" ++
            "    var s_hs_key: [u8; 16] = [0; 16];\n" ++
            "    var s_hs_iv: [u8; 12] = [0; 12];\n" ++
            "    tls13_hkdf_expand_label(&s_hs_sec, \"key\", &[], &mut s_hs_key) catch return 210;\n" ++
            "    tls13_hkdf_expand_label(&s_hs_sec, \"iv\", &[], &mut s_hs_iv) catch return 211;\n" ++
            "    var exp_shs_key: [u8; 16] = [0; 16];\n" ++
            "    var exp_shs_iv: [u8; 12] = [0; 12];\n" ++
            "    _ = decode_hex_into(\"3fce516009c21727d0f2e4e86ee403bc\", &mut exp_shs_key);\n" ++
            "    _ = decode_hex_into(\"5d313eb2671276ee13000b30\", &mut exp_shs_iv);\n" ++
            "    if early_sec == decode_hex32(\"33ad0a1c607ec03b09e6cd9893680ce210adf300aa1f2660e1b22e10f170f92a\")\n" ++
            "        and hs_sec == decode_hex32(\"1dc826e93606aa6fdc0aadc12f741b01046aa6b99f691ed221a9f0ca043fbeac\")\n" ++
            "        and master_sec == decode_hex32(\"18df06843d13a08bf2a449844c5f8a478001bc4d4c627984d5a41da8d0402919\")\n" ++
            "        and s_hs_key == exp_shs_key and s_hs_iv == exp_shs_iv\n" ++
            "    {{\n" ++
            "        score += 32;\n" ++
            "    }}\n\n" ++
            "    score\n" ++
            "}}\n",
        .{
            zig_fp_empty.low,
            zig_fp_empty.high,
            zig_fp_abc.low,
            zig_fp_abc.high,
            zig_fp_257.low,
            zig_fp_257.high,
        },
    );
    defer allocator.free(gate1a_part1_src);

    try verifyFourTierDevAndRelease(
        allocator,
        io,
        "gate1a_hashes_bao_merkle_wyhash",
        gate1a_part1_src,
        null,
        63,
    );
}

test "test_phase11_std03_gate1a_ed25519_wycheproof_x25519_ecdsa_rsa_and_aead_kats" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const gate1a_probe_src =
        "/# Phase 11.2b Gate 1A Cryptographic Signature, ECDH & AEAD KAT Probe\n" ++
        "/#\n" ++
        "/# Exercises `cx.crypto` public APIs and `pub(pkg)` `tls_sig` P-384 / RSA-2048 verifiers.\n\n" ++
        "use cx.crypto.{\n" ++
        "    Ed25519SigningKey,\n" ++
        "    P256Secret,\n" ++
        "    X25519Secret,\n" ++
        "    aes128_gcm,\n" ++
        "    chacha20_poly1305,\n" ++
        "    ed25519,\n" ++
        "    p256,\n" ++
        "    sha256,\n" ++
        "    tls_sig,\n" ++
        "    x25519,\n" ++
        "};\n\n" ++
        "// -------------------------------------- INTERNALS --------------------------------------\n\n" ++
        "/| Decodes one ASCII hex character into its 4-bit value.\n" ++
        "fn hex_nib(ch: u8, /) -> u8 {\n" ++
        "    match ch {\n" ++
        "        b'0'..=b'9' => ch -% b'0',\n" ++
        "        b'a'..=b'f' => (ch -% b'a') +% 10_u8,\n" ++
        "        b'A'..=b'F' => (ch -% b'A') +% 10_u8,\n" ++
        "        _ => 0_u8,\n" ++
        "    }\n" ++
        "}\n\n" ++
        "/| Decodes `hex_text` into `out`, returning the number of bytes written.\n" ++
        "fn decode_hex_buf(hex_text: str, out: &mut [u8], /) -> usize {\n" ++
        "    let raw: &[u8] = hex_text.as_bytes();\n" ++
        "    let pairs: usize = raw.len() / 2_usize;\n" ++
        "    let limit: usize = if pairs < out.len() => pairs else out.len();\n" ++
        "    var i: usize = 0;\n" ++
        "    while i < limit {\n" ++
        "        out[i] = (hex_nib(raw[i *% 2_usize]) << 4_u8)\n" ++
        "            | hex_nib(raw[(i *% 2_usize) +% 1_usize]);\n" ++
        "        i += 1_usize;\n" ++
        "    }\n" ++
        "    limit\n" ++
        "}\n\n" ++
        "/| Decodes a slice of hex string chunks sequentially into `out`.\n" ++
        "fn decode_hex_chunks(chunks: &[str], out: &mut [u8], /) -> usize {\n" ++
        "    var pos: usize = 0;\n" ++
        "    var idx: usize = 0;\n" ++
        "    while idx < chunks.len() and pos < out.len() {\n" ++
        "        pos += decode_hex_buf(chunks[idx], out[pos..out.len()]);\n" ++
        "        idx += 1_usize;\n" ++
        "    }\n" ++
        "    pos\n" ++
        "}\n\n" ++
        "/| Decodes a 32-byte hex string.\n" ++
        "fn hex32(hex_text: str, /) -> [u8; 32] {\n" ++
        "    var out: [u8; 32] = [0; 32];\n" ++
        "    _ = decode_hex_buf(hex_text, &mut out);\n" ++
        "    out\n" ++
        "}\n\n" ++
        "/| Decodes a 64-byte Ed25519 signature from two 32-byte hex halves.\n" ++
        "fn hex64(hi_hex: str, lo_hex: str, /) -> [u8; 64] {\n" ++
        "    var out: [u8; 64] = [0; 64];\n" ++
        "    _ = decode_hex_buf(hi_hex, out[0..32]);\n" ++
        "    _ = decode_hex_buf(lo_hex, out[32..64]);\n" ++
        "    out\n" ++
        "}\n\n" ++
        "/| Verifies RFC 8032 §7.1 Ed25519 Tests 1 and 2 (`@inline(never)` rewinds `MirVm` arena).\n" ++
        "@inline(never)\n" ++
        "fn is_ed25519_rfc8032_1_2_ok() -> bool {\n" ++
        "    let seed1: [u8; 32] = hex32(\"9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60\");\n" ++
        "    let pk1: [u8; 32] = hex32(\"d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a\");\n" ++
        "    let sig1: [u8; 64] = hex64(\n" ++
        "        \"e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155\",\n" ++
        "        \"5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b\",\n" ++
        "    );\n" ++
        "    let sk_wrap = Ed25519SigningKey.from_seed(seed1);\n" ++
        "    let seed2: [u8; 32] = hex32(\"4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb\");\n" ++
        "    let pk2: [u8; 32] = hex32(\"3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c\");\n" ++
        "    let sig2: [u8; 64] = hex64(\n" ++
        "        \"92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da\",\n" ++
        "        \"085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00\",\n" ++
        "    );\n" ++
        "    sk_wrap.public_key() == pk1 and sk_wrap.sign(b\"\") == sig1\n" ++
        "        and ed25519.verify(&pk1, b\"\", &sig1) == .Ok(())\n" ++
        "        and ed25519.public_key_from_seed(&seed2) == pk2\n" ++
        "        and ed25519.sign(&seed2, &[0x72_u8]) == sig2\n" ++
        "        and ed25519.verify(&pk2, &[0x72_u8], &sig2) == .Ok(())\n" ++
        "}\n\n" ++
        "/| Verifies RFC 8032 §7.1 Test 3 and Wycheproof valid `tcId: 3`.\n" ++
        "@inline(never)\n" ++
        "fn is_ed25519_rfc8032_3_and_wy3_ok() -> bool {\n" ++
        "    let seed3: [u8; 32] = hex32(\"c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7\");\n" ++
        "    let pk3: [u8; 32] = hex32(\"fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025\");\n" ++
        "    let sig3: [u8; 64] = hex64(\n" ++
        "        \"6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac\",\n" ++
        "        \"18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a\",\n" ++
        "    );\n" ++
        "    let wy_pk: [u8; 32] = hex32(\"7d4d0e7f6153a69b6242b522abbee685fda4420f8834b108c3bdae369ef549fa\");\n" ++
        "    let wy_tc3_sig: [u8; 64] = hex64(\n" ++
        "        \"7c38e026f29e14aabd059a0f2db8b0cd783040609a8be684db12f82a27774ab0\",\n" ++
        "        \"7a9155711ecfaf7f99f277bad0c6ae7e39d4eef676573336a5c51eb6f946b30d\",\n" ++
        "    );\n" ++
        "    ed25519.public_key_from_seed(&seed3) == pk3\n" ++
        "        and ed25519.sign(&seed3, &[0xAF_u8, 0x82_u8]) == sig3\n" ++
        "        and ed25519.verify(&pk3, &[0xAF_u8, 0x82_u8], &sig3) == .Ok(())\n" ++
        "        and ed25519.verify(&wy_pk, b\"Test\", &wy_tc3_sig) == .Ok(())\n" ++
        "}\n\n" ++
        "/| Verifies Wycheproof Ed25519 rejections (`S >= L`, `y >= p`, `-0`, 8-torsion, `tcId: 48` & `49`).\n" ++
        "@inline(never)\n" ++
        "fn is_ed25519_wycheproof_reject_ok() -> bool {\n" ++
        "    let pk1: [u8; 32] = hex32(\"d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a\");\n" ++
        "    let sig1: [u8; 64] = hex64(\n" ++
        "        \"e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155\",\n" ++
        "        \"5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b\",\n" ++
        "    );\n" ++
        "    let wy_pk: [u8; 32] = hex32(\"7d4d0e7f6153a69b6242b522abbee685fda4420f8834b108c3bdae369ef549fa\");\n" ++
        "    let sig_s_plus_l: [u8; 64] = hex64(\n" ++
        "        \"e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155\",\n" ++
        "        \"4c8c7872aa064e049dbb3013fbf29380d25bf5f0595bbe24655141438e7a101b\",\n" ++
        "    );\n" ++
        "    let wy_tc10_sig: [u8; 64] = [0_u8; 64];\n" ++
        "    let wy_tc48_sig: [u8; 64] = hex64(\n" ++
        "        \"657c1412402ab5ce03e2c3a7f0384d051b9cf3570f1207fc78c1bcc98c281c2b\",\n" ++
        "        \"7fd2ac7da14afffcceeb13f2a0d6b887941cb1a5eb57a52f3cb131a16cce7b0e\",\n" ++
        "    );\n" ++
        "    let wy_tc49_sig: [u8; 64] = hex64(\n" ++
        "        \"657c1492412ab5ce03e2c3a7f0384d051b9cf3570f1207fc78c1bcc98c281c2b\",\n" ++
        "        \"7373ba13ebbef99cd2a8ead55ce735c987d85a35320925a8e871702dc7c5c40d\",\n" ++
        "    );\n" ++
        "    var pk_y_ge_p: [u8; 32] = [0xFF_u8; 32];\n" ++
        "    pk_y_ge_p[0] = 0xED_u8;\n" ++
        "    pk_y_ge_p[31] = 0x7F_u8;\n" ++
        "    var pk_neg_zero: [u8; 32] = [0_u8; 32];\n" ++
        "    pk_neg_zero[0] = 0x01_u8;\n" ++
        "    pk_neg_zero[31] = 0x80_u8;\n" ++
        "    var pk_torsion_1: [u8; 32] = [0_u8; 32];\n" ++
        "    pk_torsion_1[0] = 0x01_u8;\n" ++
        "    var pk_torsion_2: [u8; 32] = [0xFF_u8; 32];\n" ++
        "    pk_torsion_2[0] = 0xEC_u8;\n" ++
        "    pk_torsion_2[31] = 0x7F_u8;\n" ++
        "    ed25519.verify(&pk1, b\"\", &sig_s_plus_l) == .Err(.InvalidSignature)\n" ++
        "        and ed25519.verify(&wy_pk, b\"?\", &wy_tc10_sig) == .Err(.InvalidSignature)\n" ++
        "        and ed25519.verify(&wy_pk, b\"123400\", &wy_tc48_sig) == .Err(.InvalidSignature)\n" ++
        "        and ed25519.verify(&wy_pk, b\"123400\", &wy_tc49_sig) == .Err(.InvalidSignature)\n" ++
        "        and ed25519.verify(&pk_y_ge_p, b\"pkg\", &sig1) == .Err(.InvalidPublicKey)\n" ++
        "        and ed25519.verify(&pk_neg_zero, b\"pkg\", &sig1) == .Err(.InvalidPublicKey)\n" ++
        "        and ed25519.verify(&pk_torsion_1, b\"pkg\", &sig1) == .Err(.InvalidPublicKey)\n" ++
        "        and ed25519.verify(&pk_torsion_2, b\"pkg\", &sig1) == .Err(.InvalidPublicKey)\n" ++
        "}\n\n" ++
        "/| Verifies RFC 7748 X25519 ECDH and Wycheproof low-order / all-zero shared secret rejection.\n" ++
        "@inline(never)\n" ++
        "fn is_x25519_kats_ok() -> bool {\n" ++
        "    let x_scalar: [u8; 32] = hex32(\"a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4\");\n" ++
        "    let x_peer: [u8; 32] = hex32(\"e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c\");\n" ++
        "    let x_exp: [u8; 32] = hex32(\"c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552\");\n" ++
        "    let x_sec = X25519Secret.from_bytes(x_scalar);\n" ++
        "    let low0: [u8; 32] = [0_u8; 32];\n" ++
        "    var low1: [u8; 32] = [0_u8; 32];\n" ++
        "    low1[0] = 1_u8;\n" ++
        "    let low2: [u8; 32] = hex32(\"e0eb7a7c3b41b8ae1656e3faf19fc46ada098deb9c32b1fd866205165f49b800\");\n" ++
        "    let low3: [u8; 32] = hex32(\"5f9c95bca3508c24b1d0b1559c83ef5b04445cc4581c8e86d8224eddd09f1157\");\n" ++
        "    x_sec.diffie_hellman(&x_peer) == .Ok(x_exp)\n" ++
        "        and x25519.diffie_hellman(&x_scalar, &low0) == .Err(.InvalidPublicKey)\n" ++
        "        and x25519.diffie_hellman(&x_scalar, &low1) == .Err(.InvalidPublicKey)\n" ++
        "        and x25519.diffie_hellman(&x_scalar, &low2) == .Err(.InvalidPublicKey)\n" ++
        "        and x25519.diffie_hellman(&x_scalar, &low3) == .Err(.InvalidPublicKey)\n" ++
        "}\n\n" ++
        "/| Verifies RFC 6979 §A.2.5 P-256 ECDSA-DER and P-256 ECDH + off-curve rejection.\n" ++
        "@inline(never)\n" ++
        "fn is_p256_kats_ok() -> bool {\n" ++
        "    var p256_pub: [u8; 65] = [0; 65];\n" ++
        "    _ = decode_hex_chunks(&[\n" ++
        "        \"0460fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29f\",\n" ++
        "        \"b67903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299\",\n" ++
        "    ], &mut p256_pub);\n" ++
        "    var p256_sig: [u8; 72] = [0; 72];\n" ++
        "    let p256_sig_len: usize = decode_hex_chunks(&[\n" ++
        "        \"3046022100efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0e\",\n" ++
        "        \"a84eaf3716022100f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff406\",\n" ++
        "        \"4dc4ab2f843acda8\",\n" ++
        "    ], &mut p256_sig);\n" ++
        "    let alice_p256 = P256Secret.from_bytes(\n" ++
        "        hex32(\"c9afa9d845ba75166b5c215767b1d6934e50c3db36e89b127b8a622b120f6721\"),\n" ++
        "    ) catch return false;\n" ++
        "    let bob_p256 = P256Secret.from_bytes(\n" ++
        "        hex32(\"202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f\"),\n" ++
        "    ) catch return false;\n" ++
        "    let alice_pub65: [u8; 65] = alice_p256.public_key() catch return false;\n" ++
        "    let bob_pub65: [u8; 65] = bob_p256.public_key() catch return false;\n" ++
        "    let shared_ab: [u8; 32] = alice_p256.diffie_hellman(&bob_pub65) catch return false;\n" ++
        "    let shared_ba: [u8; 32] = bob_p256.diffie_hellman(&alice_pub65) catch return false;\n" ++
        "    var off_curve65: [u8; 65] = alice_pub65;\n" ++
        "    off_curve65[64] ^= 0x01_u8;\n" ++
        "    let sample_h: [u8; 32] = sha256.hash(b\"sample\");\n" ++
        "    alice_pub65 == p256_pub and shared_ab == shared_ba\n" ++
        "        and alice_p256.diffie_hellman(&off_curve65) == .Err(.InvalidPublicKey)\n" ++
        "        and p256.verify_sha256_der(&p256_pub, b\"sample\", p256_sig[0..p256_sig_len]) == .Ok(())\n" ++
        "        and p256.verify_prehashed_der(&p256_pub, &sample_h, p256_sig[0..p256_sig_len]) == .Ok(())\n" ++
        "        and p256.verify_sha256_der(&p256_pub, b\"tamper\", p256_sig[0..p256_sig_len]) == .Err(.InvalidSignature)\n" ++
        "}\n\n" ++
        "/| Verifies RFC 6979 §A.2.6 P-384 ECDSA-DER.\n" ++
        "@inline(never)\n" ++
        "fn is_p384_kats_ok() -> bool {\n" ++
        "    var p384_pub: [u8; 97] = [0; 97];\n" ++
        "    _ = decode_hex_chunks(&[\n" ++
        "        \"04ec3a4e415b4e19a4568618029f427fa5da9a8bc4ae92e02e06aae5286b300c\",\n" ++
        "        \"64def8f0ea9055866064a254515480bc138015d9b72d7d57244ea8ef9ac0c621\",\n" ++
        "        \"896708a59367f9dfb9f54ca84b3f1c9db1288b231c3ae0d4fe7344fd2533264720\",\n" ++
        "    ], &mut p384_pub);\n" ++
        "    var p384_sig: [u8; 104] = [0; 104];\n" ++
        "    let p384_sig_len: usize = decode_hex_chunks(&[\n" ++
        "        \"306602310094edbb92a5ecb8aad4736e56c691916b3f88140666ce9fa73d64c4\",\n" ++
        "        \"ea95ad133c81a648152e44acf96e36dd1e80fabe4602310099ef4aeb15f178ce\",\n" ++
        "        \"a1fe40db2603138f130e740a19624526203b6351d0a3a94fa329c145786e679e\",\n" ++
        "        \"7b82c71a38628ac8\",\n" ++
        "    ], &mut p384_sig);\n" ++
        "    tls_sig.verify_ecdsa_p384_sha384_der(&p384_pub, b\"sample\", p384_sig[0..p384_sig_len]) == .Ok(())\n" ++
        "        and tls_sig.verify_ecdsa_p384_sha384_der(&p384_pub, b\"tamper\", p384_sig[0..p384_sig_len])\n" ++
        "            == .Err(.InvalidSignature)\n" ++
        "}\n\n" ++
        "/| Verifies 2048-bit RSA-PSS (SHA-256/384) and CA-only RSA-PKCS#1v1.5 (SHA-256/384).\n" ++
        "@inline(never)\n" ++
        "fn is_rsa2048_kats_ok() -> bool {\n" ++
        "    var rsa_n: [u8; 256] = [0; 256];\n" ++
        "    _ = decode_hex_chunks(&[\n" ++
        "        \"be213fa293b04e88fbf371f3190df454f4a1e521c4b7203911f7e2584c0faac3\",\n" ++
        "        \"d02ed13c01b1854e4878557d7757176601764e8680f17a6e896ffd90b44ee084\",\n" ++
        "        \"784538b21f3b7d6adc5a3567eb41df814dc78f057e64d936257e7fd087c671e0\",\n" ++
        "        \"671312f69bdecdabbb73cd9e5ba873c5cd7b6549cce792c853ec5f529a3bc542\",\n" ++
        "        \"12bf376386c8a65aeb653a03d864c5be7f15515c07372cc7628a114f56ae5390\",\n" ++
        "        \"27347724e1cff8ba9819ddfcc7daf1be5ed04e0e3e48d63a754e8ca52ddb4393\",\n" ++
        "        \"a2b9d4f3aad469c981fc3649150c3a0d3ab954eeb531895f1eeabdabf76c8a6b\",\n" ++
        "        \"327b50db5b45d1643d0924bd5e95adaf8af98491c78fb11390930247e70d760b\",\n" ++
        "    ], &mut rsa_n);\n" ++
        "    let rsa_e: [u8; 3] = [0x01_u8, 0x00_u8, 0x01_u8];\n" ++
        "    let rsa_msg: &[u8] = b\"CoreX STD-03 TLS 1.3 Signature KAT\";\n" ++
        "    var sig_pss256: [u8; 256] = [0; 256];\n" ++
        "    _ = decode_hex_chunks(&[\n" ++
        "        \"4c4b89fb49b07fbced7517fde51fae9e458e1aca0b01f736cfad56c292cf54d6\",\n" ++
        "        \"4c300a4d430e4e75eb319d27d27d3de6320e65e60ed96b0b428944ebe9da7764\",\n" ++
        "        \"5e925a55bf912b0b5f1de3844b99b89596d7eec0e1a16d7c667dbc650b9d0a21\",\n" ++
        "        \"ca48e9cdf4865d2a1f9fdcbb1fcabdae3a4540c90c478e648e14ccafd14abf39\",\n" ++
        "        \"6933e0fa2077935124e208774b9c1b450474fe690547aea212cde4843ad08628\",\n" ++
        "        \"52636c19ffec48fc1197fa97a69fb548f7c1e443bca8ecf1205c2827bb79fce4\",\n" ++
        "        \"dae18a2fb4a19ae39b978fb992f0e9934ce6e0bb44e6318be0a21387511a642a\",\n" ++
        "        \"1624f7acfdcb27cc0f1fd37ed51f280846acb38f16787c02fad399972c4ee4e3\",\n" ++
        "    ], &mut sig_pss256);\n" ++
        "    var sig_pss384: [u8; 256] = [0; 256];\n" ++
        "    _ = decode_hex_chunks(&[\n" ++
        "        \"181b2db55bcb3a9b3781c3f27cd326de45f2a5be002e60f4e082a39970ffa4f3\",\n" ++
        "        \"a12a9a84760f5d44b2347d9b0d628aebd790e0c9346116720754bcf061fad9d5\",\n" ++
        "        \"8cbca59a5741ff4af33a44fb6b2c38576c394e1b1d7905c004659cc6288e105a\",\n" ++
        "        \"4154470fa5f61b7e106b2a3f6a31e92579873f088af91944d8e8f0d735fb27fd\",\n" ++
        "        \"59dd9d752e113ffc528fbad672785928ab4b2a8209d60aa59c91db4ab4199c5d\",\n" ++
        "        \"6c5b2e2b19791c56af26d89ce92d699469dc67febf267a385fa98887c3658285\",\n" ++
        "        \"43d8a54dc244cc2e40d84cefef5237d5a4e4591106efeb5a0c016ac5dabf8447\",\n" ++
        "        \"a78d664ba01c7b4679e2524bae34f4298014a24cc650d37be3ff263014054d6d\",\n" ++
        "    ], &mut sig_pss384);\n" ++
        "    var sig_pk256: [u8; 256] = [0; 256];\n" ++
        "    _ = decode_hex_chunks(&[\n" ++
        "        \"a35f7452e3e8b3a98abb781ffac98797859a41416c424b59045cfc91a03ac0b9\",\n" ++
        "        \"c3f1ad464b17ba13c1b652721de243b17a9ae339f2b43d1da8fa7ba6764eacdd\",\n" ++
        "        \"2046ef497ae2a8d6feb62ab4b644b54a06a93584333976d7390c3e037a1ed024\",\n" ++
        "        \"6630dc4b644919a7194e15d6793ac15b36e47735e07728efda7eed1878ae8852\",\n" ++
        "        \"acd6f77e310c0cfc14cd03a7f9ec199b4c8386600b48a2ec784b2742f1cf6650\",\n" ++
        "        \"44b02c691706eccb0e9152ddce50696b1498ef9a5df50c89a9589e39fd3ef50e\",\n" ++
        "        \"5e89ee950f85913fb2a1d0af87201485eed3463319182eca6ebe4df0df226307\",\n" ++
        "        \"abd01c957009b6f5cb08c82c6d2f57077d4bd0aec1e8770115010cb745bea93d\",\n" ++
        "    ], &mut sig_pk256);\n" ++
        "    var sig_pk384: [u8; 256] = [0; 256];\n" ++
        "    _ = decode_hex_chunks(&[\n" ++
        "        \"518b18d6a87e52eaf9f8aa1696b15a4bfb7a5dced0b528271eb44b44934e1b25\",\n" ++
        "        \"912e3531d0f05626dcf86cbcafcae2952d92b6fa83a990836f936fc59a3ddf33\",\n" ++
        "        \"64b645306a4d36ccf01f6e4ea22840a2be34192e5679f172a6e9c6724e04b669\",\n" ++
        "        \"3be912746cf7468aca2f4eda90bd98560dc13e2592eebd97fa1cef8220bcb062\",\n" ++
        "        \"d88625dda834f6f17a9ee40ca31397f23faa897d924e77fae90e2c0f6e8b4094\",\n" ++
        "        \"b4b3376318c6078074e681a1eebd1c6ee265f1ea0ec6c7cea242ce7273b52e4b\",\n" ++
        "        \"c78b9a37012b5e35f9702f027becdc348bbfb4af1907075999fb31ccb0236090\",\n" ++
        "        \"2af6cf25e9131b58155edcbc34d450e3c1eaa95ed39d9210ac5af35eaf188143\",\n" ++
        "    ], &mut sig_pk384);\n" ++
        "    tls_sig.verify_rsa_pss_sha256(&rsa_n, &rsa_e, rsa_msg, &sig_pss256) == .Ok(())\n" ++
        "        and tls_sig.verify_rsa_pss_sha256(&rsa_n, &rsa_e, b\"bad\", &sig_pss256) == .Err(.InvalidSignature)\n" ++
        "        and tls_sig.verify_rsa_pss_sha384(&rsa_n, &rsa_e, rsa_msg, &sig_pss384) == .Ok(())\n" ++
        "        and tls_sig.verify_rsa_pkcs1_v15_sha256_ca_only(&rsa_n, &rsa_e, rsa_msg, &sig_pk256) == .Ok(())\n" ++
        "        and tls_sig.verify_rsa_pkcs1_v15_sha384_ca_only(&rsa_n, &rsa_e, rsa_msg, &sig_pk384) == .Ok(())\n" ++
        "        and tls_sig.verify_rsa_pkcs1_v15_sha256_ca_only(&rsa_n, &rsa_e, rsa_msg, &sig_pss256)\n" ++
        "            == .Err(.InvalidSignature)\n" ++
        "}\n\n" ++
        "/| Verifies RFC 8439 ChaCha20-Poly1305 and NIST SP 800-38D AES-128-GCM (+ tag tamper invariance).\n" ++
        "@inline(never)\n" ++
        "fn is_aead_kats_ok() -> bool {\n" ++
        "    let cc_key: [u8; 32] = hex32(\"808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f\");\n" ++
        "    var cc_nonce: [u8; 12] = [0; 12];\n" ++
        "    _ = decode_hex_buf(\"070000004041424344454647\", &mut cc_nonce);\n" ++
        "    var cc_aad: [u8; 12] = [0; 12];\n" ++
        "    _ = decode_hex_buf(\"50515253c0c1c2c3c4c5c6c7\", &mut cc_aad);\n" ++
        "    let sun_pt: &[u8; 114] =\n" ++
        "        b\"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.\";\n" ++
        "    var cc_buf: [u8; 114] = sun_pt.*;\n" ++
        "    let cc_tag: [u8; 16] = chacha20_poly1305.seal_in_place(&cc_key, &cc_nonce, &cc_aad, &mut cc_buf);\n" ++
        "    var exp_cc_tag: [u8; 16] = [0; 16];\n" ++
        "    _ = decode_hex_buf(\"1ae10b594f09e26a7e902ecbd0600691\", &mut exp_cc_tag);\n" ++
        "    let saved_cc_ct: [u8; 114] = cc_buf;\n" ++
        "    var bad_cc_tag: [u8; 16] = cc_tag;\n" ++
        "    bad_cc_tag[0] ^= 0x80_u8;\n" ++
        "    let cc_tamper_err = chacha20_poly1305.open_in_place(&cc_key, &cc_nonce, &cc_aad, &mut cc_buf, &bad_cc_tag);\n" ++
        "    let cc_untouched: bool = cc_buf == saved_cc_ct;\n" ++
        "    let cc_open_ok = chacha20_poly1305.open_in_place(&cc_key, &cc_nonce, &cc_aad, &mut cc_buf, &cc_tag);\n\n" ++
        "    let gcm_z16: [u8; 16] = [0; 16];\n" ++
        "    let gcm_z12: [u8; 12] = [0; 12];\n" ++
        "    var tc2_buf: [u8; 16] = [0; 16];\n" ++
        "    let tc2_tag: [u8; 16] = aes128_gcm.seal_in_place(&gcm_z16, &gcm_z12, &[], &mut tc2_buf);\n" ++
        "    var exp_tc2_ct: [u8; 16] = [0; 16];\n" ++
        "    var exp_tc2_tag: [u8; 16] = [0; 16];\n" ++
        "    _ = decode_hex_buf(\"0388dace60b6a392f328c2b971b2fe78\", &mut exp_tc2_ct);\n" ++
        "    _ = decode_hex_buf(\"ab6e47d42cec13bdf53a67b21257bddf\", &mut exp_tc2_tag);\n\n" ++
        "    var tc4_key: [u8; 16] = [0; 16];\n" ++
        "    var tc4_iv: [u8; 12] = [0; 12];\n" ++
        "    var tc4_aad: [u8; 20] = [0; 20];\n" ++
        "    var tc4_pt: [u8; 60] = [0; 60];\n" ++
        "    var exp_tc4_tag: [u8; 16] = [0; 16];\n" ++
        "    _ = decode_hex_buf(\"feffe9928665731c6d6a8f9467308308\", &mut tc4_key);\n" ++
        "    _ = decode_hex_buf(\"cafebabefacedbaddecaf888\", &mut tc4_iv);\n" ++
        "    _ = decode_hex_buf(\"feedfacedeadbeeffeedfacedeadbeefabaddad2\", &mut tc4_aad);\n" ++
        "    _ = decode_hex_chunks(&[\n" ++
        "        \"d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72\",\n" ++
        "        \"1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39\",\n" ++
        "    ], &mut tc4_pt);\n" ++
        "    _ = decode_hex_buf(\"5bc94fbc3221a5db94fae95ae7121a47\", &mut exp_tc4_tag);\n" ++
        "    var tc4_buf: [u8; 60] = tc4_pt;\n" ++
        "    let tc4_tag: [u8; 16] = aes128_gcm.seal_in_place(&tc4_key, &tc4_iv, &tc4_aad, &mut tc4_buf);\n" ++
        "    let saved_tc4_ct: [u8; 60] = tc4_buf;\n" ++
        "    var bad_tc4_tag: [u8; 16] = tc4_tag;\n" ++
        "    bad_tc4_tag[15] ^= 0x01_u8;\n" ++
        "    let gcm_tamper_err = aes128_gcm.open_in_place(&tc4_key, &tc4_iv, &tc4_aad, &mut tc4_buf, &bad_tc4_tag);\n" ++
        "    let gcm_untouched: bool = tc4_buf == saved_tc4_ct;\n" ++
        "    let gcm_open_ok = aes128_gcm.open_in_place(&tc4_key, &tc4_iv, &tc4_aad, &mut tc4_buf, &tc4_tag);\n" ++
        "    cc_tag == exp_cc_tag and cc_tamper_err == .Err(.AuthenticationFailed) and cc_untouched\n" ++
        "        and cc_open_ok == .Ok(()) and cc_buf == sun_pt.*\n" ++
        "        and tc2_buf == exp_tc2_ct and tc2_tag == exp_tc2_tag\n" ++
        "        and tc4_tag == exp_tc4_tag and gcm_tamper_err == .Err(.AuthenticationFailed) and gcm_untouched\n" ++
        "        and gcm_open_ok == .Ok(()) and tc4_buf == tc4_pt\n" ++
        "}\n\n" ++
        "// ------------------------------------- PUBLIC API --------------------------------------\n\n" ++
        "/| Runs all Gate 1A asymmetric, Wycheproof, RSA-2048, and AEAD KAT checks.\n" ++
        "pub fn run_gate1a_asym_and_aead() -> i32 {\n" ++
        "    var score = 0;\n" ++
        "    if is_ed25519_rfc8032_1_2_ok()\n" ++
        "        and is_ed25519_rfc8032_3_and_wy3_ok()\n" ++
        "        and is_ed25519_wycheproof_reject_ok()\n" ++
        "    {\n" ++
        "        score += 1;\n" ++
        "    }\n" ++
        "    if is_x25519_kats_ok() {\n" ++
        "        score += 2;\n" ++
        "    }\n" ++
        "    if is_p256_kats_ok() and is_p384_kats_ok() {\n" ++
        "        score += 4;\n" ++
        "    }\n" ++
        "    if is_rsa2048_kats_ok() {\n" ++
        "        score += 8;\n" ++
        "    }\n" ++
        "    if is_aead_kats_ok() {\n" ++
        "        score += 16;\n" ++
        "    }\n" ++
        "    score\n" ++
        "}\n";

    const gate1a_app_src =
        "pub fn main() -> i32 {\n" ++
        "    cx.__std03_probe.run_gate1a_asym_and_aead()\n" ++
        "}\n";

    try verifyFourTierDevAndRelease(
        allocator,
        io,
        "gate1a_ed25519_x25519_p256_p384_rsa_aead",
        gate1a_app_src,
        gate1a_probe_src,
        31,
    );
}

// ----------------- Gate 1B: Sync & SimReactor -----------------

test "test_phase11_std03_gate1b_sync_async_sim_reactor_virtual_clock_and_reaper" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const gate1b_src =
        "use cx.atomic.AtomicU32;\n" ++
        "use cx.async.{\n" ++
        "    CancelSource,\n" ++
        "    Channel,\n" ++
        "    CompletionReaper,\n" ++
        "    InFlightOpSlot,\n" ++
        "    Mutex as AsyncMutex,\n" ++
        "    Notify,\n" ++
        "    ReaperAction,\n" ++
        "    SIM_OP_READ,\n" ++
        "    SIM_OP_WRITE,\n" ++
        "    Semaphore,\n" ++
        "    SimReactor,\n" ++
        "    Waker,\n" ++
        "    block_on,\n" ++
        "    bounded_worker_count,\n" ++
        "    sleep as async_sleep,\n" ++
        "    task_group,\n" ++
        "    with_sim_reactor,\n" ++
        "    with_timeout,\n" ++
        "    yield_now,\n" ++
        "};\n" ++
        "use cx.crypto.csprng;\n" ++
        "use cx.sync.{\n" ++
        "    Condvar,\n" ++
        "    Mutex as SyncMutex,\n" ++
        "    Once,\n" ++
        "    RwLock,\n" ++
        "    WaitGroup,\n" ++
        "    hardware_concurrency,\n" ++
        "    spin_loop_hint,\n" ++
        "};\n" ++
        "use cx.time.{Duration, Instant};\n\n" ++
        "struct ReplayOutcome {\n" ++
        "    schedule_digest: u64,\n" ++
        "    rng_bytes: [u8; 16],\n" ++
        "    virt_elapsed_ns: u64,\n" ++
        "}\n\n" ++
        "fn run_seeded_sim_session(seed: u64) -> ReplayOutcome {\n" ++
        "    var perm_sim = SimReactor.new(seed);\n" ++
        "    var order_ids: [u32; 6] = [10, 20, 30, 40, 50, 60];\n" ++
        "    perm_sim.permute_ready_order(&mut order_ids);\n" ++
        "    let (grp_sum, out_rng, delta_ns) = with_sim_reactor(seed, || -> (u64, [u8; 16], u64) {\n" ++
        "        let virt_t0 = Instant.now();\n" ++
        "        var rng_buf: [u8; 16] = [0; 16];\n" ++
        "        csprng.fill(&mut rng_buf) catch {};\n" ++
        "        let computed: u64 = block_on(task_group(|grp| {\n" ++
        "            let id0: u32 = order_ids[0];\n" ++
        "            let id1: u32 = order_ids[1];\n" ++
        "            let id2: u32 = order_ids[2];\n" ++
        "            let h0 = grp.spawn(own async {\n" ++
        "                async_sleep(Duration.from_secs(1_200_u64)).await;\n" ++
        "                id0 as u64\n" ++
        "            });\n" ++
        "            let h1 = grp.spawn(own async {\n" ++
        "                async_sleep(Duration.from_secs(2_400_u64)).await;\n" ++
        "                id1 as u64\n" ++
        "            });\n" ++
        "            let h2 = grp.spawn(own async {\n" ++
        "                async_sleep(Duration.from_secs(3_600_u64)).await;\n" ++
        "                id2 as u64\n" ++
        "            });\n" ++
        "            let r0 = h0.join().await;\n" ++
        "            let r1 = h1.join().await;\n" ++
        "            let r2 = h2.join().await;\n" ++
        "            (r0 *% 131_u64) +% (r1 *% 17_u64) +% r2\n" ++
        "        }));\n" ++
        "        let elapsed_ns: u64 = Instant.now().duration_since(virt_t0).as_nanos();\n" ++
        "        (computed, rng_buf, elapsed_ns)\n" ++
        "    });\n" ++
        "    var trace_acc = (0xCBF2_9CE4_8422_2325_u64 ^ grp_sum) *% 0x1000_0000_01B3_u64;\n" ++
        "    var k: usize = 0;\n" ++
        "    while k < 6_usize {\n" ++
        "        trace_acc = (trace_acc ^ (order_ids[k] as u64)) *% 0x1000_0000_01B3_u64;\n" ++
        "        k += 1_usize;\n" ++
        "    }\n" ++
        "    ReplayOutcome {\n" ++
        "        schedule_digest: trace_acc,\n" ++
        "        rng_bytes: out_rng,\n" ++
        "        virt_elapsed_ns: delta_ns,\n" ++
        "    }\n" ++
        "}\n\n" ++
        "pub fn main() -> i32 {\n" ++
        "    var score = 0;\n\n" ++
        "    // [1] `cx.sync` primitives (`Mutex`, `RwLock`, `Condvar`, `Once`, `WaitGroup`) + `--sim` routing:\n" ++
        "    spin_loop_hint();\n" ++
        "    let sync_ok: bool = with_sim_reactor(0x51A0_2026_u64, || -> bool {\n" ++
        "        let mtx = SyncMutex.new();\n" ++
        "        if not mtx.try_lock() { return false; }\n" ++
        "        if mtx.try_lock() { return false; }\n" ++
        "        mtx.unlock();\n" ++
        "        var guard_acc: i32 = 10;\n" ++
        "        let doubled: i32 = mtx.with_lock(|| -> i32 {\n" ++
        "            guard_acc += 11;\n" ++
        "            guard_acc * 2\n" ++
        "        });\n" ++
        "        let rw = RwLock.new();\n" ++
        "        if not rw.try_read_lock() { return false; }\n" ++
        "        if not rw.try_read_lock() { return false; }\n" ++
        "        if rw.try_write_lock() { return false; }\n" ++
        "        rw.read_unlock();\n" ++
        "        rw.read_unlock();\n" ++
        "        let wr_val: i32 = rw.with_write(|| -> i32 {\n" ++
        "            if rw.try_read_lock() { return -1; }\n" ++
        "            77\n" ++
        "        });\n" ++
        "        let rd_val: i32 = rw.with_read(|| -> i32 { 33 });\n" ++
        "        let cond = Condvar.new();\n" ++
        "        mtx.lock();\n" ++
        "        let timed_res: bool = cond.wait_timeout(&mtx, Duration.from_millis(250_u64));\n" ++
        "        mtx.unlock();\n" ++
        "        cond.notify_one();\n" ++
        "        cond.notify_all();\n" ++
        "        let once_gate = Once.new();\n" ++
        "        let once_cnt = AtomicU32.new(0_u32);\n" ++
        "        let once_cnt_ref: &AtomicU32 = &once_cnt;\n" ++
        "        once_gate.call_once(|| { _ = once_cnt_ref.fetch_add(1_u32, order: .SeqCst); });\n" ++
        "        once_gate.call_once(|| { _ = once_cnt_ref.fetch_add(99_u32, order: .SeqCst); });\n" ++
        "        let wg = WaitGroup.new();\n" ++
        "        wg.add(2_u32);\n" ++
        "        wg.done();\n" ++
        "        wg.done();\n" ++
        "        wg.wait();\n" ++
        "        wg.add(3_u32);\n" ++
        "        wg.done();\n" ++
        "        wg.done();\n" ++
        "        wg.done();\n" ++
        "        wg.wait();\n" ++
        "        doubled == 42 and wr_val == 77 and rd_val == 33 and not timed_res\n" ++
        "            and once_gate.is_completed() and once_cnt.load(order: .SeqCst) == 1_u32\n" ++
        "            and hardware_concurrency() >= 1_u32 and bounded_worker_count() >= 1_u32\n" ++
        "    });\n" ++
        "    let host_wg = WaitGroup.new();\n" ++
        "    let host_wg_ref: &WaitGroup = &host_wg;\n" ++
        "    let wg_b1: i32 = block_on(task_group(|grp| {\n" ++
        "        host_wg_ref.add(2_u32);\n" ++
        "        let w1 = grp.spawn(own async { host_wg_ref.done(); 10_i32 });\n" ++
        "        let w2 = grp.spawn(own async { host_wg_ref.done(); 15_i32 });\n" ++
        "        let s1 = w1.join().await + w2.join().await;\n" ++
        "        host_wg_ref.wait();\n" ++
        "        s1\n" ++
        "    }));\n" ++
        "    let wg_b2: i32 = block_on(task_group(|grp| {\n" ++
        "        host_wg_ref.add(2_u32);\n" ++
        "        let w1 = grp.spawn(own async { host_wg_ref.done(); 20_i32 });\n" ++
        "        let w2 = grp.spawn(own async { host_wg_ref.done(); 22_i32 });\n" ++
        "        let s2 = w1.join().await + w2.join().await;\n" ++
        "        host_wg_ref.wait();\n" ++
        "        s2\n" ++
        "    }));\n" ++
        "    if sync_ok and wg_b1 == 25 and wg_b2 == 42 {\n" ++
        "        score += 1;\n" ++
        "    }\n\n" ++
        "    // [2] `SimReactor` `1h` (`3,600 s`) virtual sleep in `< 50 ms` wall time + PRNG replay + `csprng`:\n" ++
        "    let host_wall_t0 = Instant.now();\n" ++
        "    let virt_1h_ns: u64 = with_sim_reactor(0xCAFE_BEEF_1234_u64, || -> u64 {\n" ++
        "        let virt_start = Instant.now();\n" ++
        "        block_on(async_sleep(Duration.from_secs(3_600_u64)));\n" ++
        "        Instant.now().duration_since(virt_start).as_nanos()\n" ++
        "    });\n" ++
        "    let host_wall_ms: u64 = host_wall_t0.elapsed().as_millis();\n" ++
        "    let run_a: ReplayOutcome = run_seeded_sim_session(0xD15EA5E_7788_99AA_u64);\n" ++
        "    let run_b: ReplayOutcome = run_seeded_sim_session(0xD15EA5E_7788_99AA_u64);\n" ++
        "    let run_c: ReplayOutcome = run_seeded_sim_session(0x0000_0000_0000_0001_u64);\n" ++
        "    if virt_1h_ns == 3_600_000_000_000_u64 and host_wall_ms < 50_u64\n" ++
        "        and run_a.virt_elapsed_ns == 3_600_000_000_000_u64\n" ++
        "        and run_a.schedule_digest == run_b.schedule_digest\n" ++
        "        and run_a.rng_bytes == run_b.rng_bytes\n" ++
        "        and run_a.rng_bytes != run_c.rng_bytes\n" ++
        "    {\n" ++
        "        score += 2;\n" ++
        "    }\n\n" ++
        "    // [3] `CompletionReaper` (`64 B` `InFlightOpSlot` + `Fix-08B` quarantine refusing premature reuse):\n" ++
        "    var reaper = CompletionReaper.with_capacity(1_u32);\n" ++
        "    let (slot0, gen0) = reaper.submit(SIM_OP_READ, 7, 0x4000_usize, 1_024_u32, Waker.noop())\n" ++
        "        orelse return 221;\n" ++
        "    let in_flight_ok: bool = reaper.in_flight_count() == 1_u32 and reaper.has_unreaped_ops();\n" ++
        "    let q_act: ReaperAction = reaper.cancel_or_quarantine(slot0, gen0);\n" ++
        "    let was_quarantined: bool = reaper.quarantined_count() == 1_u32;\n" ++
        "    // `with_capacity(1)` has its sole slot in `CanceledQuarantined`, so `submit` MUST refuse reuse:\n" ++
        "    let premature_reuse_refused: bool = reaper.submit(\n" ++
        "        SIM_OP_WRITE, 7, 0x5000_usize, 64_u32, Waker.noop(),\n" ++
        "    ) == .None;\n" ++
        "    let premature_reap_refused: bool = reaper.reap(slot0, gen0) == .None;\n" ++
        "    let stale_gen_rejected: bool = not reaper.complete_from_kernel(slot0, gen0 +% 1_u32, 64_i64);\n" ++
        "    let cqe_retired: bool = reaper.complete_from_kernel(slot0, gen0, 1_024_i64);\n" ++
        "    let post_cqe_idle: bool = reaper.quarantined_count() == 0_u32 and not reaper.has_unreaped_ops();\n" ++
        "    let (slot1, gen1) = reaper.submit(SIM_OP_WRITE, 8, 0x6000_usize, 128_u32, Waker.noop())\n" ++
        "        orelse return 222;\n" ++
        "    let gen_bumped: bool = slot1 == slot0 and gen1 > gen0;\n" ++
        "    let normal_done: bool = reaper.complete_from_kernel(slot1, gen1, 128_i64)\n" ++
        "        and reaper.reap(slot1, gen1) == .Some(128_i64)\n" ++
        "        and not reaper.has_unreaped_ops();\n" ++
        "    if @size_of[InFlightOpSlot]() == 64_usize and in_flight_ok and q_act == .Quarantined\n" ++
        "        and was_quarantined and premature_reuse_refused and premature_reap_refused\n" ++
        "        and stale_gen_rejected and cqe_retired and post_cqe_idle and gen_bumped and normal_done\n" ++
        "    {\n" ++
        "        score += 4;\n" ++
        "    }\n\n" ++
        "    // [4] Zero-heap intrusive `cx.async.{Channel, Mutex, Semaphore, Notify}` + rendezvous & cancel:\n" ++
        "    let async_ok: bool = with_sim_reactor(0xABCD_EF01_u64, || -> bool {\n" ++
        "        block_on(async {\n" ++
        "            let bounded_ch = Channel[i32].with_capacity(2_usize);\n" ++
        "            if bounded_ch.try_send(11) != .Ok(()) { return false; }\n" ++
        "            if bounded_ch.try_send(22) != .Ok(()) { return false; }\n" ++
        "            if bounded_ch.try_send(33) != .Err(.Full(33)) { return false; }\n" ++
        "            if bounded_ch.try_recv() != .Ok(11) { return false; }\n" ++
        "            if bounded_ch.recv().await != .Ok(22) { return false; }\n\n" ++
        "            // Rendezvous (`cap == 0`) direct stack-to-stack handoff + cancellation returning `T`:\n" ++
        "            let rdv = Channel[i32].with_capacity(0_usize);\n" ++
        "            let rdv_ref: &Channel[i32] = &rdv;\n" ++
        "            let handoff_val: i32 = task_group(|grp| {\n" ++
        "                let tx_h = grp.spawn(own async {\n" ++
        "                    if rdv_ref.send(91).await == .Ok(()) => 1_i32 else 0_i32\n" ++
        "                });\n" ++
        "                let rx_h = grp.spawn(own async {\n" ++
        "                    yield_now().await;\n" ++
        "                    rdv_ref.recv().await catch -1_i32\n" ++
        "                });\n" ++
        "                let tx_ok = tx_h.join().await;\n" ++
        "                let rx_got = rx_h.join().await;\n" ++
        "                if tx_ok == 1_i32 => rx_got else -1_i32\n" ++
        "            }).await;\n\n" ++
        "            let csrc = CancelSource.new();\n" ++
        "            let ctok = csrc.as_token();\n" ++
        "            csrc.cancel();\n" ++
        "            let cancel_ret: i32 = with context.cancel_token = ctok {\n" ++
        "                match rdv.send(555).await {\n" ++
        "                    .Err(.Canceled(item)) => item,\n" ++
        "                    _ => 0,\n" ++
        "                }\n" ++
        "            };\n" ++
        "            rdv.close();\n\n" ++
        "            // Red-Team C-05: aborted/canceled `recv` unlinks cleanly and retains FIFO ring head (`0` lost):\n" ++
        "            let fifo_ch = Channel[i32].with_capacity(2_usize);\n" ++
        "            let abort_rx = with_timeout(Duration.from_millis(5_u64), fifo_ch.recv()).await;\n" ++
        "            if abort_rx != .Err(.Elapsed) { return false; }\n" ++
        "            if fifo_ch.try_send(101) != .Ok(()) { return false; }\n" ++
        "            if fifo_ch.try_send(202) != .Ok(()) { return false; }\n" ++
        "            let cancel_rx = with context.cancel_token = ctok {\n" ++
        "                fifo_ch.recv().await\n" ++
        "            };\n" ++
        "            let fifo_preserved: bool = cancel_rx == .Err(.Canceled)\n" ++
        "                and fifo_ch.len() == 2_usize\n" ++
        "                and fifo_ch.try_recv() == .Ok(101)\n" ++
        "                and fifo_ch.try_recv() == .Ok(202)\n" ++
        "                and fifo_ch.is_empty();\n\n" ++
        "            let amtx = AsyncMutex.new();\n" ++
        "            let mtx_res: i32? = amtx.with_lock(|| -> i32 { 19 }).await;\n" ++
        "            let sem = Semaphore.new(1_u32);\n" ++
        "            if not sem.acquire().await { return false; }\n" ++
        "            if sem.try_acquire() { return false; }\n" ++
        "            sem.release(1_u32);\n" ++
        "            let note = Notify.new();\n" ++
        "            note.notify_one();\n" ++
        "            let note_ok: bool = note.notified().await;\n" ++
        "            let to_res = with_timeout(\n" ++
        "                Duration.from_millis(5_u64),\n" ++
        "                async_sleep(Duration.from_secs(10_u64)),\n" ++
        "            ).await;\n" ++
        "            handoff_val == 91 and cancel_ret == 555 and fifo_preserved and mtx_res == .Some(19)\n" ++
        "                and sem.available_permits() == 1_u32 and note_ok and to_res == .Err(.Elapsed)\n" ++
        "        })\n" ++
        "    });\n" ++
        "    if async_ok {\n" ++
        "        score += 8;\n" ++
        "    }\n\n" ++
        "    score\n" ++
        "}\n";

    try verifyFourTierDevAndRelease(
        allocator,
        io,
        "gate1b_sync_async_sim_reaper",
        gate1b_src,
        null,
        15,
    );
}

// --------------- Gate 1C: Net, X.509 & HTTP/1.1 ---------------

test "test_phase11_std03_gate1c_net_addrs_dns_h06_and_http_span16_chunked" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const gate1c_net_http_probe_src =
        "/# Phase 11.2b Gate 1C Network Addresses, DNS `H-06` & HTTP/1.1 Parser Probe\n" ++
        "/#\n" ++
        "/# Exercises `cx.net` address/DNS parsers, `cx.http` `Span16`/chunked/URL rules, and `.struct_pat` drop.\n\n" ++
        "use cx.col.Vec;\n" ++
        "use cx.http.{\n" ++
        "    ChunkDecoder,\n" ++
        "    ParsedUrl,\n" ++
        "    ResponseHead,\n" ++
        "    decode_chunked_step,\n" ++
        "    is_same_origin,\n" ++
        "    is_sensitive_redirect_header,\n" ++
        "    parse_response_head,\n" ++
        "    parse_url,\n" ++
        "    resolve_redirect_url,\n" ++
        "};\n" ++
        "use cx.mem.Span16;\n" ++
        "use cx.net.{\n" ++
        "    Ipv4Addr,\n" ++
        "    Ipv6Addr,\n" ++
        "    SocketAddr,\n" ++
        "    __std03_decode_dns_wire_name,\n" ++
        "};\n" ++
        "use cx.str.String;\n\n" ++
        "// ---------------------------------------- TYPES ----------------------------------------\n\n" ++
        "/| Regression fixture verifying renamed `.struct_pat` field bindings (`field: _alias`) drop `Vec[u8]`.\n" ++
        "@linear\n" ++
        "struct LinearHeadFrame {\n" ++
        "    code: u16,\n" ++
        "    raw_buf: Vec[u8],\n" ++
        "    extra_buf: Vec[u8],\n" ++
        "}\n\n" ++
        "// -------------------------------------- INTERNALS --------------------------------------\n\n" ++
        "/| Regression check for renamed `.struct_pat` field destructuring of `AutoDrop` `Vec[u8]` members.\n" ++
        "fn unpack_linear_head_frame(frame: own LinearHeadFrame, /) -> u16 {\n" ++
        "    let LinearHeadFrame {\n" ++
        "        code,\n" ++
        "        raw_buf: _unused_raw,\n" ++
        "        extra_buf: used_extra,\n" ++
        "    } = frame;\n" ++
        "    code +% (used_extra.len() as u16)\n" ++
        "}\n\n" ++
        "// ------------------------------------- PUBLIC API --------------------------------------\n\n" ++
        "/| Runs all Gate 1C address, DNS `H-06`, HTTP/1.1 `Span16`, chunked, and URL checks.\n" ++
        "pub fn run_gate1c_net_and_http() -> i32 {\n" ++
        "    var score = 0;\n\n" ++
        "    // [1] `Ipv4Addr`, `Ipv6Addr`, `SocketAddr`, & DNS `H-06` pointer loop / forward-jump guard:\n" ++
        "    let v6_mapped = Ipv6Addr.parse(\"::ffff:192.0.2.1\") catch return 201;\n" ++
        "    let sa_v6 = SocketAddr.parse(\"[::1]:443\") catch return 202;\n" ++
        "    var dns_valid: [u8; 28] = [0; 28];\n" ++
        "    dns_valid[12] = 4_u8;\n" ++
        "    dns_valid[13] = b'c';\n" ++
        "    dns_valid[14] = b'o';\n" ++
        "    dns_valid[15] = b'r';\n" ++
        "    dns_valid[16] = b'e';\n" ++
        "    dns_valid[17] = 0_u8;\n" ++
        "    dns_valid[18] = 3_u8;\n" ++
        "    dns_valid[19] = b'a';\n" ++
        "    dns_valid[20] = b'p';\n" ++
        "    dns_valid[21] = b'i';\n" ++
        "    dns_valid[22] = 0xC0_u8;\n" ++
        "    dns_valid[23] = 12_u8;\n" ++
        "    var dns_name: [u8; 256] = [0; 256];\n" ++
        "    let (next_off, dec_len) = __std03_decode_dns_wire_name(&dns_valid, 18_usize, &mut dns_name)\n" ++
        "        catch return 203;\n" ++
        "    var dns_self_loop: [u8; 16] = [0; 16];\n" ++
        "    dns_self_loop[12] = 0xC0_u8;\n" ++
        "    dns_self_loop[13] = 12_u8;\n" ++
        "    var dns_fwd: [u8; 20] = [0; 20];\n" ++
        "    dns_fwd[12] = 0xC0_u8;\n" ++
        "    dns_fwd[13] = 15_u8;\n" ++
        "    dns_fwd[15] = 3_u8;\n" ++
        "    dns_fwd[16] = b'd';\n" ++
        "    dns_fwd[17] = b'e';\n" ++
        "    dns_fwd[18] = b'v';\n" ++
        "    if Ipv4Addr.parse(\"010.0.0.1\") == .Err(.LeadingZeroOctet)\n" ++
        "        and Ipv4Addr.parse(\"0177.0.0.1\") == .Err(.LeadingZeroOctet)\n" ++
        "        and Ipv4Addr.parse(\"\") == .Err(.Empty)\n" ++
        "        and Ipv4Addr.parse(\"256.0.0.1\") == .Err(.InvalidIpv4Octet)\n" ++
        "        and Ipv4Addr.parse(\"127.0.0.1\") == .Ok(Ipv4Addr.LOCALHOST)\n" ++
        "        and Ipv6Addr.parse(\"::\") == .Ok(Ipv6Addr.UNSPECIFIED)\n" ++
        "        and Ipv6Addr.parse(\"2001:db8::1::2\") == .Err(.MultipleEllipses)\n" ++
        "        and v6_mapped.segments[5] == 0xFFFF_u16 and v6_mapped.segments[6] == 0xC000_u16\n" ++
        "        and v6_mapped.segments[7] == 0x0201_u16\n" ++
        "        and sa_v6.port() == 443_u16 and sa_v6.ip() == .V6(Ipv6Addr.LOCALHOST)\n" ++
        "        and SocketAddr.parse(\"[::1:443\") == .Err(.UnclosedBracket)\n" ++
        "        and SocketAddr.parse(\"127.0.0.1:65536\") == .Err(.PortOverflow)\n" ++
        "        and next_off == 24_usize and dec_len == 8_usize\n" ++
        "        and (&dns_name)[0..8] == \"api.core\".as_bytes()\n" ++
        "        and (__std03_decode_dns_wire_name(&dns_self_loop, 12_usize, &mut dns_name) is .Err(_))\n" ++
        "        and (__std03_decode_dns_wire_name(&dns_fwd, 12_usize, &mut dns_name) is .Err(_))\n" ++
        "    {\n" ++
        "        score += 1;\n" ++
        "    }\n\n" ++
        "    // [2] Renamed `.struct_pat` field destructuring of `@linear` + `AutoDrop` `Vec[u8]` fields:\n" ++
        "    var raw_v = Vec[u8].with_capacity(8_usize);\n" ++
        "    raw_v.extend_from_slice(b\"drop-me!\");\n" ++
        "    var ext_v = Vec[u8].with_capacity(4_usize);\n" ++
        "    ext_v.extend_from_slice(b\"ok!!\");\n" ++
        "    let unpacked_u16: u16 = unpack_linear_head_frame(LinearHeadFrame {\n" ++
        "        code: 200_u16,\n" ++
        "        raw_buf: own raw_v,\n" ++
        "        extra_buf: own ext_v,\n" ++
        "    });\n" ++
        "    if unpacked_u16 == 204_u16 {\n" ++
        "        score += 2;\n" ++
        "    }\n\n" ++
        "    // [3] `parse_response_head` (`Span16` offsets + `CL`/`TE` smuggling, dup `CL`, space-colon, obs-fold, bare LF):\n" ++
        "    var raw_102_vec = Vec[u8].with_capacity(102_usize);\n" ++
        "    raw_102_vec.extend_from_slice(b\"HTTP/1.1 200 OK\\r\\nContent-Type: application/octet-stream\\r\\n\");\n" ++
        "    raw_102_vec.extend_from_slice(b\"Content-Length: 1024\\r\\nETag: \\\"b3:42214739\\\"\\r\\n\\r\\n\");\n" ++
        "    let raw_102: &[u8] = raw_102_vec.as_slice();\n" ++
        "    var head_ok: ResponseHead;\n" ++
        "    let is_ready: bool = parse_response_head(raw_102, .Get, &out head_ok) catch return 205;\n" ++
        "    var dummy_h: ResponseHead;\n" ++
        "    let smuggle_cl_te = parse_response_head(\n" ++
        "        b\"HTTP/1.1 200 OK\\r\\nContent-Length: 4\\r\\nTransfer-Encoding: chunked\\r\\n\\r\\n\",\n" ++
        "        .Get,\n" ++
        "        &out dummy_h,\n" ++
        "    );\n" ++
        "    let smuggle_dup_cl = parse_response_head(\n" ++
        "        b\"HTTP/1.1 200 OK\\r\\nContent-Length: 4\\r\\nContent-Length: 5\\r\\n\\r\\n\",\n" ++
        "        .Get,\n" ++
        "        &out dummy_h,\n" ++
        "    );\n" ++
        "    let bad_space_colon = parse_response_head(\n" ++
        "        b\"HTTP/1.1 200 OK\\r\\nX-Test : 1\\r\\n\\r\\n\",\n" ++
        "        .Get,\n" ++
        "        &out dummy_h,\n" ++
        "    );\n" ++
        "    let bad_obs_fold = parse_response_head(\n" ++
        "        b\"HTTP/1.1 200 OK\\r\\nX-Test: a\\r\\n b\\r\\n\\r\\n\",\n" ++
        "        .Get,\n" ++
        "        &out dummy_h,\n" ++
        "    );\n" ++
        "    let bad_bare_lf = parse_response_head(\n" ++
        "        b\"HTTP/1.1 200 OK\\nContent-Length: 0\\n\\n\",\n" ++
        "        .Get,\n" ++
        "        &out dummy_h,\n" ++
        "    );\n" ++
        "    let bad_100_cl = parse_response_head(\n" ++
        "        b\"HTTP/1.1 100 Continue\\r\\nContent-Length: 4\\r\\n\\r\\n\",\n" ++
        "        .Get,\n" ++
        "        &out dummy_h,\n" ++
        "    );\n" ++
        "    let bad_103_te = parse_response_head(\n" ++
        "        b\"HTTP/1.1 103 Early Hints\\r\\nTransfer-Encoding: chunked\\r\\n\\r\\n\",\n" ++
        "        .Get,\n" ++
        "        &out dummy_h,\n" ++
        "    );\n" ++
        "    let bad_204_cl = parse_response_head(\n" ++
        "        b\"HTTP/1.1 204 No Content\\r\\nContent-Length: 5\\r\\n\\r\\n\",\n" ++
        "        .Get,\n" ++
        "        &out dummy_h,\n" ++
        "    );\n" ++
        "    let bad_204_te = parse_response_head(\n" ++
        "        b\"HTTP/1.1 204 No Content\\r\\nTransfer-Encoding: chunked\\r\\n\\r\\n\",\n" ++
        "        .Get,\n" ++
        "        &out dummy_h,\n" ++
        "    );\n" ++
        "    var head_204: ResponseHead;\n" ++
        "    let is_204_cl0: bool = parse_response_head(\n" ++
        "        b\"HTTP/1.1 204 No Content\\r\\nContent-Length: 0\\r\\n\\r\\n\",\n" ++
        "        .Get,\n" ++
        "        &out head_204,\n" ++
        "    ) catch return 210;\n" ++
        "    if is_ready and head_ok.status_raw == 200_u16 and head_ok.header_bytes_len == 102_u16\n" ++
        "        and head_ok.header_count == 3_u16 and head_ok.framing == .ContentLength(1_024_u64)\n" ++
        "        and head_ok.headers[0].name == (Span16 { off: 17_u16, len: 12_u16 })\n" ++
        "        and head_ok.headers[0].value == (Span16 { off: 31_u16, len: 24_u16 })\n" ++
        "        and head_ok.headers[1].name == (Span16 { off: 57_u16, len: 14_u16 })\n" ++
        "        and head_ok.headers[1].value == (Span16 { off: 73_u16, len: 4_u16 })\n" ++
        "        and head_ok.headers[2].name == (Span16 { off: 79_u16, len: 4_u16 })\n" ++
        "        and head_ok.headers[2].value == (Span16 { off: 85_u16, len: 13_u16 })\n" ++
        "        and smuggle_cl_te == .Err(.ConflictingFramingHeaders)\n" ++
        "        and smuggle_dup_cl == .Err(.ConflictingFramingHeaders)\n" ++
        "        and bad_space_colon == .Err(.MalformedHeaderLine)\n" ++
        "        and bad_obs_fold == .Err(.MalformedHeaderLine)\n" ++
        "        and (bad_bare_lf is .Err(_))\n" ++
        "        and bad_100_cl == .Err(.ConflictingFramingHeaders)\n" ++
        "        and bad_103_te == .Err(.ConflictingFramingHeaders)\n" ++
        "        and bad_204_cl == .Err(.ConflictingFramingHeaders)\n" ++
        "        and bad_204_te == .Err(.ConflictingFramingHeaders)\n" ++
        "        and is_204_cl0 and head_204.framing == .None\n" ++
        "    {\n" ++
        "        score += 4;\n" ++
        "    }\n\n" ++
        "    // [4] `decode_chunked_step` (`fsm: match` 1-byte split + `> 16` hex digits) + URL & redirect guards:\n" ++
        "    let wire_chunks: &[u8] = b\"4;ext=ok\\r\\nCore\\r\\n6\\r\\nX-HTTP\\r\\n0\\r\\nX-Tr: 1\\r\\n\\r\\n\";\n" ++
        "    var dec = ChunkDecoder.new();\n" ++
        "    var decoded_out: [u8; 32] = [0; 32];\n" ++
        "    var out_len: usize = 0;\n" ++
        "    var saw_done = false;\n" ++
        "    var b_pos: usize = 0;\n" ++
        "    while b_pos < wire_chunks.len() {\n" ++
        "        let (_, prod, done_flag) = decode_chunked_step(\n" ++
        "            &mut dec,\n" ++
        "            wire_chunks[b_pos..b_pos +% 1_usize],\n" ++
        "            decoded_out[out_len..32],\n" ++
        "        ) catch return 206;\n" ++
        "        out_len += prod;\n" ++
        "        if done_flag { saw_done = true; }\n" ++
        "        b_pos += 1_usize;\n" ++
        "    }\n" ++
        "    var bad_hex_dec = ChunkDecoder.new();\n" ++
        "    var scratch_dst: [u8; 8] = [0; 8];\n" ++
        "    let bad_hex_17 = decode_chunked_step(\n" ++
        "        &mut bad_hex_dec, b\"00000000000000001\\r\\na\\r\\n\", &mut scratch_dst,\n" ++
        "    );\n" ++
        "    let base_https: ParsedUrl = parse_url(\"https://pkg.corex.dev:443/v1/index?full=1#frag\") catch return 207;\n" ++
        "    let same_https: ParsedUrl = parse_url(\"https://PKG.COREX.DEV/v2\") catch return 208;\n" ++
        "    let cross_https: ParsedUrl = parse_url(\"https://cdn.corex.dev/v2\") catch return 209;\n" ++
        "    var redir_buf = String.new();\n" ++
        "    let downgrade_res = resolve_redirect_url(&base_https, \"http://pkg.corex.dev/v1/plain\", &mut redir_buf);\n" ++
        "    if saw_done and out_len == 10_usize and (&decoded_out)[0..10] == \"CoreX-HTTP\".as_bytes()\n" ++
        "        and bad_hex_17 == .Err(.InvalidChunkEncoding)\n" ++
        "        and base_https.scheme == .Https and base_https.port == 443_u16\n" ++
        "        and base_https.path == \"/v1/index\" and base_https.query == \"?full=1\"\n" ++
        "        and parse_url(\"ftp://pkg.corex.dev/a\") == .Err(.UnsupportedScheme)\n" ++
        "        and is_same_origin(&base_https, &same_https)\n" ++
        "        and not is_same_origin(&base_https, &cross_https)\n" ++
        "        and is_sensitive_redirect_header(\"Authorization\")\n" ++
        "        and is_sensitive_redirect_header(\"Cookie\")\n" ++
        "        and is_sensitive_redirect_header(\"Proxy-Authorization\")\n" ++
        "        and not is_sensitive_redirect_header(\"Accept\")\n" ++
        "        and downgrade_res == .Err(.HttpsDowngradeBlocked)\n" ++
        "    {\n" ++
        "        score += 8;\n" ++
        "    }\n\n" ++
        "    score\n" ++
        "}\n";

    const gate1c_net_http_app_src =
        "pub fn main() -> i32 {\n" ++
        "    cx.__std03_probe.run_gate1c_net_and_http()\n" ++
        "}\n";

    try verifyFourTierDevAndRelease(
        allocator,
        io,
        "gate1c_net_dns_http",
        gate1c_net_http_app_src,
        gate1c_net_http_probe_src,
        15,
    );
}

test "test_phase11_std03_gate1c_x509_3cert_wildcard_ip_san_and_expiry" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const gate1c_x509_probe_src =
        "/# Phase 11.2b Gate 1C X.509v3 3-Certificate Chain, Wildcard/IP SAN & Expiry Probe\n" ++
        "/#\n" ++
        "/# Exercises `cx.net.verify_x509_chain` RFC 6125 wildcard, IP SAN vs `dNSName`, expiry, and DER rules.\n\n" ++
        "use cx.col.Vec;\n" ++
        "use cx.crypto.ed25519;\n" ++
        "use cx.net.{CertBundle, verify_x509_chain};\n\n" ++
        "// -------------------------------------- INTERNALS --------------------------------------\n\n" ++
        "/| Appends DER length bytes (`< 65,536`) to `out`.\n" ++
        "fn push_der_len(out: &mut Vec[u8], len_val: usize, /) {\n" ++
        "    if len_val < 128_usize {\n" ++
        "        out.push(len_val as u8);\n" ++
        "    } else if len_val < 256_usize {\n" ++
        "        out.push(0x81_u8);\n" ++
        "        out.push(len_val as u8);\n" ++
        "    } else {\n" ++
        "        out.push(0x82_u8);\n" ++
        "        out.push(((len_val >> 8_usize) & 0xFF_usize) as u8);\n" ++
        "        out.push((len_val & 0xFF_usize) as u8);\n" ++
        "    }\n" ++
        "}\n\n" ++
        "/| Wraps `content` inside a DER TLV `[tag, len, content…]` appended to `out`.\n" ++
        "fn push_der_tlv(out: &mut Vec[u8], tag: u8, content: &[u8], /) {\n" ++
        "    out.push(tag);\n" ++
        "    push_der_len(out, content.len());\n" ++
        "    out.extend_from_slice(content);\n" ++
        "}\n\n" ++
        "/| Encodes a single `CN=<text>` X.509 `Name` `SEQUENCE`.\n" ++
        "fn build_x509_cn_name(cn_text: str, /) -> Vec[u8] {\n" ++
        "    var attr_seq = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut attr_seq, 0x06_u8, &[0x55_u8, 0x04_u8, 0x03_u8]);\n" ++
        "    push_der_tlv(&mut attr_seq, 0x0C_u8, cn_text.as_bytes());\n" ++
        "    var rdn_set = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut rdn_set, 0x30_u8, attr_seq.as_slice());\n" ++
        "    var name_seq = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut name_seq, 0x31_u8, rdn_set.as_slice());\n" ++
        "    var outer = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut outer, 0x30_u8, name_seq.as_slice());\n" ++
        "    own outer\n" ++
        "}\n\n" ++
        "/| Builds a DER X.509 Ed25519 certificate (`sign_tbs = false` uses zero sig for pre-sig DER/SAN tests).\n" ++
        "fn build_ed25519_cert_der(\n" ++
        "    serial: u8,\n" ++
        "    ver_num: u8,\n" ++
        "    issuer_cn: str,\n" ++
        "    subject_cn: str,\n" ++
        "    not_before: str,\n" ++
        "    not_after: str,\n" ++
        "    subj_pub: &[u8; 32],\n" ++
        "    issuer_seed: &[u8; 32],\n" ++
        "    is_ca: bool,\n" ++
        "    dup_bc_ext: bool,\n" ++
        "    san_tag: u8,\n" ++
        "    san_val: &[u8],\n" ++
        "    sign_tbs: bool,\n" ++
        "    /,\n" ++
        ") -> Vec[u8] {\n" ++
        "    let ed_alg: [u8; 7] = [0x30_u8, 0x05_u8, 0x06_u8, 0x03_u8, 0x2B_u8, 0x65_u8, 0x70_u8];\n\n" ++
        "    var tbs_body = Vec[u8].new();\n" ++
        "    if ver_num > 0_u8 {\n" ++
        "        tbs_body.extend_from_slice(&[0xA0_u8, 0x03_u8, 0x02_u8, 0x01_u8, ver_num]);\n" ++
        "    }\n" ++
        "    tbs_body.extend_from_slice(&[0x02_u8, 0x01_u8, serial]);\n" ++
        "    tbs_body.extend_from_slice(&ed_alg);\n" ++
        "    let iss_name: Vec[u8] = build_x509_cn_name(issuer_cn);\n" ++
        "    tbs_body.extend_from_slice(iss_name.as_slice());\n" ++
        "    var val_inner = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut val_inner, 0x18_u8, not_before.as_bytes());\n" ++
        "    push_der_tlv(&mut val_inner, 0x18_u8, not_after.as_bytes());\n" ++
        "    push_der_tlv(&mut tbs_body, 0x30_u8, val_inner.as_slice());\n" ++
        "    let subj_name: Vec[u8] = build_x509_cn_name(subject_cn);\n" ++
        "    tbs_body.extend_from_slice(subj_name.as_slice());\n" ++
        "    var spki_inner = Vec[u8].new();\n" ++
        "    spki_inner.extend_from_slice(&ed_alg);\n" ++
        "    var pk_bits = Vec[u8].with_capacity(33_usize);\n" ++
        "    pk_bits.push(0x00_u8);\n" ++
        "    pk_bits.extend_from_slice(subj_pub);\n" ++
        "    push_der_tlv(&mut spki_inner, 0x03_u8, pk_bits.as_slice());\n" ++
        "    push_der_tlv(&mut tbs_body, 0x30_u8, spki_inner.as_slice());\n\n" ++
        "    var exts_inner = Vec[u8].new();\n" ++
        "    if is_ca {\n" ++
        "        exts_inner.extend_from_slice(&[\n" ++
        "            0x30_u8, 0x0F_u8, 0x06_u8, 0x03_u8, 0x55_u8, 0x1D_u8, 0x13_u8,\n" ++
        "            0x01_u8, 0x01_u8, 0xFF_u8, 0x04_u8, 0x05_u8, 0x30_u8, 0x03_u8, 0x01_u8, 0x01_u8, 0xFF_u8,\n" ++
        "        ]);\n" ++
        "        exts_inner.extend_from_slice(&[\n" ++
        "            0x30_u8, 0x0E_u8, 0x06_u8, 0x03_u8, 0x55_u8, 0x1D_u8, 0x0F_u8,\n" ++
        "            0x01_u8, 0x01_u8, 0xFF_u8, 0x04_u8, 0x04_u8, 0x03_u8, 0x02_u8, 0x01_u8, 0x06_u8,\n" ++
        "        ]);\n" ++
        "    } else {\n" ++
        "        exts_inner.extend_from_slice(&[\n" ++
        "            0x30_u8, 0x09_u8, 0x06_u8, 0x03_u8, 0x55_u8, 0x1D_u8, 0x13_u8,\n" ++
        "            0x04_u8, 0x02_u8, 0x30_u8, 0x00_u8,\n" ++
        "        ]);\n" ++
        "        if dup_bc_ext {\n" ++
        "            exts_inner.extend_from_slice(&[\n" ++
        "                0x30_u8, 0x09_u8, 0x06_u8, 0x03_u8, 0x55_u8, 0x1D_u8, 0x13_u8,\n" ++
        "                0x04_u8, 0x02_u8, 0x30_u8, 0x00_u8,\n" ++
        "            ]);\n" ++
        "        }\n" ++
        "        exts_inner.extend_from_slice(&[\n" ++
        "            0x30_u8, 0x13_u8, 0x06_u8, 0x03_u8, 0x55_u8, 0x1D_u8, 0x25_u8,\n" ++
        "            0x04_u8, 0x0C_u8, 0x30_u8, 0x0A_u8, 0x06_u8, 0x08_u8,\n" ++
        "            0x2B_u8, 0x06_u8, 0x01_u8, 0x05_u8, 0x05_u8, 0x07_u8, 0x03_u8, 0x01_u8,\n" ++
        "        ]);\n" ++
        "        if not san_val.is_empty() {\n" ++
        "            var gn_item = Vec[u8].new();\n" ++
        "            push_der_tlv(&mut gn_item, san_tag, san_val);\n" ++
        "            var gn_seq = Vec[u8].new();\n" ++
        "            push_der_tlv(&mut gn_seq, 0x30_u8, gn_item.as_slice());\n" ++
        "            var san_ext = Vec[u8].new();\n" ++
        "            push_der_tlv(&mut san_ext, 0x06_u8, &[0x55_u8, 0x1D_u8, 0x11_u8]);\n" ++
        "            push_der_tlv(&mut san_ext, 0x04_u8, gn_seq.as_slice());\n" ++
        "            push_der_tlv(&mut exts_inner, 0x30_u8, san_ext.as_slice());\n" ++
        "        }\n" ++
        "    }\n" ++
        "    var exts_seq = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut exts_seq, 0x30_u8, exts_inner.as_slice());\n" ++
        "    push_der_tlv(&mut tbs_body, 0xA3_u8, exts_seq.as_slice());\n\n" ++
        "    var tbs_der = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut tbs_der, 0x30_u8, tbs_body.as_slice());\n" ++
        "    let sig64: [u8; 64] = if sign_tbs => ed25519.sign(issuer_seed, tbs_der.as_slice()) else [0_u8; 64];\n\n" ++
        "    var cert_inner = Vec[u8].new();\n" ++
        "    cert_inner.extend_from_slice(tbs_der.as_slice());\n" ++
        "    cert_inner.extend_from_slice(&ed_alg);\n" ++
        "    var sig_bits = Vec[u8].with_capacity(65_usize);\n" ++
        "    sig_bits.push(0x00_u8);\n" ++
        "    sig_bits.extend_from_slice(&sig64);\n" ++
        "    push_der_tlv(&mut cert_inner, 0x03_u8, sig_bits.as_slice());\n\n" ++
        "    var full_cert = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut full_cert, 0x30_u8, cert_inner.as_slice());\n" ++
        "    own full_cert\n" ++
        "}\n\n" ++
        "// ------------------------------------- PUBLIC API --------------------------------------\n\n" ++
        "/| Verifies 3-cert `Root -> Inter -> Wildcard Leaf` chain, RFC 6125 wildcard, IP SAN, and DER rules.\n" ++
        "pub fn run_gate1c_x509() -> i32 {\n" ++
        "    let root_seed: [u8; 32] = [0x11_u8; 32];\n" ++
        "    let inter_seed: [u8; 32] = [0x22_u8; 32];\n" ++
        "    let leaf_seed: [u8; 32] = [0x33_u8; 32];\n" ++
        "    let root_pub: [u8; 32] = ed25519.public_key_from_seed(&root_seed);\n" ++
        "    let inter_pub: [u8; 32] = ed25519.public_key_from_seed(&inter_seed);\n" ++
        "    let leaf_pub: [u8; 32] = ed25519.public_key_from_seed(&leaf_seed);\n" ++
        "    let root_der: Vec[u8] = build_ed25519_cert_der(\n" ++
        "        1_u8, 2_u8, \"CoreX Root CA\", \"CoreX Root CA\", \"20200101000000Z\",\n" ++
        "        \"20350101000000Z\", &root_pub, &root_seed, true, false, 0_u8, &[], true,\n" ++
        "    );\n" ++
        "    let inter_der: Vec[u8] = build_ed25519_cert_der(\n" ++
        "        2_u8, 2_u8, \"CoreX Root CA\", \"CoreX Inter CA\", \"20200101000000Z\",\n" ++
        "        \"20350101000000Z\", &inter_pub, &root_seed, true, false, 0_u8, &[], true,\n" ++
        "    );\n" ++
        "    let leaf_wild: Vec[u8] = build_ed25519_cert_der(\n" ++
        "        3_u8, 2_u8, \"CoreX Inter CA\", \"wild.example.com\", \"20200101000000Z\",\n" ++
        "        \"20350101000000Z\", &leaf_pub, &inter_seed, false, false, 0x82_u8, b\"*.example.com\", true,\n" ++
        "    );\n" ++
        "    let leaf_dns_ip_str: Vec[u8] = build_ed25519_cert_der(\n" ++
        "        4_u8, 2_u8, \"CoreX Root CA\", \"fake-ip-dns\", \"20200101000000Z\",\n" ++
        "        \"20350101000000Z\", &leaf_pub, &root_seed, false, false, 0x82_u8, b\"127.0.0.1\", false,\n" ++
        "    );\n" ++
        "    let leaf_ip_san: Vec[u8] = build_ed25519_cert_der(\n" ++
        "        5_u8, 2_u8, \"CoreX Root CA\", \"loopback-ip\", \"20200101000000Z\",\n" ++
        "        \"20350101000000Z\", &leaf_pub, &root_seed, false, false, 0x87_u8, &[127, 0, 0, 1], true,\n" ++
        "    );\n" ++
        "    let leaf_expired: Vec[u8] = build_ed25519_cert_der(\n" ++
        "        6_u8, 2_u8, \"CoreX Root CA\", \"expired.example.com\", \"20200101000000Z\",\n" ++
        "        \"20220101000000Z\", &leaf_pub, &root_seed, false, false, 0x82_u8, b\"api.example.com\", false,\n" ++
        "    );\n" ++
        "    let leaf_v1_ext: Vec[u8] = build_ed25519_cert_der(\n" ++
        "        7_u8, 0_u8, \"CoreX Root CA\", \"v1-with-exts\", \"20200101000000Z\",\n" ++
        "        \"20350101000000Z\", &leaf_pub, &root_seed, false, false, 0x82_u8, b\"api.example.com\", false,\n" ++
        "    );\n" ++
        "    let leaf_v2_ext: Vec[u8] = build_ed25519_cert_der(\n" ++
        "        8_u8, 1_u8, \"CoreX Root CA\", \"v2-with-exts\", \"20200101000000Z\",\n" ++
        "        \"20350101000000Z\", &leaf_pub, &root_seed, false, false, 0x82_u8, b\"api.example.com\", false,\n" ++
        "    );\n" ++
        "    let leaf_dup_ext: Vec[u8] = build_ed25519_cert_der(\n" ++
        "        9_u8, 2_u8, \"CoreX Root CA\", \"dup-oid-exts\", \"20200101000000Z\",\n" ++
        "        \"20350101000000Z\", &leaf_pub, &root_seed, false, true, 0x82_u8, b\"api.example.com\", false,\n" ++
        "    );\n" ++
        "    var roots = CertBundle.new();\n" ++
        "    roots.add_der(root_der.as_slice()) catch return 204;\n" ++
        "    let now_ts = 1_750_000_000_i64;\n" ++
        "    let chain3: [&[u8]; 3] = [leaf_wild.as_slice(), inter_der.as_slice(), root_der.as_slice()];\n" ++
        "    let chain_dns_ip: [&[u8]; 1] = [leaf_dns_ip_str.as_slice()];\n" ++
        "    let chain_ip_san: [&[u8]; 1] = [leaf_ip_san.as_slice()];\n" ++
        "    let chain_exp: [&[u8]; 1] = [leaf_expired.as_slice()];\n" ++
        "    let chain_v1_ext: [&[u8]; 1] = [leaf_v1_ext.as_slice()];\n" ++
        "    let chain_v2_ext: [&[u8]; 1] = [leaf_v2_ext.as_slice()];\n" ++
        "    let chain_dup_ext: [&[u8]; 1] = [leaf_dup_ext.as_slice()];\n" ++
        "    if verify_x509_chain(&chain3, \"api.example.com\", &roots, now_ts) == .Ok(())\n" ++
        "        and verify_x509_chain(&chain3, \"a.b.example.com\", &roots, now_ts) == .Err(.CertHostnameMismatch)\n" ++
        "        and verify_x509_chain(&chain3, \"example.com\", &roots, now_ts) == .Err(.CertHostnameMismatch)\n" ++
        "        and verify_x509_chain(&chain3, \"xn--bcher-kva.example.com\", &roots, now_ts)\n" ++
        "            == .Err(.CertHostnameMismatch)\n" ++
        "        and verify_x509_chain(&chain_dns_ip, \"127.0.0.1\", &roots, now_ts) == .Err(.CertHostnameMismatch)\n" ++
        "        and verify_x509_chain(&chain_ip_san, \"127.0.0.1\", &roots, now_ts) == .Ok(())\n" ++
        "        and verify_x509_chain(&chain_ip_san, \"localhost\", &roots, now_ts) == .Err(.CertHostnameMismatch)\n" ++
        "        and verify_x509_chain(&chain_exp, \"api.example.com\", &roots, now_ts)\n" ++
        "            == .Err(.CertExpiredOrNotYetValid)\n" ++
        "        and verify_x509_chain(&chain_v1_ext, \"api.example.com\", &roots, now_ts)\n" ++
        "            == .Err(.CertSignatureInvalid)\n" ++
        "        and verify_x509_chain(&chain_v2_ext, \"api.example.com\", &roots, now_ts)\n" ++
        "            == .Err(.CertSignatureInvalid)\n" ++
        "        and verify_x509_chain(&chain_dup_ext, \"api.example.com\", &roots, now_ts)\n" ++
        "            == .Err(.CertSignatureInvalid)\n" ++
        "    {\n" ++
        "        7\n" ++
        "    } else {\n" ++
        "        0\n" ++
        "    }\n" ++
        "}\n";

    const gate1c_x509_app_src =
        "pub fn main() -> i32 {\n" ++
        "    cx.__std03_probe.run_gate1c_x509()\n" ++
        "}\n";

    try verifyFourTierDevAndRelease(
        allocator,
        io,
        "gate1c_x509_chain_wildcard_ip_expiry",
        gate1c_x509_app_src,
        gate1c_x509_probe_src,
        7,
    );
}

// -------------- Gate 2: Live Loopback Networking --------------

test "test_phase11_std03_gate2_live_loopback_udp_tcp_tls13_and_http_bao_client" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const gate2_src =
        "use cx.async.{Channel, block_on, task_group};\n" ++
        "use cx.col.Vec;\n" ++
        "use cx.crypto.{\n" ++
        "    blake3,\n" ++
        "    chacha20_poly1305,\n" ++
        "    ed25519,\n" ++
        "    sha256,\n" ++
        "    x25519,\n" ++
        "};\n" ++
        "use cx.http.{Client, HttpError, Response};\n" ++
        "use cx.io.{IoError, SliceWriter, Writer};\n" ++
        "use cx.mem.Arena;\n" ++
        "use cx.net.{\n" ++
        "    CertBundle,\n" ++
        "    Ipv4Addr,\n" ++
        "    SocketAddr,\n" ++
        "    SocketAddrV4,\n" ++
        "    TcpListener,\n" ++
        "    TcpStream,\n" ++
        "    TlsClientStream,\n" ++
        "    UdpSocket,\n" ++
        "    tls13_hkdf_expand_label,\n" ++
        "};\n" ++
        "use cx.str.String;\n\n" ++
        "fn make_filled_vec(len_val: usize, fill: u8) -> Vec[u8] {\n" ++
        "    var out = Vec[u8].with_capacity(len_val);\n" ++
        "    var i: usize = 0;\n" ++
        "    while i < len_val { out.push(fill); i += 1_usize; }\n" ++
        "    own out\n" ++
        "}\n\n" ++
        "fn push_der_len(out: &mut Vec[u8], len_val: usize) {\n" ++
        "    if len_val < 128_usize {\n" ++
        "        out.push(len_val as u8);\n" ++
        "    } else if len_val < 256_usize {\n" ++
        "        out.push(0x81_u8);\n" ++
        "        out.push(len_val as u8);\n" ++
        "    } else {\n" ++
        "        out.push(0x82_u8);\n" ++
        "        out.push(((len_val >> 8_usize) & 0xFF_usize) as u8);\n" ++
        "        out.push((len_val & 0xFF_usize) as u8);\n" ++
        "    }\n" ++
        "}\n\n" ++
        "fn push_der_tlv(out: &mut Vec[u8], tag: u8, content: &[u8]) {\n" ++
        "    out.push(tag);\n" ++
        "    push_der_len(out, content.len());\n" ++
        "    out.extend_from_slice(content);\n" ++
        "}\n\n" ++
        "fn build_cn_seq(cn_text: str) -> Vec[u8] {\n" ++
        "    var attr_seq = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut attr_seq, 0x06_u8, &[0x55_u8, 0x04_u8, 0x03_u8]);\n" ++
        "    push_der_tlv(&mut attr_seq, 0x0C_u8, cn_text.as_bytes());\n" ++
        "    var rdn_set = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut rdn_set, 0x30_u8, attr_seq.as_slice());\n" ++
        "    var name_seq = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut name_seq, 0x31_u8, rdn_set.as_slice());\n" ++
        "    var outer = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut outer, 0x30_u8, name_seq.as_slice());\n" ++
        "    own outer\n" ++
        "}\n\n" ++
        "fn build_loopback_cert(\n" ++
        "    serial: u8,\n" ++
        "    iss_cn: str,\n" ++
        "    sub_cn: str,\n" ++
        "    sub_seed: &[u8; 32],\n" ++
        "    iss_seed: &[u8; 32],\n" ++
        "    is_ca: bool,\n" ++
        "    dns_san: &[u8],\n" ++
        ") -> Vec[u8] {\n" ++
        "    let ed_alg: [u8; 7] = [0x30_u8, 0x05_u8, 0x06_u8, 0x03_u8, 0x2B_u8, 0x65_u8, 0x70_u8];\n" ++
        "    let subj_pub: [u8; 32] = ed25519.public_key_from_seed(sub_seed);\n" ++
        "    var tbs_body = Vec[u8].new();\n" ++
        "    tbs_body.extend_from_slice(&[0xA0_u8, 0x03_u8, 0x02_u8, 0x01_u8, 0x02_u8, 0x02_u8, 0x01_u8, serial]);\n" ++
        "    tbs_body.extend_from_slice(&ed_alg);\n" ++
        "    let iss_n: Vec[u8] = build_cn_seq(iss_cn);\n" ++
        "    tbs_body.extend_from_slice(iss_n.as_slice());\n" ++
        "    var val_seq = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut val_seq, 0x18_u8, b\"20200101000000Z\");\n" ++
        "    push_der_tlv(&mut val_seq, 0x18_u8, b\"20350101000000Z\");\n" ++
        "    push_der_tlv(&mut tbs_body, 0x30_u8, val_seq.as_slice());\n" ++
        "    let sub_n: Vec[u8] = build_cn_seq(sub_cn);\n" ++
        "    tbs_body.extend_from_slice(sub_n.as_slice());\n" ++
        "    var spki = Vec[u8].new();\n" ++
        "    spki.extend_from_slice(&ed_alg);\n" ++
        "    var pk_bits = Vec[u8].with_capacity(33_usize);\n" ++
        "    pk_bits.push(0_u8);\n" ++
        "    pk_bits.extend_from_slice(&subj_pub);\n" ++
        "    push_der_tlv(&mut spki, 0x03_u8, pk_bits.as_slice());\n" ++
        "    push_der_tlv(&mut tbs_body, 0x30_u8, spki.as_slice());\n" ++
        "    var exts_in = Vec[u8].new();\n" ++
        "    if is_ca {\n" ++
        "        exts_in.extend_from_slice(&[\n" ++
        "            0x30_u8, 0x0F_u8, 0x06_u8, 0x03_u8, 0x55_u8, 0x1D_u8, 0x13_u8,\n" ++
        "            0x01_u8, 0x01_u8, 0xFF_u8, 0x04_u8, 0x05_u8, 0x30_u8, 0x03_u8, 0x01_u8, 0x01_u8, 0xFF_u8,\n" ++
        "            0x30_u8, 0x0E_u8, 0x06_u8, 0x03_u8, 0x55_u8, 0x1D_u8, 0x0F_u8,\n" ++
        "            0x01_u8, 0x01_u8, 0xFF_u8, 0x04_u8, 0x04_u8, 0x03_u8, 0x02_u8, 0x01_u8, 0x06_u8,\n" ++
        "        ]);\n" ++
        "    } else {\n" ++
        "        exts_in.extend_from_slice(&[\n" ++
        "            0x30_u8, 0x09_u8, 0x06_u8, 0x03_u8, 0x55_u8, 0x1D_u8, 0x13_u8, 0x04_u8, 0x02_u8, 0x30_u8, 0x00_u8,\n" ++
        "        ]);\n" ++
        "        var gn = Vec[u8].new();\n" ++
        "        push_der_tlv(&mut gn, 0x82_u8, dns_san);\n" ++
        "        var gn_seq = Vec[u8].new();\n" ++
        "        push_der_tlv(&mut gn_seq, 0x30_u8, gn.as_slice());\n" ++
        "        var san_ext = Vec[u8].new();\n" ++
        "        push_der_tlv(&mut san_ext, 0x06_u8, &[0x55_u8, 0x1D_u8, 0x11_u8]);\n" ++
        "        push_der_tlv(&mut san_ext, 0x04_u8, gn_seq.as_slice());\n" ++
        "        push_der_tlv(&mut exts_in, 0x30_u8, san_ext.as_slice());\n" ++
        "    }\n" ++
        "    var exts_seq = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut exts_seq, 0x30_u8, exts_in.as_slice());\n" ++
        "    push_der_tlv(&mut tbs_body, 0xA3_u8, exts_seq.as_slice());\n" ++
        "    var tbs_der = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut tbs_der, 0x30_u8, tbs_body.as_slice());\n" ++
        "    let sig64: [u8; 64] = ed25519.sign(iss_seed, tbs_der.as_slice());\n" ++
        "    var cert_in = Vec[u8].new();\n" ++
        "    cert_in.extend_from_slice(tbs_der.as_slice());\n" ++
        "    cert_in.extend_from_slice(&ed_alg);\n" ++
        "    var sig_bits = Vec[u8].with_capacity(65_usize);\n" ++
        "    sig_bits.push(0_u8);\n" ++
        "    sig_bits.extend_from_slice(&sig64);\n" ++
        "    push_der_tlv(&mut cert_in, 0x03_u8, sig_bits.as_slice());\n" ++
        "    var full_der = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut full_der, 0x30_u8, cert_in.as_slice());\n" ++
        "    own full_der\n" ++
        "}\n\n" ++
        "fn contains_subslice(hay: &[u8], needle: &[u8]) -> bool {\n" ++
        "    if needle.is_empty() or hay.len() < needle.len() { return false; }\n" ++
        "    let limit: usize = hay.len() -% needle.len();\n" ++
        "    var i: usize = 0;\n" ++
        "    while i <= limit {\n" ++
        "        if hay[i..i +% needle.len()] == needle { return true; }\n" ++
        "        i += 1_usize;\n" ++
        "    }\n" ++
        "    false\n" ++
        "}\n\n" ++
        "async fn read_http_req_wire(stream: &mut TcpStream) -> Vec[u8] {\n" ++
        "    var accum = Vec[u8].with_capacity(512_usize);\n" ++
        "    var chunk: [u8; 256] = [0; 256];\n" ++
        "    while not contains_subslice(accum.as_slice(), b\"\\r\\n\\r\\n\") {\n" ++
        "        let got: usize = stream.read(&mut chunk).await catch return own accum;\n" ++
        "        if got == 0_usize { break; }\n" ++
        "        accum.extend_from_slice(chunk[0..got]);\n" ++
        "    }\n" ++
        "    own accum\n" ++
        "}\n\n" ++
        "fn tls13_nonce(iv: &[u8; 12], seq: u64) -> [u8; 12] {\n" ++
        "    var out: [u8; 12] = iv.*;\n" ++
        "    let seq_be: [u8; 8] = @to_be_bytes(seq);\n" ++
        "    var i: usize = 0;\n" ++
        "    while i < 8_usize {\n" ++
        "        out[4_usize +% i] ^= seq_be[i];\n" ++
        "        i += 1_usize;\n" ++
        "    }\n" ++
        "    out\n" ++
        "}\n\n" ++
        "fn tls13_seal_chacha(key: &[u8; 32], iv: &[u8; 12], seq: u64, inner_ty: u8, pt: &[u8]) -> Vec[u8] {\n" ++
        "    let body_len: usize = pt.len() +% 17_usize;\n" ++
        "    let hdr: [u8; 5] = [23_u8, 0x03_u8, 0x03_u8, ((body_len >> 8_usize) & 0xFF_usize) as u8, (body_len & 0xFF_usize) as u8];\n" ++
        "    var work = Vec[u8].with_capacity(pt.len() +% 1_usize);\n" ++
        "    work.extend_from_slice(pt);\n" ++
        "    work.push(inner_ty);\n" ++
        "    let nonce: [u8; 12] = tls13_nonce(iv, seq);\n" ++
        "    let tag: [u8; 16] = chacha20_poly1305.seal_in_place(key, &nonce, &hdr, work.as_mut_slice());\n" ++
        "    var rec = Vec[u8].with_capacity(5_usize +% body_len);\n" ++
        "    rec.extend_from_slice(&hdr);\n" ++
        "    rec.extend_from_slice(work.as_slice());\n" ++
        "    rec.extend_from_slice(&tag);\n" ++
        "    own rec\n" ++
        "}\n\n" ++
        "fn tls13_open_chacha(\n" ++
        "    key: &[u8; 32],\n" ++
        "    iv: &[u8; 12],\n" ++
        "    seq: u64,\n" ++
        "    hdr: [u8; 5],\n" ++
        "    body: &mut [u8],\n" ++
        ") -> (u8, usize)? {\n" ++
        "    if body.len() < 17_usize { return .None; }\n" ++
        "    let ct_len: usize = body.len() -% 16_usize;\n" ++
        "    var tag: [u8; 16] = [0; 16];\n" ++
        "    var i: usize = 0;\n" ++
        "    while i < 16_usize { tag[i] = body[ct_len +% i]; i += 1_usize; }\n" ++
        "    let nonce: [u8; 12] = tls13_nonce(iv, seq);\n" ++
        "    chacha20_poly1305.open_in_place(key, &nonce, &hdr, body[0..ct_len], &tag) catch return .None;\n" ++
        "    if ct_len == 0_usize { return .None; }\n" ++
        "    .Some((body[ct_len -% 1_usize], ct_len -% 1_usize))\n" ++
        "}\n\n" ++
        "async fn is_tls13_loopback_server_ok(\n" ++
        "    port_ch: &Channel[u16],\n" ++
        "    bind_lo: SocketAddr,\n" ++
        "    leaf_der: &[u8],\n" ++
        "    leaf_seed: &[u8; 32],\n" ++
        ") -> bool {\n" ++
        "    var tls_lis = TcpListener.bind(bind_lo) catch {\n" ++
        "        port_ch.close();\n" ++
        "        return false;\n" ++
        "    };\n" ++
        "    defer tls_lis.close();\n" ++
        "    let bound_port: u16 = (tls_lis.local_addr() catch {\n" ++
        "        port_ch.close();\n" ++
        "        return false;\n" ++
        "    }).port();\n" ++
        "    if port_ch.try_send(bound_port) is .Err(_) {\n" ++
        "        return false;\n" ++
        "    }\n" ++
        "    let (var srv_tcp, _) = match tls_lis.accept().await {\n" ++
        "        .Ok(acc_pair) => own acc_pair,\n" ++
        "        .Err(_) => return false,\n" ++
        "    };\n" ++
        "    defer srv_tcp.close();\n\n" ++
        "    var ch_hdr: [u8; 5] = [0; 5];\n" ++
        "    srv_tcp.read_exact(&mut ch_hdr).await catch return false;\n" ++
        "    let ch_len: usize = ((ch_hdr[3] as usize) << 8_usize) | (ch_hdr[4] as usize);\n" ++
        "    if ch_hdr[0] != 22_u8 or ch_len < 90_usize or ch_len > 2_048_usize { return false; }\n" ++
        "    var ch_msg = Vec[u8].with_capacity(ch_len);\n" ++
        "    var z_i: usize = 0;\n" ++
        "    while z_i < ch_len { ch_msg.push(0_u8); z_i += 1_usize; }\n" ++
        "    srv_tcp.read_exact(ch_msg.as_mut_slice()).await catch return false;\n" ++
        "    let ch_s: &[u8] = ch_msg.as_slice();\n\n" ++
        "    var compat_sid: [u8; 32] = [0; 32];\n" ++
        "    var s_i: usize = 0;\n" ++
        "    while s_i < 32_usize { compat_sid[s_i] = ch_s[39_usize +% s_i]; s_i += 1_usize; }\n" ++
        "    let cs_bytes: usize = ((ch_s[71] as usize) << 8_usize) | (ch_s[72] as usize);\n" ++
        "    let comp_len = ch_s[73_usize +% cs_bytes] as usize;\n" ++
        "    let exts_len_off: usize = 74_usize +% cs_bytes +% comp_len;\n" ++
        "    let exts_end: usize = exts_len_off +% 2_usize\n" ++
        "        +% (((ch_s[exts_len_off] as usize) << 8_usize) | (ch_s[exts_len_off +% 1_usize] as usize));\n" ++
        "    var cli_x_pub: [u8; 32] = [0; 32];\n" ++
        "    var found_ks = false;\n" ++
        "    var pos: usize = exts_len_off +% 2_usize;\n" ++
        "    while pos +% 4_usize <= exts_end and pos +% 4_usize <= ch_s.len() {\n" ++
        "        let ety: u16 = ((ch_s[pos] as u16) << 8_u16) | (ch_s[pos +% 1_usize] as u16);\n" ++
        "        let elen: usize = ((ch_s[pos +% 2_usize] as usize) << 8_usize) | (ch_s[pos +% 3_usize] as usize);\n" ++
        "        pos += 4_usize;\n" ++
        "        if ety == 0x0033_u16 and elen >= 38_usize and pos +% 38_usize <= ch_s.len() {\n" ++
        "            var k_i: usize = 0;\n" ++
        "            while k_i < 32_usize { cli_x_pub[k_i] = ch_s[pos +% 6_usize +% k_i]; k_i += 1_usize; }\n" ++
        "            found_ks = true;\n" ++
        "        }\n" ++
        "        pos += elen;\n" ++
        "    }\n" ++
        "    if not found_ks { return false; }\n\n" ++
        "    let srv_x_sec: [u8; 32] = [0x42_u8; 32];\n" ++
        "    let srv_x_pub: [u8; 32] = x25519.public_from_secret(&srv_x_sec);\n" ++
        "    let shared_sec: [u8; 32] = x25519.diffie_hellman(&srv_x_sec, &cli_x_pub) catch return false;\n\n" ++
        "    var sh_msg = Vec[u8].with_capacity(122_usize);\n" ++
        "    sh_msg.extend_from_slice(&[2_u8, 0_u8, 0_u8, 118_u8, 0x03_u8, 0x03_u8]);\n" ++
        "    sh_msg.extend_from_slice(&[0x55_u8; 32]);\n" ++
        "    sh_msg.push(32_u8);\n" ++
        "    sh_msg.extend_from_slice(&compat_sid);\n" ++
        "    sh_msg.extend_from_slice(&[0x13_u8, 0x03_u8, 0x00_u8, 0x00_u8, 46_u8]);\n" ++
        "    sh_msg.extend_from_slice(&[0x00_u8, 0x2B_u8, 0x00_u8, 0x02_u8, 0x03_u8, 0x04_u8]);\n" ++
        "    sh_msg.extend_from_slice(&[0x00_u8, 0x33_u8, 0x00_u8, 36_u8, 0x00_u8, 0x1D_u8, 0x00_u8, 32_u8]);\n" ++
        "    sh_msg.extend_from_slice(&srv_x_pub);\n" ++
        "    var sh_rec = Vec[u8].with_capacity(127_usize);\n" ++
        "    sh_rec.extend_from_slice(&[22_u8, 0x03_u8, 0x03_u8, 0x00_u8, 122_u8]);\n" ++
        "    sh_rec.extend_from_slice(sh_msg.as_slice());\n" ++
        "    srv_tcp.write_all(sh_rec.as_slice()).await catch return false;\n\n" ++
        "    var tr = sha256.Hasher.new();\n" ++
        "    tr.update(ch_s);\n" ++
        "    tr.update(sh_msg.as_slice());\n" ++
        "    let hello_h: [u8; 32] = tr.finalize();\n" ++
        "    let zeros32: [u8; 32] = [0; 32];\n" ++
        "    let empty_h: [u8; 32] = sha256.hash(&[]);\n" ++
        "    let early_s: [u8; 32] = sha256.hkdf_extract(&zeros32, &zeros32);\n" ++
        "    var d1: [u8; 32] = [0; 32];\n" ++
        "    tls13_hkdf_expand_label(&early_s, \"derived\", &empty_h, &mut d1) catch return false;\n" ++
        "    let hs_sec: [u8; 32] = sha256.hkdf_extract(&d1, &shared_sec);\n" ++
        "    var c_hs: [u8; 32] = [0; 32];\n" ++
        "    var s_hs: [u8; 32] = [0; 32];\n" ++
        "    tls13_hkdf_expand_label(&hs_sec, \"c hs traffic\", &hello_h, &mut c_hs) catch return false;\n" ++
        "    tls13_hkdf_expand_label(&hs_sec, \"s hs traffic\", &hello_h, &mut s_hs) catch return false;\n" ++
        "    var s_hs_key: [u8; 32] = [0; 32];\n" ++
        "    var s_hs_iv: [u8; 12] = [0; 12];\n" ++
        "    var c_hs_key: [u8; 32] = [0; 32];\n" ++
        "    var c_hs_iv: [u8; 12] = [0; 12];\n" ++
        "    tls13_hkdf_expand_label(&s_hs, \"key\", &[], &mut s_hs_key) catch return false;\n" ++
        "    tls13_hkdf_expand_label(&s_hs, \"iv\", &[], &mut s_hs_iv) catch return false;\n" ++
        "    tls13_hkdf_expand_label(&c_hs, \"key\", &[], &mut c_hs_key) catch return false;\n" ++
        "    tls13_hkdf_expand_label(&c_hs, \"iv\", &[], &mut c_hs_iv) catch return false;\n\n" ++
        "    var hs_flight = Vec[u8].new();\n" ++
        "    let ee_msg = [8_u8, 0_u8, 0_u8, 2_u8, 0_u8, 0_u8];\n" ++
        "    hs_flight.extend_from_slice(&ee_msg);\n" ++
        "    tr.update(&ee_msg);\n\n" ++
        "    let c_len: usize = leaf_der.len();\n" ++
        "    let list_len: usize = c_len +% 5_usize;\n" ++
        "    let cert_body_len: usize = list_len +% 4_usize;\n" ++
        "    var cert_msg = Vec[u8].with_capacity(4_usize +% cert_body_len);\n" ++
        "    cert_msg.extend_from_slice(&[\n" ++
        "        11_u8,\n" ++
        "        ((cert_body_len >> 16_usize) & 0xFF_usize) as u8,\n" ++
        "        ((cert_body_len >> 8_usize) & 0xFF_usize) as u8,\n" ++
        "        (cert_body_len & 0xFF_usize) as u8,\n" ++
        "        0_u8,\n" ++
        "        ((list_len >> 16_usize) & 0xFF_usize) as u8,\n" ++
        "        ((list_len >> 8_usize) & 0xFF_usize) as u8,\n" ++
        "        (list_len & 0xFF_usize) as u8,\n" ++
        "        ((c_len >> 16_usize) & 0xFF_usize) as u8,\n" ++
        "        ((c_len >> 8_usize) & 0xFF_usize) as u8,\n" ++
        "        (c_len & 0xFF_usize) as u8,\n" ++
        "    ]);\n" ++
        "    cert_msg.extend_from_slice(leaf_der);\n" ++
        "    cert_msg.extend_from_slice(&[0_u8, 0_u8]);\n" ++
        "    hs_flight.extend_from_slice(cert_msg.as_slice());\n" ++
        "    tr.update(cert_msg.as_slice());\n\n" ++
        "    let cv_thash: [u8; 32] = tr.finalize();\n" ++
        "    var cv_input: [u8; 130] = [0x20_u8; 130];\n" ++
        "    let cv_ctx = b\"TLS 1.3, server CertificateVerify\\x00\";\n" ++
        "    var ctx_i: usize = 0;\n" ++
        "    while ctx_i < 34_usize { cv_input[64_usize +% ctx_i] = cv_ctx[ctx_i]; ctx_i += 1_usize; }\n" ++
        "    var h_i: usize = 0;\n" ++
        "    while h_i < 32_usize { cv_input[98_usize +% h_i] = cv_thash[h_i]; h_i += 1_usize; }\n" ++
        "    let cv_sig: [u8; 64] = ed25519.sign(leaf_seed, &cv_input);\n" ++
        "    var cv_msg = Vec[u8].with_capacity(72_usize);\n" ++
        "    cv_msg.extend_from_slice(&[15_u8, 0_u8, 0_u8, 68_u8, 0x08_u8, 0x07_u8, 0x00_u8, 64_u8]);\n" ++
        "    cv_msg.extend_from_slice(&cv_sig);\n" ++
        "    hs_flight.extend_from_slice(cv_msg.as_slice());\n" ++
        "    tr.update(cv_msg.as_slice());\n\n" ++
        "    var s_fin_key: [u8; 32] = [0; 32];\n" ++
        "    tls13_hkdf_expand_label(&s_hs, \"finished\", &[], &mut s_fin_key) catch return false;\n" ++
        "    let s_fin_mac: [u8; 32] = sha256.hmac(&s_fin_key, &tr.finalize());\n" ++
        "    var s_fin_msg: [u8; 36] = [0; 36];\n" ++
        "    s_fin_msg[0] = 20_u8;\n" ++
        "    s_fin_msg[3] = 32_u8;\n" ++
        "    var f_i: usize = 0;\n" ++
        "    while f_i < 32_usize { s_fin_msg[4_usize +% f_i] = s_fin_mac[f_i]; f_i += 1_usize; }\n" ++
        "    hs_flight.extend_from_slice(&s_fin_msg);\n" ++
        "    tr.update(&s_fin_msg);\n" ++
        "    let srv_fin_thash: [u8; 32] = tr.finalize();\n\n" ++
        "    let enc_hs: Vec[u8] = tls13_seal_chacha(&s_hs_key, &s_hs_iv, 0_u64, 22_u8, hs_flight.as_slice());\n" ++
        "    srv_tcp.write_all(enc_hs.as_slice()).await catch return false;\n\n" ++
        "    var d2: [u8; 32] = [0; 32];\n" ++
        "    tls13_hkdf_expand_label(&hs_sec, \"derived\", &empty_h, &mut d2) catch return false;\n" ++
        "    let master_s: [u8; 32] = sha256.hkdf_extract(&d2, &zeros32);\n" ++
        "    var c_ap: [u8; 32] = [0; 32];\n" ++
        "    var s_ap: [u8; 32] = [0; 32];\n" ++
        "    tls13_hkdf_expand_label(&master_s, \"c ap traffic\", &srv_fin_thash, &mut c_ap) catch return false;\n" ++
        "    tls13_hkdf_expand_label(&master_s, \"s ap traffic\", &srv_fin_thash, &mut s_ap) catch return false;\n" ++
        "    var c_app_key: [u8; 32] = [0; 32];\n" ++
        "    var c_app_iv: [u8; 12] = [0; 12];\n" ++
        "    var s_app_key: [u8; 32] = [0; 32];\n" ++
        "    var s_app_iv: [u8; 12] = [0; 12];\n" ++
        "    tls13_hkdf_expand_label(&c_ap, \"key\", &[], &mut c_app_key) catch return false;\n" ++
        "    tls13_hkdf_expand_label(&c_ap, \"iv\", &[], &mut c_app_iv) catch return false;\n" ++
        "    tls13_hkdf_expand_label(&s_ap, \"key\", &[], &mut s_app_key) catch return false;\n" ++
        "    tls13_hkdf_expand_label(&s_ap, \"iv\", &[], &mut s_app_iv) catch return false;\n\n" ++
        "    // Read Client `Finished` ( skipping optional `ChangeCipherSpec` if any ):\n" ++
        "    var cfin_hdr: [u8; 5] = [0; 5];\n" ++
        "    srv_tcp.read_exact(&mut cfin_hdr).await catch return false;\n" ++
        "    let cfin_rlen: usize = ((cfin_hdr[3] as usize) << 8_usize) | (cfin_hdr[4] as usize);\n" ++
        "    var cfin_body = Vec[u8].with_capacity(cfin_rlen);\n" ++
        "    var cf_k: usize = 0;\n" ++
        "    while cf_k < cfin_rlen { cfin_body.push(0_u8); cf_k += 1_usize; }\n" ++
        "    srv_tcp.read_exact(cfin_body.as_mut_slice()).await catch return false;\n" ++
        "    let (cf_ty, cf_len) = tls13_open_chacha(\n" ++
        "        &c_hs_key, &c_hs_iv, 0_u64, cfin_hdr, cfin_body.as_mut_slice(),\n" ++
        "    ) orelse return false;\n" ++
        "    var c_fin_key: [u8; 32] = [0; 32];\n" ++
        "    tls13_hkdf_expand_label(&c_hs, \"finished\", &[], &mut c_fin_key) catch return false;\n" ++
        "    let exp_cfin: [u8; 32] = sha256.hmac(&c_fin_key, &srv_fin_thash);\n" ++
        "    if cf_ty != 22_u8 or cf_len != 36_usize or cfin_body.as_slice()[4..36] != (&exp_cfin)[0..32] {\n" ++
        "        return false;\n" ++
        "    }\n\n" ++
        "    // Read encrypted Client app-data `\"PING-TLS13\"` (`seq = 0`) and reply `\"PONG-TLS13\"` + `close_notify`:\n" ++
        "    var app_hdr: [u8; 5] = [0; 5];\n" ++
        "    srv_tcp.read_exact(&mut app_hdr).await catch return false;\n" ++
        "    let app_rlen: usize = ((app_hdr[3] as usize) << 8_usize) | (app_hdr[4] as usize);\n" ++
        "    var app_body = Vec[u8].with_capacity(app_rlen);\n" ++
        "    var ap_k: usize = 0;\n" ++
        "    while ap_k < app_rlen { app_body.push(0_u8); ap_k += 1_usize; }\n" ++
        "    srv_tcp.read_exact(app_body.as_mut_slice()).await catch return false;\n" ++
        "    let (ap_ty, ap_len) = tls13_open_chacha(\n" ++
        "        &c_app_key, &c_app_iv, 0_u64, app_hdr, app_body.as_mut_slice(),\n" ++
        "    ) orelse return false;\n" ++
        "    if ap_ty != 23_u8 or ap_len != 10_usize or app_body.as_slice()[0..10] != \"PING-TLS13\".as_bytes() {\n" ++
        "        return false;\n" ++
        "    }\n" ++
        "    let pong_rec: Vec[u8] = tls13_seal_chacha(&s_app_key, &s_app_iv, 0_u64, 23_u8, b\"PONG-TLS13\");\n" ++
        "    let alert_rec: Vec[u8] = tls13_seal_chacha(&s_app_key, &s_app_iv, 1_u64, 21_u8, &[1_u8, 0_u8]);\n" ++
        "    srv_tcp.write_all(pong_rec.as_slice()).await catch return false;\n" ++
        "    srv_tcp.write_all(alert_rec.as_slice()).await catch return false;\n" ++
        "    true\n" ++
        "}\n\n" ++
        "async fn is_http_pool_k1_ok(client: &mut Client, orig_port: u16) -> bool {\n" ++
        "    let url1: String = f\"http://127.0.0.1:{orig_port}/k1\";\n" ++
        "    let resp1_init: Response = match client.get(url1.as_str()).await {\n" ++
        "        .Ok(resp_val) => own resp_val,\n" ++
        "        .Err(_) => return false,\n" ++
        "    };\n" ++
        "    var resp1_slot: Response? = .Some(own resp1_init);\n" ++
        "    defer {\n" ++
        "        match resp1_slot {\n" ++
        "            .Some(rem_resp) => rem_resp.close(),\n" ++
        "            .None => {},\n" ++
        "        }\n" ++
        "    }\n" ++
        "    var buf7: [u8; 7] = [0; 7];\n" ++
        "    var n1: usize = 0;\n" ++
        "    if resp1_slot is .Some(&mut resp1_mut) {\n" ++
        "        n1 = resp1_mut.read_body_chunk(&mut buf7).await catch 0_usize;\n" ++
        "    }\n" ++
        "    var done1_opt: Response? = .None;\n" ++
        "    (resp1_slot, done1_opt) = (done1_opt, resp1_slot);\n" ++
        "    match done1_opt {\n" ++
        "        .Some(done_resp) => done_resp.finish_into_pool(&mut client.*).await,\n" ++
        "        .None => {},\n" ++
        "    }\n" ++
        "    n1 == 7_usize and buf7 == b\"pool-1!\".*\n" ++
        "}\n\n" ++
        "async fn is_http_redir_ok(client: &mut Client, orig_port: u16) -> bool {\n" ++
        "    var body_arena = Arena.new(slab_bytes: 4_096_usize);\n" ++
        "    defer body_arena.release();\n" ++
        "    let url_redir: String = f\"http://127.0.0.1:{orig_port}/redir\";\n" ++
        "    let redir_hdrs: [(str, str); 3] = [\n" ++
        "        (\"Authorization\", \"Bearer top-secret\"),\n" ++
        "        (\"Cookie\", \"sid=99\"),\n" ++
        "        (\"X-Safe\", \"keep\"),\n" ++
        "    ];\n" ++
        "    let resp2: Response = match client.get(\n" ++
        "        url_redir.as_str(),\n" ++
        "        extra_headers: &redir_hdrs,\n" ++
        "    ).await {\n" ++
        "        .Ok(resp_val) => own resp_val,\n" ++
        "        .Err(_) => return false,\n" ++
        "    };\n" ++
        "    let body2: &[u8] = resp2.read_body_bounded(&mut body_arena, 64_usize).await catch return false;\n" ++
        "    body2 == \"landed\".as_bytes()\n" ++
        "}\n\n" ++
        "async fn is_http_b3_step_ok(\n" ++
        "    client: &mut Client,\n" ++
        "    orig_port: u16,\n" ++
        "    path_sfx: str,\n" ++
        "    pkg_b3: &[u8; 32],\n" ++
        "    valid_pkg: &[u8],\n" ++
        "    expect_ok: bool,\n" ++
        "    expect_mismatch: bool,\n" ++
        ") -> bool {\n" ++
        "    var sink_vec = make_filled_vec(2_049_usize, 0xDD_u8);\n" ++
        "    var sw = SliceWriter.new(sink_vec.as_mut_slice());\n" ++
        "    var wr: Writer = sw.as_writer();\n" ++
        "    let url_s: String = f\"http://127.0.0.1:{orig_port}{path_sfx}\";\n" ++
        "    let res: u64!HttpError = client.fetch_blake3_verified(url_s.as_str(), pkg_b3, &mut wr).await;\n" ++
        "    if expect_ok {\n" ++
        "        res == .Ok(2_049_u64) and sw.written() == valid_pkg\n" ++
        "    } else if expect_mismatch {\n" ++
        "        res == .Err(.Blake3Mismatch) and sw.position() == 0_u64 and sink_vec.as_slice()[0] == 0xDD_u8\n" ++
        "    } else {\n" ++
        "        (res is .Err(_)) and sw.position() == 0_u64 and sink_vec.as_slice()[0] == 0xDD_u8\n" ++
        "    }\n" ++
        "}\n\n" ++
        "async fn is_http_bao_step_ok(\n" ++
        "    client: &mut Client,\n" ++
        "    orig_port: u16,\n" ++
        "    path_sfx: str,\n" ++
        "    obao_slice: &[u8],\n" ++
        "    pkg_root: &[u8; 32],\n" ++
        "    valid_pkg: &[u8],\n" ++
        "    expect_ok: bool,\n" ++
        ") -> bool {\n" ++
        "    var sink_vec = make_filled_vec(2_049_usize, 0xEE_u8);\n" ++
        "    var sw = SliceWriter.new(sink_vec.as_mut_slice());\n" ++
        "    var wr: Writer = sw.as_writer();\n" ++
        "    let url_s: String = f\"http://127.0.0.1:{orig_port}{path_sfx}\";\n" ++
        "    let res: u64!HttpError = client.fetch_bao_verified(\n" ++
        "        url_s.as_str(), obao_slice, pkg_root, &mut wr,\n" ++
        "    ).await;\n" ++
        "    if expect_ok {\n" ++
        "        res == .Ok(2_049_u64) and sw.written() == valid_pkg\n" ++
        "    } else {\n" ++
        "        res == .Err(.BaoVerifyFailed(.AuthenticationFailed))\n" ++
        "            and sw.position() == 1_024_u64 and sink_vec.as_slice()[1_024] == 0xEE_u8\n" ++
        "    }\n" ++
        "}\n\n" ++
        "pub fn main() -> i32 {\n" ++
        "    let bind_any_lo: SocketAddr = .V4(SocketAddrV4.new(Ipv4Addr.LOCALHOST, 0_u16));\n" ++
        "    let ok_unit_res: unit!IoError = .Ok(());\n" ++
        "    if f\"{ok_unit_res:?}\".is_empty() { return 98; }\n" ++
        "    var score = 0;\n\n" ++
        "    // [1] Live `UdpSocket` loopback (`bind` + `send_to` / `recv_from`) & `TcpStream.connect_host`:\n" ++
        "    let udp_tcp_ok: bool = block_on(async {\n" ++
        "        let udp_ok: bool = {\n" ++
        "            var srv_udp = UdpSocket.bind(bind_any_lo) catch return false;\n" ++
        "            defer srv_udp.close();\n" ++
        "            var cli_udp = UdpSocket.bind(bind_any_lo) catch return false;\n" ++
        "            defer cli_udp.close();\n" ++
        "            let srv_addr: SocketAddr = srv_udp.local_addr() catch return false;\n" ++
        "            let sent_n: usize = cli_udp.send_to(b\"CX-UDP-PING\", srv_addr).await catch 0_usize;\n" ++
        "            var rx_udp: [u8; 32] = [0; 32];\n" ++
        "            let (got_n, from_peer) = srv_udp.recv_from(&mut rx_udp).await\n" ++
        "                catch (0_usize, bind_any_lo);\n" ++
        "            _ = srv_udp.send_to(b\"CX-UDP-PONG\", from_peer).await catch 0_usize;\n" ++
        "            let (pong_n, _) = cli_udp.recv_from(&mut rx_udp).await catch (0_usize, bind_any_lo);\n" ++
        "            sent_n == 11_usize and got_n == 11_usize and pong_n == 11_usize\n" ++
        "                and (&rx_udp)[0..11] == \"CX-UDP-PONG\".as_bytes()\n" ++
        "        };\n" ++
        "        if not udp_ok { return false; }\n\n" ++
        "        let he_port_ch = Channel[u16].with_capacity(1_usize);\n" ++
        "        let he_ch_ref: &Channel[u16] = &he_port_ch;\n" ++
        "        task_group(|grp| {\n" ++
        "            let srv_h = grp.spawn(own async {\n" ++
        "                var he_listener = TcpListener.bind(bind_any_lo) catch {\n" ++
        "                    he_ch_ref.close();\n" ++
        "                    return false;\n" ++
        "                };\n" ++
        "                defer he_listener.close();\n" ++
        "                let bound_port: u16 = (he_listener.local_addr() catch {\n" ++
        "                    he_ch_ref.close();\n" ++
        "                    return false;\n" ++
        "                }).port();\n" ++
        "                if he_ch_ref.try_send(bound_port) is .Err(_) { return false; }\n" ++
        "                let (var acc_s, _) = match he_listener.accept().await {\n" ++
        "                    .Ok(acc_pair) => own acc_pair,\n" ++
        "                    .Err(_) => return false,\n" ++
        "                };\n" ++
        "                defer acc_s.close();\n" ++
        "                var buf4: [u8; 4] = [0; 4];\n" ++
        "                let r_ok: bool = acc_s.read_exact(&mut buf4).await is .Ok(_);\n" ++
        "                let w_ok: bool = acc_s.write_all(b\"ACK!\").await is .Ok(_);\n" ++
        "                r_ok and w_ok and buf4 == b\"SYN!\".*\n" ++
        "            });\n" ++
        "            let cli_h = grp.spawn(own async {\n" ++
        "                let he_port: u16 = he_ch_ref.recv().await catch return false;\n" ++
        "                var cli_stream = match TcpStream.connect_host(\"127.0.0.1\", he_port).await {\n" ++
        "                    .Ok(stream_val) => own stream_val,\n" ++
        "                    .Err(_) => return false,\n" ++
        "                };\n" ++
        "                defer cli_stream.close();\n" ++
        "                let w_ok: bool = cli_stream.write_all(b\"SYN!\").await is .Ok(_);\n" ++
        "                var ack4: [u8; 4] = [0; 4];\n" ++
        "                let r_ok: bool = cli_stream.read_exact(&mut ack4).await is .Ok(_);\n" ++
        "                w_ok and r_ok and ack4 == b\"ACK!\".*\n" ++
        "            });\n" ++
        "            let s_res = srv_h.join().await;\n" ++
        "            let c_res = cli_h.join().await;\n" ++
        "            s_res and c_res\n" ++
        "        }).await\n" ++
        "    });\n" ++
        "    if udp_tcp_ok {\n" ++
        "        score += 1;\n" ++
        "    }\n\n" ++
        "    // [2] Live loopback `cx.http.Client`: keep-alive pool reuse (6 reqs on 1 `accept`),\n" ++
        "    //     cross-origin redirect auth stripping, `fetch_blake3_verified`, & `fetch_bao_verified`:\n" ++
        "    var pkg_data = Vec[u8].with_capacity(2_049_usize);\n" ++
        "    var p_i: usize = 0;\n" ++
        "    while p_i < 2_049_usize {\n" ++
        "        pkg_data.push(((p_i *% 37_usize +% 11_usize) % 251_usize) as u8);\n" ++
        "        p_i += 1_usize;\n" ++
        "    }\n" ++
        "    let pkg_b3: [u8; 32] = blake3.hash(pkg_data.as_slice());\n" ++
        "    var pkg_obao = Vec[u8].new();\n" ++
        "    let pkg_root: [u8; 32] = blake3.encode_obao(pkg_data.as_slice(), &mut pkg_obao);\n" ++
        "    var pkg_tampered = Vec[u8].with_capacity(2_049_usize);\n" ++
        "    pkg_tampered.extend_from_slice(pkg_data.as_slice());\n" ++
        "    pkg_tampered.as_mut_slice()[1_500] ^= 0xFF_u8;\n" ++
        "    let orig_port_ch = Channel[u16].with_capacity(1_usize);\n" ++
        "    let alt_port_ch = Channel[u16].with_capacity(1_usize);\n" ++
        "    let orig_ch_ref: &Channel[u16] = &orig_port_ch;\n" ++
        "    let alt_ch_ref: &Channel[u16] = &alt_port_ch;\n" ++
        "    let valid_pkg_slice: &[u8] = pkg_data.as_slice();\n" ++
        "    let bad_pkg_slice: &[u8] = pkg_tampered.as_slice();\n" ++
        "    let obao_slice: &[u8] = pkg_obao.as_slice();\n" ++
        "    let http_bao_ok: bool = block_on(task_group(|grp| {\n" ++
        "            let orig_srv = grp.spawn(own async {\n" ++
        "                var orig_lis = TcpListener.bind(bind_any_lo) catch {\n" ++
        "                    orig_ch_ref.close();\n" ++
        "                    return false;\n" ++
        "                };\n" ++
        "                defer orig_lis.close();\n" ++
        "                let my_orig_port: u16 = (orig_lis.local_addr() catch {\n" ++
        "                    orig_ch_ref.close();\n" ++
        "                    return false;\n" ++
        "                }).port();\n" ++
        "                let alt_port: u16 = alt_ch_ref.recv().await catch {\n" ++
        "                    orig_ch_ref.close();\n" ++
        "                    return false;\n" ++
        "                };\n" ++
        "                if orig_ch_ref.try_send(my_orig_port) is .Err(_) { return false; }\n" ++
        "                // First `accept()` serves 6 pooled keep-alive requests; second serves truncated EOF:\n" ++
        "                {\n" ++
        "                    let (var conn, _) = match orig_lis.accept().await {\n" ++
        "                        .Ok(acc_pair) => own acc_pair,\n" ++
        "                        .Err(_) => return false,\n" ++
        "                    };\n" ++
        "                    defer conn.close();\n" ++
        "                    let req1: Vec[u8] = read_http_req_wire(&mut conn).await;\n" ++
        "                    if not contains_subslice(req1.as_slice(), b\"GET /k1 \") { return false; }\n" ++
        "                    conn.write_all(\n" ++
        "                        b\"HTTP/1.1 200 OK\\r\\nContent-Length: 7\\r\\nConnection: keep-alive\\r\\n\\r\\npool-1!\",\n" ++
        "                    ).await catch return false;\n\n" ++
        "                    let req2: Vec[u8] = read_http_req_wire(&mut conn).await;\n" ++
        "                    if not contains_subslice(req2.as_slice(), b\"GET /redir \")\n" ++
        "                        or not contains_subslice(req2.as_slice(), b\"Bearer top-secret\")\n" ++
        "                    {\n" ++
        "                        return false;\n" ++
        "                    }\n" ++
        "                    let redir_wire: String =\n" ++
        "                        f\"HTTP/1.1 302 Found\\r\\nLocation: http://127.0.0.1:{alt_port}/landed\\r\\n\";\n" ++
        "                    conn.write_all(redir_wire.as_bytes()).await catch return false;\n" ++
        "                    conn.write_all(b\"Content-Length: 0\\r\\nConnection: keep-alive\\r\\n\\r\\n\").await\n" ++
        "                        catch return false;\n\n" ++
        "                    let req3: Vec[u8] = read_http_req_wire(&mut conn).await;\n" ++
        "                    if not contains_subslice(req3.as_slice(), b\"GET /b3 \") { return false; }\n" ++
        "                    conn.write_all(\n" ++
        "                        b\"HTTP/1.1 200 OK\\r\\nContent-Length: 2049\\r\\nConnection: keep-alive\\r\\n\\r\\n\",\n" ++
        "                    ).await catch return false;\n" ++
        "                    conn.write_all(valid_pkg_slice).await catch return false;\n\n" ++
        "                    let req4: Vec[u8] = read_http_req_wire(&mut conn).await;\n" ++
        "                    if not contains_subslice(req4.as_slice(), b\"GET /bao-ok \") { return false; }\n" ++
        "                    conn.write_all(\n" ++
        "                        b\"HTTP/1.1 200 OK\\r\\nContent-Length: 2049\\r\\nConnection: keep-alive\\r\\n\\r\\n\",\n" ++
        "                    ).await catch return false;\n" ++
        "                    conn.write_all(valid_pkg_slice).await catch return false;\n\n" ++
        "                    let req5: Vec[u8] = read_http_req_wire(&mut conn).await;\n" ++
        "                    if not contains_subslice(req5.as_slice(), b\"GET /bao-bad \") { return false; }\n" ++
        "                    conn.write_all(\n" ++
        "                        b\"HTTP/1.1 200 OK\\r\\nContent-Length: 2049\\r\\nConnection: close\\r\\n\\r\\n\",\n" ++
        "                    ).await catch return false;\n" ++
        "                    conn.write_all(bad_pkg_slice).await catch {};\n" ++
        "                }\n" ++
        "                {\n" ++
        "                    let (var bad_b3_conn, _) = match orig_lis.accept().await {\n" ++
        "                        .Ok(acc_pair) => own acc_pair,\n" ++
        "                        .Err(_) => return false,\n" ++
        "                    };\n" ++
        "                    defer bad_b3_conn.close();\n" ++
        "                    let req6: Vec[u8] = read_http_req_wire(&mut bad_b3_conn).await;\n" ++
        "                    if not contains_subslice(req6.as_slice(), b\"GET /b3-bad \") { return false; }\n" ++
        "                    bad_b3_conn.write_all(\n" ++
        "                        b\"HTTP/1.1 200 OK\\r\\nContent-Length: 2049\\r\\nConnection: close\\r\\n\\r\\n\",\n" ++
        "                    ).await catch return false;\n" ++
        "                    bad_b3_conn.write_all(bad_pkg_slice).await catch {};\n" ++
        "                }\n" ++
        "                let (var trunc_conn, _) = match orig_lis.accept().await {\n" ++
        "                    .Ok(acc_pair) => own acc_pair,\n" ++
        "                    .Err(_) => return false,\n" ++
        "                };\n" ++
        "                defer trunc_conn.close();\n" ++
        "                let req7: Vec[u8] = read_http_req_wire(&mut trunc_conn).await;\n" ++
        "                if not contains_subslice(req7.as_slice(), b\"GET /b3-trunc \") { return false; }\n" ++
        "                trunc_conn.write_all(\n" ++
        "                    b\"HTTP/1.1 200 OK\\r\\nContent-Length: 2049\\r\\nConnection: close\\r\\n\\r\\n\",\n" ++
        "                ).await catch return false;\n" ++
        "                trunc_conn.write_all(valid_pkg_slice[0..500]).await catch {};\n" ++
        "                true\n" ++
        "            });\n" ++
        "            let alt_srv = grp.spawn(own async {\n" ++
        "                var alt_lis = TcpListener.bind(bind_any_lo) catch {\n" ++
        "                    alt_ch_ref.close();\n" ++
        "                    return false;\n" ++
        "                };\n" ++
        "                defer alt_lis.close();\n" ++
        "                let my_alt_port: u16 = (alt_lis.local_addr() catch {\n" ++
        "                    alt_ch_ref.close();\n" ++
        "                    return false;\n" ++
        "                }).port();\n" ++
        "                if alt_ch_ref.try_send(my_alt_port) is .Err(_) { return false; }\n" ++
        "                let (var alt_conn, _) = match alt_lis.accept().await {\n" ++
        "                    .Ok(acc_pair) => own acc_pair,\n" ++
        "                    .Err(_) => return false,\n" ++
        "                };\n" ++
        "                defer alt_conn.close();\n" ++
        "                let r_alt: Vec[u8] = read_http_req_wire(&mut alt_conn).await;\n" ++
        "                let stripped_ok: bool = contains_subslice(r_alt.as_slice(), b\"GET /landed \")\n" ++
        "                    and contains_subslice(r_alt.as_slice(), b\"X-Safe: keep\")\n" ++
        "                    and not contains_subslice(r_alt.as_slice(), b\"top-secret\")\n" ++
        "                    and not contains_subslice(r_alt.as_slice(), b\"sid=99\");\n" ++
        "                alt_conn.write_all(\n" ++
        "                    b\"HTTP/1.1 200 OK\\r\\nContent-Length: 6\\r\\nConnection: close\\r\\n\\r\\nlanded\",\n" ++
        "                ).await catch return false;\n" ++
        "                stripped_ok\n" ++
        "            });\n" ++
        "            let cli_task = grp.spawn_local(own async {\n" ++
        "                let orig_port: u16 = orig_ch_ref.recv().await catch return false;\n" ++
        "                var client = Client.with_roots(CertBundle.new());\n" ++
        "                defer client.close();\n" ++
        "                if not is_http_pool_k1_ok(&mut client, orig_port).await { return false; }\n" ++
        "                if not is_http_redir_ok(&mut client, orig_port).await { return false; }\n" ++
        "                if not is_http_b3_step_ok(\n" ++
        "                    &mut client, orig_port, \"/b3\", &pkg_b3, valid_pkg_slice, true, false,\n" ++
        "                ).await { return false; }\n" ++
        "                if not is_http_bao_step_ok(\n" ++
        "                    &mut client, orig_port, \"/bao-ok\", obao_slice, &pkg_root, valid_pkg_slice, true,\n" ++
        "                ).await { return false; }\n" ++
        "                if not is_http_bao_step_ok(\n" ++
        "                    &mut client, orig_port, \"/bao-bad\", obao_slice, &pkg_root, valid_pkg_slice, false,\n" ++
        "                ).await { return false; }\n" ++
        "                if not is_http_b3_step_ok(\n" ++
        "                    &mut client, orig_port, \"/b3-bad\", &pkg_b3, valid_pkg_slice, false, true,\n" ++
        "                ).await { return false; }\n" ++
        "                is_http_b3_step_ok(\n" ++
        "                    &mut client, orig_port, \"/b3-trunc\", &pkg_b3, valid_pkg_slice, false, false,\n" ++
        "                ).await\n" ++
        "            });\n" ++
        "            let o_ok = orig_srv.join().await;\n" ++
        "            let a_ok = alt_srv.join().await;\n" ++
        "            let c_ok = cli_task.join().await;\n" ++
        "            o_ok and a_ok and c_ok\n" ++
        "        }));\n" ++
        "    if http_bao_ok {\n" ++
        "        score += 2;\n" ++
        "    }\n\n" ++
        "    // [3] Live Loopback TLS 1.3 (`TlsClientStream.connect` + AEAD app data + `close_notify`):\n" ++
        "    let tls_ok: bool = block_on(async {\n" ++
        "        let ca_seed: [u8; 32] = [0x71_u8; 32];\n" ++
        "        let srv_seed: [u8; 32] = [0x72_u8; 32];\n" ++
        "        let ca_der: Vec[u8] = build_loopback_cert(\n" ++
        "            10_u8, \"Loopback Root CA\", \"Loopback Root CA\", &ca_seed, &ca_seed, true, &[],\n" ++
        "        );\n" ++
        "        let srv_der: Vec[u8] = build_loopback_cert(\n" ++
        "            11_u8, \"Loopback Root CA\", \"loopback.corex.test\",\n" ++
        "            &srv_seed, &ca_seed, false, b\"loopback.corex.test\",\n" ++
        "        );\n" ++
        "        var roots = CertBundle.new();\n" ++
        "        roots.add_der(ca_der.as_slice()) catch return false;\n" ++
        "        let tls_port_ch = Channel[u16].with_capacity(1_usize);\n" ++
        "        let tls_ch_ref: &Channel[u16] = &tls_port_ch;\n" ++
        "        let srv_der_slice: &[u8] = srv_der.as_slice();\n" ++
        "        let roots_ref: &CertBundle = &roots;\n" ++
        "        task_group(|grp| {\n" ++
        "            let srv_h = grp.spawn(own async {\n" ++
        "                is_tls13_loopback_server_ok(\n" ++
        "                    tls_ch_ref, bind_any_lo, srv_der_slice, &srv_seed,\n" ++
        "                ).await\n" ++
        "            });\n" ++
        "            let cli_h = grp.spawn(own async {\n" ++
        "                let tls_port: u16 = tls_ch_ref.recv().await catch return false;\n" ++
        "                let tls_addr: SocketAddr = .V4(SocketAddrV4.new(Ipv4Addr.LOCALHOST, tls_port));\n" ++
        "                let raw_tcp: TcpStream = match TcpStream.connect(tls_addr).await {\n" ++
        "                    .Ok(stream_val) => own stream_val,\n" ++
        "                    .Err(_) => return false,\n" ++
        "                };\n" ++
        "                let tls_init: TlsClientStream = match TlsClientStream.connect(\n" ++
        "                    own raw_tcp, \"loopback.corex.test\", roots_ref,\n" ++
        "                ).await {\n" ++
        "                    .Ok(tls_val) => own tls_val,\n" ++
        "                    .Err(_) => return false,\n" ++
        "                };\n" ++
        "                var tls_slot: TlsClientStream? = .Some(own tls_init);\n" ++
        "                defer {\n" ++
        "                    match tls_slot {\n" ++
        "                        .Some(rem_tls) => rem_tls.close_abort(),\n" ++
        "                        .None => {},\n" ++
        "                    }\n" ++
        "                }\n" ++
        "                var wr_ok = false;\n" ++
        "                var pong_buf: [u8; 16] = [0; 16];\n" ++
        "                var rd_n = 999_usize;\n" ++
        "                var eof_n = 999_usize;\n" ++
        "                if tls_slot is .Some(&mut tls_mut) {\n" ++
        "                    wr_ok = tls_mut.write_all(b\"PING-TLS13\").await is .Ok(_);\n" ++
        "                    rd_n = tls_mut.read(&mut pong_buf).await catch 999_usize;\n" ++
        "                    eof_n = tls_mut.read(&mut pong_buf).await catch 999_usize;\n" ++
        "                }\n" ++
        "                var done_tls_opt: TlsClientStream? = .None;\n" ++
        "                (tls_slot, done_tls_opt) = (done_tls_opt, tls_slot);\n" ++
        "                match done_tls_opt {\n" ++
        "                    .Some(done_tls) => { done_tls.close_notify().await catch {}; },\n" ++
        "                    .None => {},\n" ++
        "                }\n" ++
        "                wr_ok and rd_n == 10_usize and (&pong_buf)[0..10] == \"PONG-TLS13\".as_bytes()\n" ++
        "                    and eof_n == 0_usize\n" ++
        "            });\n" ++
        "            let s_ok = srv_h.join().await;\n" ++
        "            let c_ok = cli_h.join().await;\n" ++
        "            s_ok and c_ok\n" ++
        "        }).await\n" ++
        "    });\n" ++
        "    if tls_ok {\n" ++
        "        score += 4;\n" ++
        "    }\n\n" ++
        "    score\n" ++
        "}\n";

    try verifyNativeHostDevAndRelease(
        allocator,
        io,
        "gate2_live_loopback_net_tls_http",
        gate2_src,
        7,
    );
}

// ------------- Gate 3: Negative Safety & Targets --------------

test "test_phase11_std03_gate3_negative_compile_fail_and_5target_sast_strict_matrix" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);

    const std_bundle = try mountStdCoreAndCxIntoDb(allocator, io, &db, 1, null);
    const app_fid = FileId.fromInt(0);

    // [1] Zero-false-positive baseline across `@linear`, `@no_block`, `<= 16 KiB` frames, & `@secret`:
    const valid_baseline_src =
        "use cx.async.{Channel, task_group, yield_now};\n" ++
        "use cx.col.Vec;\n" ++
        "use cx.crypto.Key32;\n" ++
        "use cx.http.{Client, Response};\n" ++
        "use cx.net.{CertBundle, TcpStream, TlsClientStream};\n" ++
        "use cx.sync.Mutex;\n\n" ++
        "@no_block\n" ++
        "pub fn is_clean_no_block(mtx: &Mutex, ch: &Channel[i32]) -> bool {\n" ++
        "    if mtx.try_lock() {\n" ++
        "        mtx.unlock();\n" ++
        "    }\n" ++
        "    ch.try_send(7) == .Ok(())\n" ++
        "}\n\n" ++
        "pub fn clean_linear_consume(\n" ++
        "    tcp: own TcpStream,\n" ++
        "    tls: own TlsClientStream,\n" ++
        "    resp: own Response,\n" ++
        ") {\n" ++
        "    tcp.close();\n" ++
        "    tls.close_abort();\n" ++
        "    resp.close();\n" ++
        "    let cli = Client.with_roots(CertBundle.new());\n" ++
        "    cli.close();\n" ++
        "}\n\n" ++
        "pub async fn clean_async_frame_and_nursery() -> i32 {\n" ++
        "    let key = Key32.from_bytes([0xAB_u8; 32]);\n" ++
        "    var boxed = Vec[u8].with_capacity(32_768_usize);\n" ++
        "    boxed.push(key.as_bytes()[0]);\n" ++
        "    yield_now().await;\n" ++
        "    task_group(|grp| {\n" ++
        "        let child_h = grp.spawn(own async { 41_i32 });\n" ++
        "        child_h.join().await + (boxed.len() as i32)\n" ++
        "    }).await\n" ++
        "}\n";

    _ = try db.setInput(app_fid, valid_baseline_src, .low);
    {
        var base_sink = DiagnosticSink.init(allocator);
        defer base_sink.deinit();
        try collectAllDiagnostics(&db, app_fid, &base_sink);
        if (base_sink.diagnostics.items.len > 0) {
            dumpDiagnostics("gate3_positive_baseline", &base_sink);
        }
        try std.testing.expectEqual(@as(usize, 0), base_sink.diagnostics.items.len);
    }

    // [2] Negative `compile_fail` cases (`E0304`, `E0309`/`E0306`, `E0317`, `E0322`, `E0402`):
    const NegativeCase = struct {
        label: []const u8,
        source: []const u8,
        expected: DiagnosticCode,
        alt_expected: ?DiagnosticCode = null,
        needs_module_compile: bool = false,
    };

    const neg_cases = [_]NegativeCase{
        // `E0304`: dropping `@linear` `TcpStream`, `TlsClientStream`, `Response`, `TaskHandle`, + `?` early exit:
        .{
            .label = "e0304_leak_tcp_stream",
            .source = "use cx.net.TcpStream;\npub fn leak_tcp(stream: own TcpStream) {}\n",
            .expected = .e0304_resource_or_memory_leak,
        },
        .{
            .label = "e0304_leak_tls_stream",
            .source = "use cx.net.TlsClientStream;\npub fn leak_tls(tls: own TlsClientStream) {}\n",
            .expected = .e0304_resource_or_memory_leak,
        },
        .{
            .label = "e0304_leak_http_response",
            .source = "use cx.http.Response;\npub fn leak_resp(resp: own Response) {}\n",
            .expected = .e0304_resource_or_memory_leak,
        },
        .{
            .label = "e0304_leak_task_handle",
            .source = "use cx.async.task_group;\n" ++
                "pub async fn leak_handle() {\n" ++
                "    task_group(|grp| { let _unjoined = grp.spawn(own async { 1_i32 }); }).await;\n" ++
                "}\n",
            .expected = .e0304_resource_or_memory_leak,
            .needs_module_compile = true,
        },
        .{
            .label = "e0304_leak_tcp_across_try_early_return",
            .source = "use cx.io.IoError;\nuse cx.net.TcpStream;\n" ++
                "fn fallible_op() -> i32!IoError { .Err(IoError.from_kind(.Other, op: .Read)) }\n" ++
                "pub fn leak_on_try(stream: own TcpStream) -> i32!IoError {\n" ++
                "    let code: i32 = fallible_op()?;\n" ++
                "    stream.close();\n" ++
                "    .Ok(code)\n" ++
                "}\n",
            .expected = .e0304_resource_or_memory_leak,
        },

        // `E0309` / `E0306`: escaping `TaskHandle` / borrowed state across nursery scope:
        .{
            .label = "e0309_escape_task_handle_from_nursery",
            .source = "use cx.async.task_group;\n" ++
                "pub async fn escape_handle() -> i32 {\n" ++
                "    let escaped = task_group(|grp| {\n" ++
                "        let h = grp.spawn(own async { 9_i32 });\n" ++
                "        h\n" ++
                "    }).await;\n" ++
                "    escaped.join().await\n" ++
                "}\n",
            .expected = .e0309_concurrent_exclusivity_or_escape,
            .alt_expected = .e0306_region_escape_violation,
            .needs_module_compile = true,
        },
        .{
            .label = "e0309_concurrent_mut_borrow_in_nursery",
            .source = "use cx.async.task_group;\n" ++
                "pub async fn race_borrow() -> i32 {\n" ++
                "    var counter: i32 = 0;\n" ++
                "    task_group(|grp| {\n" ++
                "        let h = grp.spawn(async { counter += 1; });\n" ++
                "        counter += 2;\n" ++
                "        h.join().await;\n" ++
                "        counter\n" ++
                "    }).await\n" ++
                "}\n",
            .expected = .e0309_concurrent_exclusivity_or_escape,
            .needs_module_compile = true,
        },

        // `E0317`: `> 16 KiB` (`[u8; 20_000]`) live across `.await` & unboxed recursive `async fn` `.await`:
        .{
            .label = "e0317_jumbo_20kib_frame_across_await",
            .source = "use cx.async.yield_now;\n" ++
                "pub async fn jumbo_frame() -> u8 {\n" ++
                "    let jumbo: [u8; 20_000] = [3_u8; 20_000];\n" ++
                "    yield_now().await;\n" ++
                "    jumbo[0]\n" ++
                "}\n",
            .expected = .e0317_async_inline_frame_exceeded,
            .needs_module_compile = true,
        },
        .{
            .label = "e0317_unboxed_recursive_async_fn_cycle",
            .source = "pub async fn rec_coro(depth: i32) -> i32 {\n" ++
                "    if depth <= 0 { return 0; }\n" ++
                "    rec_coro(depth - 1).await\n" ++
                "}\n",
            .expected = .e0317_async_inline_frame_exceeded,
            .needs_module_compile = true,
        },

        // `E0322`: `@no_block` function calling `cx.sync.Mutex.lock` or `cx.sync.futex.wait`:
        .{
            .label = "e0322_noblock_sync_mutex_lock",
            .source = "use cx.sync.Mutex;\n" ++
                "@no_block\n" ++
                "pub fn bad_nb_lock(mtx: &Mutex) {\n" ++
                "    mtx.lock();\n" ++
                "    mtx.unlock();\n" ++
                "}\n",
            .expected = .e0322_no_block_contract_violation,
        },
        .{
            .label = "e0322_noblock_futex_wait",
            .source = "use cx.atomic.AtomicU32;\nuse cx.sync.futex;\n" ++
                "@no_block\n" ++
                "pub fn bad_nb_futex(word: &AtomicU32) {\n" ++
                "    futex.wait(word, 0_u32);\n" ++
                "}\n",
            .expected = .e0322_no_block_contract_violation,
        },

        // `E0431` & `E0402`: `@secret` `Key32` / `Ed25519SigningKey` rejected in `f"{secret:?}"` and `T: Debug`:
        .{
            .label = "e0431_debug_format_secret_key32",
            .source = "use cx.crypto.Key32;\nuse cx.str.String;\n" ++
                "pub fn leak_key_fmt() -> String {\n" ++
                "    let secret = Key32.from_bytes([0x42_u8; 32]);\n" ++
                "    f\"{secret:?}\"\n" ++
                "}\n",
            .expected = .e0431_invalid_format_specifier,
        },
        .{
            .label = "e0431_debug_format_secret_ed25519_signing_key",
            .source = "use cx.crypto.Ed25519SigningKey;\nuse cx.str.String;\n" ++
                "pub fn leak_ed_fmt() -> String {\n" ++
                "    let secret = Ed25519SigningKey.from_seed([0x24_u8; 32]);\n" ++
                "    f\"{secret:?}\"\n" ++
                "}\n",
            .expected = .e0431_invalid_format_specifier,
        },
        .{
            .label = "e0402_debug_bound_secret_key32",
            .source = "use cx.crypto.Key32;\n" ++
                "fn require_debug[T: Debug](_val: &T) {}\n" ++
                "pub fn leak_key_bound() {\n" ++
                "    let secret = Key32.from_bytes([0x42_u8; 32]);\n" ++
                "    require_debug(&secret);\n" ++
                "}\n",
            .expected = .e0402_unsatisfied_trait_bound,
        },
        .{
            .label = "e0402_debug_bound_secret_ed25519_signing_key",
            .source = "use cx.crypto.Ed25519SigningKey;\n" ++
                "fn require_debug[T: Debug](_val: &T) {}\n" ++
                "pub fn leak_ed_bound() {\n" ++
                "    let secret = Ed25519SigningKey.from_seed([0x24_u8; 32]);\n" ++
                "    require_debug(&secret);\n" ++
                "}\n",
            .expected = .e0402_unsatisfied_trait_bound,
        },

        // `E0403`: unresolved method calls on generic type parameters must never silently lower to error holes:
        .{
            .label = "e0403_unresolved_method_on_unbounded_type_param",
            .source = "pub fn broken_generic[T](val: &mut T) {\n" ++
                "    val.nonexistent_method();\n" ++
                "}\n",
            .expected = .e0403_unresolved_symbol,
        },
        .{
            .label = "e0403_unresolved_method_on_struct_bounded_type_param",
            .source = "use cx.io.{IoError, Writer};\n" ++
                "pub fn broken_writer_bound[W: Writer](sink: &mut W) -> unit!IoError {\n" ++
                "    sink.write_all(b\"x\")\n" ++
                "}\n",
            .expected = .e0403_unresolved_symbol,
        },
    };

    for (neg_cases) |case_item| {
        _ = try db.setInput(app_fid, case_item.source, .low);
        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        if (case_item.needs_module_compile) {
            _ = db.compileModuleArtifact(
                app_fid,
                .{
                    .tier_a_c99 = .{
                        .target = TargetSpec.host(),
                        .is_release_mode = false,
                        .has_line_directives = false,
                    },
                },
                .{
                    .artifact_kind = .source_text,
                    .extra_file_ids = std_bundle.asSlice(),
                    .diagnostic_sink = &sink,
                },
            ) catch {};
            const proj_sink = try db.projectFileDiagnostics(app_fid);
            for (proj_sink.diagnostics.items) |diag_item| {
                _ = try sink.emit(diag_item);
            }
        } else {
            try collectAllDiagnostics(&db, app_fid, &sink);
        }
        const matched = sinkHasCode(&sink, case_item.expected) or
            (if (case_item.alt_expected) |alt_code| sinkHasCode(&sink, alt_code) else false);
        if (!matched) {
            dumpDiagnostics(case_item.label, &sink);
        }
        try std.testing.expect(matched);
    }

    // [3] `E0324` Package Capability Sandbox (`PackageId.fromInt(2)` lacking `net` or `entropy`):
    const CapCase = struct {
        label: []const u8,
        source: []const u8,
        denied_cap_bit: u16,
    };
    const cap_cases = [_]CapCase{
        .{
            .label = "e0324_deny_net_tcp_listener_bind",
            .source = "use cx.net.{Ipv4Addr, SocketAddr, SocketAddrV4, TcpListener};\n" ++
                "pub fn unauthorized_bind() {\n" ++
                "    let addr: SocketAddr = .V4(SocketAddrV4.new(Ipv4Addr.LOCALHOST, 0_u16));\n" ++
                "    if TcpListener.bind(addr) is .Ok(lis) { lis.close(); }\n" ++
                "}\n",
            .denied_cap_bit = (mir_sast.EffectCapabilityMask{ .net = true }).asBits(),
        },
        .{
            .label = "e0324_deny_entropy_csprng_fill",
            .source = "use cx.crypto.csprng;\n" ++
                "pub fn unauthorized_rng() -> bool {\n" ++
                "    var out: [u8; 16] = [0; 16];\n" ++
                "    csprng.fill(&mut out) == .Ok(())\n" ++
                "}\n",
            .denied_cap_bit = (mir_sast.EffectCapabilityMask{ .entropy = true }).asBits(),
        },
    };

    db.setPackageGraphMounted(true);
    const sandbox_pkg = PackageId.fromInt(2);
    const sandbox_fid = FileId.fromInt(900);
    try db.registerPackageRootFile(sandbox_pkg, sandbox_fid);

    for (cap_cases) |cap_case| {
        _ = try db.setInput(sandbox_fid, cap_case.source, .low);
        const allow_bits: u16 = 0x0FFF & ~cap_case.denied_cap_bit;
        try db.setPackageCapPolicy(sandbox_pkg, .{
            .package_name = "untrusted-third-party@0.1.0",
            .policy_span = Span.init(sandbox_fid, 0, 12),
            .allowed_caps = mir_sast.EffectCapabilityMask.fromBits(allow_bits),
            .is_third_party_dependency = true,
            .enforcement_scope = .surface,
        });

        var files_map: std.AutoHashMapUnmanaged(PackageId, []const FileId) = .empty;
        defer files_map.deinit(allocator);
        try files_map.put(allocator, sandbox_pkg, &.{sandbox_fid});

        var cap_sink = DiagnosticSink.init(allocator);
        defer cap_sink.deinit();
        const cap_reports = try db.verifyWorkspaceCapabilitySandbox(
            allocator,
            &.{sandbox_pkg},
            &files_map,
            &.{},
            &cap_sink,
        );
        defer allocator.free(cap_reports);
        if (!sinkHasCode(&cap_sink, .e0324_package_capability_violation)) {
            dumpDiagnostics(cap_case.label, &cap_sink);
        }
        try std.testing.expect(sinkHasCode(&cap_sink, .e0324_package_capability_violation));
    }

    // [4] 5-Target (`x86_64-windows-msvc`, `x86_64-linux-gnu`, `aarch64-linux-gnu`,
    //     `aarch64-macos-none`, `wasm32-wasi`) zero-error / zero-warning `--sast-strict` matrix:
    const cross_app_src =
        "use cx.async.{Channel, SimReactor};\n" ++
        "use cx.crypto.{blake3, csprng, sha256, wyhash};\n" ++
        "use cx.http.{ChunkDecoder, ResponseHead, decode_chunked_step, parse_response_head, parse_url};\n" ++
        "use cx.net.{CertBundle, Ipv4Addr, SocketAddr, tls13_hkdf_expand_label};\n" ++
        "use cx.sync.{Mutex, Once, RwLock, WaitGroup};\n\n" ++
        "pub fn main() -> i32 {\n" ++
        "    let b3 = blake3.hash(b\"cross-target\");\n" ++
        "    let s2 = sha256.hash(&b3);\n" ++
        "    let fp = wyhash.hash128(&s2);\n" ++
        "    var rng_b: [u8; 8] = [0; 8];\n" ++
        "    csprng.fill(&mut rng_b) catch {};\n" ++
        "    let mtx = Mutex.new();\n" ++
        "    let rw = RwLock.new();\n" ++
        "    let once_g = Once.new();\n" ++
        "    let wg = WaitGroup.new();\n" ++
        "    _ = (mtx.try_lock(), rw.try_read_lock(), once_g.is_completed());\n" ++
        "    mtx.unlock();\n" ++
        "    rw.read_unlock();\n" ++
        "    wg.wait();\n" ++
        "    let sim = SimReactor.new(fp.low);\n" ++
        "    let ch = Channel[i32].with_capacity(1_usize);\n" ++
        "    _ = sim.monotonic_ns();\n" ++
        "    if ch.try_send(1) is .Ok(_) {}\n" ++
        "    if Ipv4Addr.parse(\"127.0.0.1\") is .Ok(_) {}\n" ++
        "    if SocketAddr.parse(\"[::1]:443\") is .Ok(_) {}\n" ++
        "    if CertBundle.load_system() is .Ok(_) {}\n" ++
        "    var key16: [u8; 16] = [0; 16];\n" ++
        "    tls13_hkdf_expand_label(&s2, \"key\", &[], &mut key16) catch {};\n" ++
        "    var head: ResponseHead;\n" ++
        "    if parse_response_head(\n" ++
        "        b\"HTTP/1.1 200 OK\\r\\nContent-Length: 0\\r\\n\\r\\n\", .Get, &out head,\n" ++
        "    ) is .Ok(_) {}\n" ++
        "    var dec = ChunkDecoder.new();\n" ++
        "    var out_c: [u8; 4] = [0; 4];\n" ++
        "    if decode_chunked_step(&mut dec, b\"0\\r\\n\\r\\n\", &mut out_c) is .Ok(_) {}\n" ++
        "    if parse_url(\"https://corex.dev/\") is .Ok(_) {}\n" ++
        "    0\n" ++
        "}\n";

    // Slot offsets inside `CX_STDLIB_PATHS` for the 5 new `STD-03` modules:
    const std03_cx_indices = [_]usize{ 1, 3, 6, 10, 14 };
    for (FIVE_TARGET_MATRIX) |target_spec| {
        var target_db = try CompilerDb.init(allocator);
        defer target_db.deinit();
        target_db.setTargetSpec(target_spec);
        target_db.setSastStrict(true);

        const target_bundle = try mountStdCoreAndCxIntoDb(allocator, io, &target_db, 1, null);
        const target_app = FileId.fromInt(0);
        _ = try target_db.setInput(target_app, cross_app_src, .low);

        var target_sink = DiagnosticSink.init(allocator);
        defer target_sink.deinit();

        var std03_lint_fids: [std03_cx_indices.len]FileId = undefined;
        for (std03_cx_indices, 0..) |cx_idx, out_i| {
            std03_lint_fids[out_i] = target_bundle.storage[CORE_MODULE_PATHS.len + cx_idx];
        }
        try target_db.setExplicitLintTargetFiles(&std03_lint_fids);
        for (target_bundle.asSlice()) |fid| {
            _ = try target_db.parseCst(fid);
        }
        for (target_bundle.asSlice()) |fid| {
            _ = try target_db.resolveSignatures(fid);
        }
        for (std03_cx_indices, 0..) |cx_idx, out_i| {
            const proj_sink = try target_db.projectFileDiagnostics(std03_lint_fids[out_i]);
            if (proj_sink.diagnostics.items.len > 0) {
                dumpDiagnostics(CX_STDLIB_PATHS[cx_idx], proj_sink);
            }
            try std.testing.expectEqual(@as(usize, 0), proj_sink.diagnostics.items.len);
        }

        try collectAllDiagnostics(&target_db, target_app, &target_sink);

        if (target_spec.arch == .wasm32) {
            var c99_art = try target_db.compileModuleArtifact(
                target_app,
                .{ .tier_a_c99 = .{ .target = target_spec, .is_release_mode = false, .has_line_directives = false } },
                .{
                    .artifact_kind = .source_text,
                    .extra_file_ids = target_bundle.asSlice(),
                    .diagnostic_sink = &target_sink,
                },
            );
            defer c99_art.deinit(allocator);

            var llvm_art = try target_db.compileModuleArtifact(
                target_app,
                .{ .tier_b_llvm = .{ .target = target_spec, .is_release_mode = false } },
                .{
                    .artifact_kind = .source_text,
                    .extra_file_ids = target_bundle.asSlice(),
                    .diagnostic_sink = &target_sink,
                },
            );
            defer llvm_art.deinit(allocator);

            const expected_wasm_triple = if (target_spec.os == .wasi)
                "wasm32-unknown-wasi"
            else
                "wasm32-unknown-unknown";
            try std.testing.expect(c99_art.emitted_text.len > 0);
            try std.testing.expect(std.mem.indexOf(u8, llvm_art.emitted_text, expected_wasm_triple) != null);
        }

        if (target_sink.diagnostics.items.len > 0) {
            dumpDiagnostics(@tagName(target_spec.os), &target_sink);
        }
        try std.testing.expectEqual(@as(usize, 0), target_sink.diagnostics.items.len);
    }
}

// ------------ STD-03 Security & Parity Regressions ------------

test "test_phase11_std03_regressions_simd128_large_chunk_err_x509_aki_ku_and_http_cl_cap" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const regression_probe_src =
        "/# Phase 11.2b `STD-03` Deterministic 4-Tier Security & Soundness Regression Probe\n" ++
        "/#\n" ++
        "/# Verifies `128 B` `Simd[u64, 16]` lane parity (`@simd_xor`, `@simd_rotl`), `> 64 B` `LargeChunkErr`\n" ++
        "/# propagation in `TaskGroup.for_each_chunk_mut`, X.509v3 leaf `keyUsage.digitalSignature` +\n" ++
        "/# `AKI`/`SKI` binding, and `CWE-789` `Response.read_body_bounded` `Content-Length` pre-alloc cap.\n\n" ++
        "use core.async.{\n" ++
        "    IoSubmission,\n" ++
        "    Reactor,\n" ++
        "    ReactorCtx,\n" ++
        "    ReactorVTable,\n" ++
        "    SIM_OP_CLOSE,\n" ++
        "    SIM_OP_CONNECT,\n" ++
        "    SIM_OP_NET_SOCKET,\n" ++
        "    SIM_OP_NET_SOCKOPT,\n" ++
        "    SIM_OP_READ,\n" ++
        "    SIM_OP_SLEEP_NS,\n" ++
        "    SIM_OP_WRITE,\n" ++
        "    SIM_UNHANDLED_SENTINEL,\n" ++
        "};\n" ++
        "use core.simd.Simd;\n" ++
        "use cx.async.{block_on, task_group};\n" ++
        "use cx.col.Vec;\n" ++
        "use cx.crypto.ed25519;\n" ++
        "use cx.http.{Client, HttpError, Response};\n" ++
        "use cx.mem.{Arena, ArenaCheckpoint};\n" ++
        "use cx.net.{CertBundle, verify_x509_chain};\n\n" ++
        "// ---------------------------------------- TYPES ----------------------------------------\n" ++
        "/| `80 B` (`> 64 B`) error payload testing `TaskGroup.for_each_chunk_mut` error slot lowering.\n" ++
        "@derive(Copy, Equatable, Debug)\n" ++
        "struct LargeChunkErr {\n" ++
        "    /| Ten 64-bit words (`80` bytes total; lanes `8..9` span bytes `64..79`).\n" ++
        "    words: [u64; 10],\n" ++
        "}\n\n" ++
        "/| Typed C-ABI `ReactorVTable` overlay intercepting HTTP client socket I/O in memory.\n" ++
        "@repr(C)\n" ++
        "struct MockHttpReactorVTable {\n" ++
        "    /| Monotonic nanosecond clock hook (`slot 0`).\n" ++
        "    monotonic_ns: (extern \"C\" fn(*mut opaque) -> u64)?,\n" ++
        "    /| Wall-clock Unix epoch nanosecond hook (`slot 1`).\n" ++
        "    wall_epoch_ns: (extern \"C\" fn(*mut opaque) -> i64)?,\n" ++
        "    /| Deterministic PRNG byte-fill hook (`slot 2`).\n" ++
        "    fill_rng: (extern \"C\" fn(*mut opaque, *mut u8, usize) -> i32)?,\n" ++
        "    /| Simulated socket/stream submission hook (`slot 3`).\n" ++
        "    submit_io: (extern \"C\" fn(*mut opaque, *IoSubmission) -> i64)?,\n" ++
        "    /| Unused `cancel_io` slot (`slot 4`).\n" ++
        "    cancel_io: usize,\n" ++
        "    /| Unused `poll_or_park` slot (`slot 5`).\n" ++
        "    poll_or_park: usize,\n" ++
        "    /| Unused `yield_task` slot (`slot 6`).\n" ++
        "    yield_task: usize,\n" ++
        "    /| Unused `buggify_gate` slot (`slot 7`).\n" ++
        "    buggify_gate: usize,\n" ++
        "}\n\n" ++
        "/| In-memory HTTP wire response cursor driving `Client.get` + `Response.read_body_bounded` across 4 tiers.\n" ++
        "@repr(C)\n" ++
        "struct MockHttpWireState {\n" ++
        "    /| Embedded 8-word C-ABI reactor vtable.\n" ++
        "    vtable: MockHttpReactorVTable,\n" ++
        "    /| Virtual monotonic nanosecond timestamp.\n" ++
        "    mono_ns: u64,\n" ++
        "    /| Pointer to active wire response bytes served on `SIM_OP_READ`.\n" ++
        "    wire_ptr: *u8,\n" ++
        "    /| Total byte length of `wire_ptr`.\n" ++
        "    wire_len: usize,\n" ++
        "    /| Current read offset within `wire_ptr` (`wire_len` triggers `0`-byte EOF).\n" ++
        "    read_off: usize,\n" ++
        "}\n\n" ++
        "// -------------------------------------- INTERNALS --------------------------------------\n" ++
        "/| C-ABI `monotonic_ns` hook for `MockHttpWireState`.\n" ++
        "extern \"C\" fn mock_http_mono_ns(ctx_raw: *mut opaque) -> u64 {\n" ++
        "    let state_ptr = ctx_raw as *MockHttpWireState;\n" ++
        "    if state_ptr.is_null() {\n" ++
        "        return 1_000_000_000_u64;\n" ++
        "    }\n" ++
        "    unsafe {\n" ++
        "        state_ptr.*.mono_ns\n" ++
        "    }\n" ++
        "}\n\n" ++
        "/| C-ABI `submit_io` hook serving scripted HTTP wire bytes followed by deterministic `0`-byte EOF.\n" ++
        "extern \"C\" fn mock_http_submit_io(ctx_raw: *mut opaque, sub_ptr: *IoSubmission) -> i64 {\n" ++
        "    let state_ptr = ctx_raw as *mut MockHttpWireState;\n" ++
        "    if state_ptr.is_null() {\n" ++
        "        return SIM_UNHANDLED_SENTINEL;\n" ++
        "    }\n" ++
        "    if sub_ptr.is_null() {\n" ++
        "        return SIM_UNHANDLED_SENTINEL;\n" ++
        "    }\n" ++
        "    let state_ref: &mut MockHttpWireState = unsafe {\n" ++
        "        &mut state_ptr.*\n" ++
        "    };\n" ++
        "    let sub_val: IoSubmission = unsafe {\n" ++
        "        sub_ptr.*\n" ++
        "    };\n" ++
        "    match sub_val.kind {\n" ++
        "        SIM_OP_SLEEP_NS => {\n" ++
        "            state_ref.mono_ns = state_ref.mono_ns +| sub_val.offset_or_ns;\n" ++
        "            0_i64\n" ++
        "        },\n" ++
        "        SIM_OP_NET_SOCKET | SIM_OP_CONNECT | SIM_OP_NET_SOCKOPT | SIM_OP_CLOSE => 0_i64,\n" ++
        "        SIM_OP_WRITE => sub_val.buf_len as i64,\n" ++
        "        SIM_OP_READ => {\n" ++
        "            let dst_ptr: *mut u8 = sub_val.buf_ptr;\n" ++
        "            if dst_ptr.is_null() or sub_val.buf_len == 0_u32 {\n" ++
        "                return 0_i64;\n" ++
        "            }\n" ++
        "            let wire_base: *u8 = state_ref.wire_ptr;\n" ++
        "            if wire_base.is_null() or state_ref.read_off >= state_ref.wire_len {\n" ++
        "                return 0_i64;\n" ++
        "            }\n" ++
        "            let avail: usize = state_ref.wire_len -% state_ref.read_off;\n" ++
        "            let req_cap = sub_val.buf_len as usize;\n" ++
        "            let chunk_n: usize = if avail < req_cap => avail else req_cap;\n" ++
        "            let step_n: usize = if chunk_n > 4_096_usize => 4_096_usize else chunk_n;\n" ++
        "            unsafe {\n" ++
        "                @memcpy(\n" ++
        "                    dst_ptr as *mut opaque,\n" ++
        "                    wire_base.add(state_ref.read_off) as *opaque,\n" ++
        "                    step_n,\n" ++
        "                );\n" ++
        "            }\n" ++
        "            state_ref.read_off = state_ref.read_off +% step_n;\n" ++
        "            step_n as i64\n" ++
        "        },\n" ++
        "        _ => SIM_UNHANDLED_SENTINEL,\n" ++
        "    }\n" ++
        "}\n\n" ++
        "/| [1] Verifies `128 B` `Simd[u64, 16]` `@simd_xor`, `@simd_eq`, `@simd_rotl`, and `@simd_shr` across all 16 lanes.\n" ++
        "fn is_simd_u64x16_parity_ok() -> bool {\n" ++
        "    var vec_a: Simd[u64, 16] = [0_u64; 16];\n" ++
        "    var vec_b: Simd[u64, 16] = [0_u64; 16];\n" ++
        "    var i: usize = 0;\n" ++
        "    while i < 16_usize {\n" ++
        "        let lane_u = i as u64;\n" ++
        "        vec_a[i] = 0x0123_4567_89AB_CDEF_u64 ^ (lane_u *% 0x1111_2222_3333_4445_u64);\n" ++
        "        vec_b[i] = 0xFEDC_BA98_7654_3210_u64 +% (lane_u *% 0x0102_0304_0506_0709_u64);\n" ++
        "        i += 1_usize;\n" ++
        "    }\n" ++
        "    let xored: Simd[u64, 16] = @simd_xor(vec_a, vec_b);\n" ++
        "    let eq_self: Simd[u64, 16] = @simd_eq(xored, xored);\n" ++
        "    let rotated: Simd[u64, 16] = @simd_rotl(xored, 19_u32);\n" ++
        "    let shifted: Simd[u64, 16] = @simd_shr(rotated, 7_u32);\n" ++
        "    var check_i: usize = 0;\n" ++
        "    while check_i < 16_usize {\n" ++
        "        let exp_xor: u64 = vec_a[check_i] ^ vec_b[check_i];\n" ++
        "        let exp_rot: u64 = (exp_xor << 19_u64) | (exp_xor >> 45_u64);\n" ++
        "        let exp_shr: u64 = exp_rot >> 7_u64;\n" ++
        "        if xored[check_i] != exp_xor\n" ++
        "            or eq_self[check_i] != 0xFFFF_FFFF_FFFF_FFFF_u64\n" ++
        "            or rotated[check_i] != exp_rot\n" ++
        "            or shifted[check_i] != exp_shr\n" ++
        "        {\n" ++
        "            return false;\n" ++
        "        }\n" ++
        "        check_i += 1_usize;\n" ++
        "    }\n" ++
        "    rotated[8] != 0_u64 and rotated[15] != 0_u64\n" ++
        "}\n\n" ++
        "/| [2] Verifies `TaskGroup.for_each_chunk_mut` returning `.Err(LargeChunkErr)` (`80 B > 64 B`).\n" ++
        "fn is_large_chunk_err_ok() -> bool {\n" ++
        "    if @size_of[LargeChunkErr]() != 80_usize {\n" ++
        "        return false;\n" ++
        "    }\n" ++
        "    block_on(\n" ++
        "        async {\n" ++
        "            var data: [u64; 8] = [1, 2, 3, 4, 5, 6, 7, 8];\n" ++
        "            let data_slice: &mut [u64] = &mut data;\n" ++
        "            let res: unit!LargeChunkErr = task_group[unit!LargeChunkErr, LargeChunkErr](\n" ++
        "                |grp| -> unit!LargeChunkErr {\n" ++
        "                    grp.for_each_chunk_mut(\n" ++
        "                        data_slice,\n" ++
        "                        2_usize,\n" ++
        "                        |chunk_idx: usize, sub: &mut [u64]| -> unit!LargeChunkErr {\n" ++
        "                            if chunk_idx == 2_usize {\n" ++
        "                                return .Err(\n" ++
        "                                    LargeChunkErr {\n" ++
        "                                        words: [\n" ++
        "                                            0xAA00_u64,\n" ++
        "                                            0xAA01_u64,\n" ++
        "                                            0xAA02_u64,\n" ++
        "                                            0xAA03_u64,\n" ++
        "                                            0xAA04_u64,\n" ++
        "                                            0xAA05_u64,\n" ++
        "                                            0xAA06_u64,\n" ++
        "                                            0xAA07_u64,\n" ++
        "                                            0xDEAD_BEEF_CAFE_0008_u64,\n" ++
        "                                            0xFEED_FACE_1234_0009_u64,\n" ++
        "                                        ],\n" ++
        "                                    },\n" ++
        "                                );\n" ++
        "                            }\n" ++
        "                            if not sub.is_empty() {\n" ++
        "                                sub[0] += 100_u64;\n" ++
        "                            }\n" ++
        "                            .Ok(())\n" ++
        "                        },\n" ++
        "                    )?;\n" ++
        "                    .Ok(())\n" ++
        "                },\n" ++
        "            ).await;\n" ++
        "            match res {\n" ++
        "                .Err(err_payload) => {\n" ++
        "                    err_payload.words[0] == 0xAA00_u64\n" ++
        "                        and err_payload.words[7] == 0xAA07_u64\n" ++
        "                        and err_payload.words[8] == 0xDEAD_BEEF_CAFE_0008_u64\n" ++
        "                        and err_payload.words[9] == 0xFEED_FACE_1234_0009_u64\n" ++
        "                },\n" ++
        "                .Ok(_) => false,\n" ++
        "            }\n" ++
        "        },\n" ++
        "    )\n" ++
        "}\n\n" ++
        "/| Appends DER length bytes (`< 65,536`) to `out`.\n" ++
        "fn push_der_len(out: &mut Vec[u8], len_val: usize, /) {\n" ++
        "    if len_val < 128_usize {\n" ++
        "        out.push(len_val as u8);\n" ++
        "    } else if len_val < 256_usize {\n" ++
        "        out.push(0x81_u8);\n" ++
        "        out.push(len_val as u8);\n" ++
        "    } else {\n" ++
        "        out.push(0x82_u8);\n" ++
        "        out.push(((len_val >> 8_usize) & 0xFF_usize) as u8);\n" ++
        "        out.push((len_val & 0xFF_usize) as u8);\n" ++
        "    }\n" ++
        "}\n\n" ++
        "/| Wraps `content` inside a DER TLV `[tag, len, content…]` appended to `out`.\n" ++
        "fn push_der_tlv(out: &mut Vec[u8], tag: u8, content: &[u8], /) {\n" ++
        "    out.push(tag);\n" ++
        "    push_der_len(out, content.len());\n" ++
        "    out.extend_from_slice(content);\n" ++
        "}\n\n" ++
        "/| Encodes a single `CN=<text>` X.509 `Name` `SEQUENCE`.\n" ++
        "fn build_x509_cn_name(cn_text: str, /) -> Vec[u8] {\n" ++
        "    var attr_seq = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut attr_seq, 0x06_u8, &[0x55_u8, 0x04_u8, 0x03_u8]);\n" ++
        "    push_der_tlv(&mut attr_seq, 0x0C_u8, cn_text.as_bytes());\n" ++
        "    var rdn_set = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut rdn_set, 0x30_u8, attr_seq.as_slice());\n" ++
        "    var name_seq = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut name_seq, 0x31_u8, rdn_set.as_slice());\n" ++
        "    var outer = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut outer, 0x30_u8, name_seq.as_slice());\n" ++
        "    own outer\n" ++
        "}\n\n" ++
        "/| Builds a signed Ed25519 X.509v3 certificate with configurable `keyUsage`, `SKI`, and `AKI`.\n" ++
        "fn build_ku_ski_aki_cert(\n" ++
        "    serial: u8,\n" ++
        "    issuer_cn: str,\n" ++
        "    subject_cn: str,\n" ++
        "    subj_pub: &[u8; 32],\n" ++
        "    issuer_seed: &[u8; 32],\n" ++
        "    is_ca: bool,\n" ++
        "    has_ku: bool,\n" ++
        "    ku_unused_bits: u8,\n" ++
        "    ku_byte: u8,\n" ++
        "    ski_id: &[u8],\n" ++
        "    ski_critical: bool,\n" ++
        "    aki_id: &[u8],\n" ++
        "    aki_critical: bool,\n" ++
        "    /,\n" ++
        ") -> Vec[u8] {\n" ++
        "    let ed_alg: [u8; 7] = [0x30_u8, 0x05_u8, 0x06_u8, 0x03_u8, 0x2B_u8, 0x65_u8, 0x70_u8];\n" ++
        "    var tbs_body = Vec[u8].new();\n" ++
        "    tbs_body.extend_from_slice(&[0xA0_u8, 0x03_u8, 0x02_u8, 0x01_u8, 0x02_u8]);\n" ++
        "    tbs_body.extend_from_slice(&[0x02_u8, 0x01_u8, serial]);\n" ++
        "    tbs_body.extend_from_slice(&ed_alg);\n" ++
        "    let iss_name: Vec[u8] = build_x509_cn_name(issuer_cn);\n" ++
        "    tbs_body.extend_from_slice(iss_name.as_slice());\n" ++
        "    var val_inner = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut val_inner, 0x18_u8, b\"20200101000000Z\");\n" ++
        "    push_der_tlv(&mut val_inner, 0x18_u8, b\"20350101000000Z\");\n" ++
        "    push_der_tlv(&mut tbs_body, 0x30_u8, val_inner.as_slice());\n" ++
        "    let subj_name: Vec[u8] = build_x509_cn_name(subject_cn);\n" ++
        "    tbs_body.extend_from_slice(subj_name.as_slice());\n" ++
        "    var spki_inner = Vec[u8].new();\n" ++
        "    spki_inner.extend_from_slice(&ed_alg);\n" ++
        "    var pk_bits = Vec[u8].with_capacity(33_usize);\n" ++
        "    pk_bits.push(0x00_u8);\n" ++
        "    pk_bits.extend_from_slice(subj_pub);\n" ++
        "    push_der_tlv(&mut spki_inner, 0x03_u8, pk_bits.as_slice());\n" ++
        "    push_der_tlv(&mut tbs_body, 0x30_u8, spki_inner.as_slice());\n\n" ++
        "    var exts_inner = Vec[u8].new();\n" ++
        "    if is_ca {\n" ++
        "        exts_inner.extend_from_slice(&[\n" ++
        "            0x30_u8, 0x0F_u8, 0x06_u8, 0x03_u8, 0x55_u8, 0x1D_u8, 0x13_u8,\n" ++
        "            0x01_u8, 0x01_u8, 0xFF_u8, 0x04_u8, 0x05_u8, 0x30_u8, 0x03_u8, 0x01_u8, 0x01_u8, 0xFF_u8,\n" ++
        "        ]);\n" ++
        "    } else {\n" ++
        "        exts_inner.extend_from_slice(&[\n" ++
        "            0x30_u8, 0x09_u8, 0x06_u8, 0x03_u8, 0x55_u8, 0x1D_u8, 0x13_u8,\n" ++
        "            0x04_u8, 0x02_u8, 0x30_u8, 0x00_u8,\n" ++
        "        ]);\n" ++
        "        var gn_item = Vec[u8].new();\n" ++
        "        push_der_tlv(&mut gn_item, 0x82_u8, b\"api.example.com\");\n" ++
        "        var gn_seq = Vec[u8].new();\n" ++
        "        push_der_tlv(&mut gn_seq, 0x30_u8, gn_item.as_slice());\n" ++
        "        var san_ext = Vec[u8].new();\n" ++
        "        push_der_tlv(&mut san_ext, 0x06_u8, &[0x55_u8, 0x1D_u8, 0x11_u8]);\n" ++
        "        push_der_tlv(&mut san_ext, 0x04_u8, gn_seq.as_slice());\n" ++
        "        push_der_tlv(&mut exts_inner, 0x30_u8, san_ext.as_slice());\n" ++
        "    }\n" ++
        "    if has_ku {\n" ++
        "        var ku_val = Vec[u8].new();\n" ++
        "        push_der_tlv(&mut ku_val, 0x03_u8, &[ku_unused_bits, ku_byte]);\n" ++
        "        var ku_ext = Vec[u8].new();\n" ++
        "        push_der_tlv(&mut ku_ext, 0x06_u8, &[0x55_u8, 0x1D_u8, 0x0F_u8]);\n" ++
        "        ku_ext.extend_from_slice(&[0x01_u8, 0x01_u8, 0xFF_u8]);\n" ++
        "        push_der_tlv(&mut ku_ext, 0x04_u8, ku_val.as_slice());\n" ++
        "        push_der_tlv(&mut exts_inner, 0x30_u8, ku_ext.as_slice());\n" ++
        "    }\n" ++
        "    if not ski_id.is_empty() {\n" ++
        "        var ski_val = Vec[u8].new();\n" ++
        "        push_der_tlv(&mut ski_val, 0x04_u8, ski_id);\n" ++
        "        var ski_ext = Vec[u8].new();\n" ++
        "        push_der_tlv(&mut ski_ext, 0x06_u8, &[0x55_u8, 0x1D_u8, 0x0E_u8]);\n" ++
        "        if ski_critical {\n" ++
        "            ski_ext.extend_from_slice(&[0x01_u8, 0x01_u8, 0xFF_u8]);\n" ++
        "        }\n" ++
        "        push_der_tlv(&mut ski_ext, 0x04_u8, ski_val.as_slice());\n" ++
        "        push_der_tlv(&mut exts_inner, 0x30_u8, ski_ext.as_slice());\n" ++
        "    }\n" ++
        "    if not aki_id.is_empty() {\n" ++
        "        var aki_key_id = Vec[u8].new();\n" ++
        "        push_der_tlv(&mut aki_key_id, 0x80_u8, aki_id);\n" ++
        "        var aki_seq = Vec[u8].new();\n" ++
        "        push_der_tlv(&mut aki_seq, 0x30_u8, aki_key_id.as_slice());\n" ++
        "        var aki_ext = Vec[u8].new();\n" ++
        "        push_der_tlv(&mut aki_ext, 0x06_u8, &[0x55_u8, 0x1D_u8, 0x23_u8]);\n" ++
        "        if aki_critical {\n" ++
        "            aki_ext.extend_from_slice(&[0x01_u8, 0x01_u8, 0xFF_u8]);\n" ++
        "        }\n" ++
        "        push_der_tlv(&mut aki_ext, 0x04_u8, aki_seq.as_slice());\n" ++
        "        push_der_tlv(&mut exts_inner, 0x30_u8, aki_ext.as_slice());\n" ++
        "    }\n\n" ++
        "    var exts_seq = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut exts_seq, 0x30_u8, exts_inner.as_slice());\n" ++
        "    push_der_tlv(&mut tbs_body, 0xA3_u8, exts_seq.as_slice());\n\n" ++
        "    var tbs_der = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut tbs_der, 0x30_u8, tbs_body.as_slice());\n" ++
        "    let sig64: [u8; 64] = ed25519.sign(issuer_seed, tbs_der.as_slice());\n\n" ++
        "    var cert_inner = Vec[u8].new();\n" ++
        "    cert_inner.extend_from_slice(tbs_der.as_slice());\n" ++
        "    cert_inner.extend_from_slice(&ed_alg);\n" ++
        "    var sig_bits = Vec[u8].with_capacity(65_usize);\n" ++
        "    sig_bits.push(0x00_u8);\n" ++
        "    sig_bits.extend_from_slice(&sig64);\n" ++
        "    push_der_tlv(&mut cert_inner, 0x03_u8, sig_bits.as_slice());\n\n" ++
        "    var full_cert = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut full_cert, 0x30_u8, cert_inner.as_slice());\n" ++
        "    own full_cert\n" ++
        "}\n\n" ++
        "/| [3] Verifies leaf `keyUsage.digitalSignature` enforcement and `AKI` -> `SKI` binding / criticality.\n" ++
        "fn is_x509_ku_and_aki_ski_ok() -> bool {\n" ++
        "    let root_seed_a: [u8; 32] = [0x41_u8; 32];\n" ++
        "    let root_seed_b: [u8; 32] = [0x42_u8; 32];\n" ++
        "    let inter_seed: [u8; 32] = [0x43_u8; 32];\n" ++
        "    let leaf_seed: [u8; 32] = [0x44_u8; 32];\n" ++
        "    let root_pub_a: [u8; 32] = ed25519.public_key_from_seed(&root_seed_a);\n" ++
        "    let root_pub_b: [u8; 32] = ed25519.public_key_from_seed(&root_seed_b);\n" ++
        "    let inter_pub: [u8; 32] = ed25519.public_key_from_seed(&inter_seed);\n" ++
        "    let leaf_pub: [u8; 32] = ed25519.public_key_from_seed(&leaf_seed);\n\n" ++
        "    let ski_root_a: [u8; 4] = [0xAA, 0x01, 0x02, 0x03];\n" ++
        "    let ski_root_b: [u8; 4] = [0xBB, 0x01, 0x02, 0x03];\n" ++
        "    let ski_inter: [u8; 4] = [0xCC, 0x04, 0x05, 0x06];\n" ++
        "    let bad_aki: [u8; 4] = [0xFF, 0xEE, 0xDD, 0xCC];\n\n" ++
        "    // Two roots sharing Subject DN (`CN=CoreX Shared Root`), distinguished by `SKI`:\n" ++
        "    let root_a = build_ku_ski_aki_cert(\n" ++
        "        1_u8, \"CoreX Shared Root\", \"CoreX Shared Root\", &root_pub_a, &root_seed_a,\n" ++
        "        true, true, 1_u8, 0x06_u8, &ski_root_a, false, &[], false,\n" ++
        "    );\n" ++
        "    let root_b = build_ku_ski_aki_cert(\n" ++
        "        2_u8, \"CoreX Shared Root\", \"CoreX Shared Root\", &root_pub_b, &root_seed_b,\n" ++
        "        true, true, 1_u8, 0x06_u8, &ski_root_b, false, &[], false,\n" ++
        "    );\n" ++
        "    let inter_ok = build_ku_ski_aki_cert(\n" ++
        "        3_u8, \"CoreX Shared Root\", \"CoreX Inter\", &inter_pub, &root_seed_b,\n" ++
        "        true, true, 1_u8, 0x06_u8, &ski_inter, false, &ski_root_b, false,\n" ++
        "    );\n" ++
        "    let leaf_digsig = build_ku_ski_aki_cert(\n" ++
        "        4_u8, \"CoreX Inter\", \"api.example.com\", &leaf_pub, &inter_seed,\n" ++
        "        false, true, 7_u8, 0x80_u8, &[], false, &ski_inter, false,\n" ++
        "    );\n" ++
        "    let leaf_enc_only = build_ku_ski_aki_cert(\n" ++
        "        5_u8, \"CoreX Inter\", \"api.example.com\", &leaf_pub, &inter_seed,\n" ++
        "        false, true, 5_u8, 0x20_u8, &[], false, &ski_inter, false,\n" ++
        "    );\n" ++
        "    let leaf_certsign_only = build_ku_ski_aki_cert(\n" ++
        "        6_u8, \"CoreX Inter\", \"api.example.com\", &leaf_pub, &inter_seed,\n" ++
        "        false, true, 2_u8, 0x04_u8, &[], false, &ski_inter, false,\n" ++
        "    );\n" ++
        "    let leaf_bad_inter_aki = build_ku_ski_aki_cert(\n" ++
        "        7_u8, \"CoreX Inter\", \"api.example.com\", &leaf_pub, &inter_seed,\n" ++
        "        false, true, 7_u8, 0x80_u8, &[], false, &bad_aki, false,\n" ++
        "    );\n" ++
        "    let leaf_bad_root_aki = build_ku_ski_aki_cert(\n" ++
        "        8_u8, \"CoreX Shared Root\", \"api.example.com\", &leaf_pub, &root_seed_b,\n" ++
        "        false, true, 7_u8, 0x80_u8, &[], false, &ski_root_a, false,\n" ++
        "    );\n" ++
        "    let leaf_crit_ski = build_ku_ski_aki_cert(\n" ++
        "        9_u8, \"CoreX Inter\", \"api.example.com\", &leaf_pub, &inter_seed,\n" ++
        "        false, true, 7_u8, 0x80_u8, &ski_inter, true, &[], false,\n" ++
        "    );\n" ++
        "    let leaf_crit_aki = build_ku_ski_aki_cert(\n" ++
        "        10_u8, \"CoreX Inter\", \"api.example.com\", &leaf_pub, &inter_seed,\n" ++
        "        false, true, 7_u8, 0x80_u8, &[], false, &ski_inter, true,\n" ++
        "    );\n\n" ++
        "    var roots_both = CertBundle.new();\n" ++
        "    roots_both.add_der(root_a.as_slice()) catch return false;\n" ++
        "    roots_both.add_der(root_b.as_slice()) catch return false;\n\n" ++
        "    var roots_only_a = CertBundle.new();\n" ++
        "    roots_only_a.add_der(root_a.as_slice()) catch return false;\n\n" ++
        "    var roots_only_b = CertBundle.new();\n" ++
        "    roots_only_b.add_der(root_b.as_slice()) catch return false;\n\n" ++
        "    let now_ts = 1_750_000_000_i64;\n" ++
        "    let chain_ok: [&[u8]; 2] = [leaf_digsig.as_slice(), inter_ok.as_slice()];\n" ++
        "    let chain_enc: [&[u8]; 2] = [leaf_enc_only.as_slice(), inter_ok.as_slice()];\n" ++
        "    let chain_cs: [&[u8]; 2] = [leaf_certsign_only.as_slice(), inter_ok.as_slice()];\n" ++
        "    let chain_bad_inter: [&[u8]; 2] = [leaf_bad_inter_aki.as_slice(), inter_ok.as_slice()];\n" ++
        "    let chain_bad_root: [&[u8]; 1] = [leaf_bad_root_aki.as_slice()];\n" ++
        "    let chain_crit_ski: [&[u8]; 2] = [leaf_crit_ski.as_slice(), inter_ok.as_slice()];\n" ++
        "    let chain_crit_aki: [&[u8]; 2] = [leaf_crit_aki.as_slice(), inter_ok.as_slice()];\n\n" ++
        "    verify_x509_chain(&chain_ok, \"api.example.com\", &roots_both, now_ts) == .Ok(())\n" ++
        "        and verify_x509_chain(&chain_ok, \"api.example.com\", &roots_only_a, now_ts) == .Err(.CertUntrustedRoot)\n" ++
        "        and verify_x509_chain(&chain_enc, \"api.example.com\", &roots_both, now_ts) == .Err(.CertUntrustedRoot)\n" ++
        "        and verify_x509_chain(&chain_cs, \"api.example.com\", &roots_both, now_ts) == .Err(.CertUntrustedRoot)\n" ++
        "        and verify_x509_chain(&chain_bad_inter, \"api.example.com\", &roots_both, now_ts) == .Err(.CertUntrustedRoot)\n" ++
        "        and verify_x509_chain(&chain_bad_root, \"api.example.com\", &roots_only_b, now_ts) == .Err(.CertUntrustedRoot)\n" ++
        "        and verify_x509_chain(&chain_bad_root, \"api.example.com\", &roots_both, now_ts) == .Err(.CertSignatureInvalid)\n" ++
        "        and verify_x509_chain(&chain_crit_ski, \"api.example.com\", &roots_both, now_ts) == .Err(.CertUntrustedRoot)\n" ++
        "        and verify_x509_chain(&chain_crit_aki, \"api.example.com\", &roots_both, now_ts) == .Err(.CertUntrustedRoot)\n" ++
        "}\n\n" ++
        "/| [4] Verifies `Response.read_body_bounded` caps upfront `Content-Length` pre-allocation (`CWE-789`).\n" ++
        "fn is_http_cl_prealloc_cap_ok() -> bool {\n" ++
        "    let spoof_wire: &[u8] = b\"HTTP/1.1 200 OK\\r\\nContent-Length: 50000000\\r\\n\\r\\n\";\n" ++
        "    var mock = MockHttpWireState {\n" ++
        "        vtable: MockHttpReactorVTable {\n" ++
        "            monotonic_ns: .Some(mock_http_mono_ns),\n" ++
        "            wall_epoch_ns: .None,\n" ++
        "            fill_rng: .None,\n" ++
        "            submit_io: .Some(mock_http_submit_io),\n" ++
        "            cancel_io: 0_usize,\n" ++
        "            poll_or_park: 0_usize,\n" ++
        "            yield_task: 0_usize,\n" ++
        "            buggify_gate: 0_usize,\n" ++
        "        },\n" ++
        "        mono_ns: 1_000_000_000_u64,\n" ++
        "        wire_ptr: spoof_wire.as_ptr(),\n" ++
        "        wire_len: spoof_wire.len(),\n" ++
        "        read_off: 0_usize,\n" ++
        "    };\n" ++
        "    let reactor_handle = Reactor { vtable: (&raw mock.vtable) as *ReactorVTable };\n" ++
        "    let reactor_ctx = ReactorCtx { state: (&raw mut mock) as *mut opaque };\n\n" ++
        "    let spoof_eof_ok: bool = with context.reactor = reactor_handle {\n" ++
        "        with context.reactor_ctx = reactor_ctx {\n" ++
        "            block_on(\n" ++
        "                async {\n" ++
        "                    var body_arena = Arena.new(slab_bytes: 65_536_usize);\n" ++
        "                    defer body_arena.release();\n" ++
        "                    let cp_before: ArenaCheckpoint = body_arena.checkpoint();\n\n" ++
        "                    var client = Client.with_roots(CertBundle.new());\n" ++
        "                    defer client.close();\n\n" ++
        "                    let resp: Response = match client.get(\"http://127.0.0.1:8080/spoof-cl\").await {\n" ++
        "                        .Ok(got_resp) => own got_resp,\n" ++
        "                        .Err(_) => return false,\n" ++
        "                    };\n" ++
        "                    let max_limit: usize = 64_usize * 1_024_usize * 1_024_usize;\n" ++
        "                    let body_res: &[u8]!HttpError = resp.read_body_bounded(&mut body_arena, max_limit).await;\n" ++
        "                    let is_eof_err: bool = match body_res {\n" ++
        "                        .Err(.Io(io_err)) => io_err.kind() == .UnexpectedEof,\n" ++
        "                        _ => false,\n" ++
        "                    };\n" ++
        "                    let arena_under_256k: bool = body_arena.bypass_head.is_null()\n" ++
        "                        and (body_arena.used_offset as usize) < 262_144_usize\n" ++
        "                        and body_arena.checkpoint() == cp_before;\n" ++
        "                    is_eof_err and arena_under_256k\n" ++
        "                },\n" ++
        "            )\n" ++
        "        }\n" ++
        "    };\n" ++
        "    if not spoof_eof_ok {\n" ++
        "        return false;\n" ++
        "    }\n\n" ++
        "    // Verify a valid `70,000 B` (`> 64 KiB`) `Content-Length` body streams and completes cleanly:\n" ++
        "    let hdr_70k: &[u8] = b\"HTTP/1.1 200 OK\\r\\nContent-Length: 70000\\r\\n\\r\\n\";\n" ++
        "    var full_70k = Vec[u8].with_capacity(hdr_70k.len() +% 70_000_usize);\n" ++
        "    full_70k.extend_from_slice(hdr_70k);\n" ++
        "    var b_idx: usize = 0;\n" ++
        "    while b_idx < 70_000_usize {\n" ++
        "        full_70k.push(((b_idx *% 31_usize) & 0xFF_usize) as u8);\n" ++
        "        b_idx += 1_usize;\n" ++
        "    }\n" ++
        "    mock.wire_ptr = full_70k.as_slice().as_ptr();\n" ++
        "    mock.wire_len = full_70k.len();\n" ++
        "    mock.read_off = 0_usize;\n\n" ++
        "    let reactor_handle2 = Reactor { vtable: (&raw mock.vtable) as *ReactorVTable };\n" ++
        "    let reactor_ctx2 = ReactorCtx { state: (&raw mut mock) as *mut opaque };\n" ++
        "    with context.reactor = reactor_handle2 {\n" ++
        "        with context.reactor_ctx = reactor_ctx2 {\n" ++
        "            block_on(\n" ++
        "                async {\n" ++
        "                    var body_arena = Arena.new(slab_bytes: 65_536_usize);\n" ++
        "                    defer body_arena.release();\n" ++
        "                    var client = Client.with_roots(CertBundle.new());\n" ++
        "                    defer client.close();\n" ++
        "                    let resp: Response = match client.get(\"http://127.0.0.1:8080/ok-70k\").await {\n" ++
        "                        .Ok(got_resp) => own got_resp,\n" ++
        "                        .Err(_) => return false,\n" ++
        "                    };\n" ++
        "                    let body_bytes: &[u8] = resp\n" ++
        "                        .read_body_bounded(&mut body_arena, 1_048_576_usize).await\n" ++
        "                        catch return false;\n" ++
        "                    body_bytes.len() == 70_000_usize\n" ++
        "                        and body_bytes[0] == 0_u8\n" ++
        "                        and body_bytes[69_999] == (((69_999_usize *% 31_usize) & 0xFF_usize) as u8)\n" ++
        "                },\n" ++
        "            )\n" ++
        "        }\n" ++
        "    }\n" ++
        "}\n\n" ++
        "// ------------------------------------- PUBLIC API --------------------------------------\n" ++
        "/| Runs all four `STD-03` security and parity regression checks, returning `15` (`1 | 2 | 4 | 8`).\n" ++
        "pub fn run_std03_regressions() -> i32 {\n" ++
        "    var mask: i32 = 0;\n" ++
        "    if is_simd_u64x16_parity_ok() {\n" ++
        "        mask |= 1;\n" ++
        "    }\n" ++
        "    if is_large_chunk_err_ok() {\n" ++
        "        mask |= 2;\n" ++
        "    }\n" ++
        "    if is_x509_ku_and_aki_ski_ok() {\n" ++
        "        mask |= 4;\n" ++
        "    }\n" ++
        "    if is_http_cl_prealloc_cap_ok() {\n" ++
        "        mask |= 8;\n" ++
        "    }\n" ++
        "    mask\n" ++
        "}\n";

    const regression_app_src =
        "pub fn main() -> i32 {\n" ++
        "    cx.__std03_probe.run_std03_regressions()\n" ++
        "}\n";

    try verifyFourTierDevAndRelease(
        allocator,
        io,
        "std03_security_and_parity_regressions",
        regression_app_src,
        regression_probe_src,
        15,
    );
}
