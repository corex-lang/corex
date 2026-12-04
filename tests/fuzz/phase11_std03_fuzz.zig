//! Phase 11.2b (`STD-03` §4) Deterministic Structure-Aware Fuzzing Suite – Parsers & Bao
//!
//! Exercises deterministic SplitMix64 seed-corpus mutation, round-trip equivalence, and fail-closed
//! rejection invariants across `stdlib/cx/{crypto,net,http}.cx` over all 4 execution tiers:
//! - `cx.net` addresses: 350+ structured and byte-mutated `Ipv4Addr`, `Ipv6Addr`, `IpAddr`, and
//!   `SocketAddr` inputs verifying `Display -> parse` round-trips and SSRF leading-zero rejections,
//! - `cx.net` X.509v3: 240+ DER tag/length/signature/SAN/truncation mutations on a 3-certificate
//!   Ed25519 chain verifying zero panics/OOB/hangs and zero false-positive signature acceptances,
//! - `cx.http`: 300+ adversarial `parse_response_head` buffers (asserting in-bounds `Span16` slices),
//!   300+ random-split + mutated `decode_chunked_step` streams, and 250+ mutated `parse_url` cases,
//! - `cx.crypto.blake3.BaoVerifier`: 220+ mutated `.obao` headers, parent CVs, truncations, and leaf
//!   payload bit-flips asserting zero panics and zero unauthenticated writes into `out_plain`.
//!
//! Every PRNG stream uses a fixed deterministic SplitMix64 seed so any divergence reproduces 100%.

const std = @import("std");
const builtin = @import("builtin");
const corex = @import("corex");

const FileId = corex.FileId;
const CompilerDb = corex.CompilerDb;
const DiagnosticSink = corex.DiagnosticSink;
const TargetSpec = corex.TargetSpec;

// ---------------------------------------- TYPES ----------------------------------------

/// Mounted `FileId` handles for `core/**/*.cx`, `stdlib/cx/*.cx`, and `cx.__std03_fuzz_probe`.
const FuzzStdBundle = struct {
    /// Fixed storage for `31` mounted `FileId`s (`14` `core` + `16` `cx` + `1` probe).
    storage: [CORE_MODULE_PATHS.len + CX_STDLIB_PATHS.len + 1]FileId = undefined,
    /// Active `FileId` count (`31`).
    count: usize = 0,
    /// `FileId` of `stdlib/cx/__std03_fuzz_probe.cx`.
    probe_fid: FileId = .none,

    /// Returns the active slice of mounted `FileId`s for `extra_file_ids`.
    fn asSlice(self: *const FuzzStdBundle) []const FileId {
        return self.storage[0..self.count];
    }
};

// --------------------------------------- CONSTS ----------------------------------------

/// Canonical Stage-1 `core` source file paths (`14` files).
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

/// Monotonic atomic counter guaranteeing collision-free `.zig-cache/std03_fuzz_tmp_*` directories.
var next_fuzz_tmp_seq: std.atomic.Value(u32) = .init(1);

// -------------------------------------- INTERNALS --------------------------------------

// --------------- CompilerDb Mounting & Helpers ----------------

/// Normalizes CRLF line endings in `raw_bytes` to LF.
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

/// Mounts `core`, `stdlib/cx`, and `probe_src` (`cx.__std03_fuzz_probe`) into `db`.
fn mountStdAndFuzzProbeIntoDb(
    allocator: std.mem.Allocator,
    io: std.Io,
    db: *CompilerDb,
    base_file_id: u32,
    probe_src: []const u8,
) !FuzzStdBundle {
    var bundle: FuzzStdBundle = .{};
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

        if (i == 0) {
            const augmented_mod = try std.fmt.allocPrint(
                allocator,
                "{s}\npub mod __std03_fuzz_probe;\n",
                .{norm_bytes},
            );
            defer allocator.free(augmented_mod);
            _ = try db.setInput(fid, augmented_mod, .high);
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

    const probe_idx = CORE_MODULE_PATHS.len + CX_STDLIB_PATHS.len;
    const probe_fid = FileId.fromInt(base_file_id + @as(u32, @intCast(probe_idx)));
    bundle.storage[probe_idx] = probe_fid;
    bundle.probe_fid = probe_fid;
    bundle.count = probe_idx + 1;
    try db.setFilePackageId(probe_fid, .std_core);
    try db.setFilePath(probe_fid, "stdlib/cx/__std03_fuzz_probe.cx");
    _ = try db.setInput(probe_fid, probe_src, .low);
    try db.bindExternalModule(cx_mod_fid, "__std03_fuzz_probe", probe_fid);
    return bundle;
}

/// Runs `probe_src` across all 4 `diff_oracle` tiers and expects `expected_rc` with zero diagnostics.
fn runFuzzProbeFourTier(
    allocator: std.mem.Allocator,
    io: std.Io,
    label: []const u8,
    probe_src: []const u8,
    expected_rc: i64,
) !void {
    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    const bundle = try mountStdAndFuzzProbeIntoDb(allocator, io, &db, 10, probe_src);

    const app_fid = FileId.fromInt(0);
    _ = try db.setInput(
        app_fid,
        "pub fn main() -> i32 {\n    cx.__std03_fuzz_probe.run_fuzz()\n}\n",
        .low,
    );

    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();
    for ([_]FileId{ app_fid, bundle.probe_fid }) |check_fid| {
        const parsed = try db.parseCst(check_fid);
        for (parsed.diagnostics.diagnostics.items) |diag_item| {
            _ = try sink.emit(diag_item);
        }
        _ = try db.resolveSignatures(check_fid);
        if (db.getSignatureDiagnostics(check_fid)) |sig_sink| {
            for (sig_sink.diagnostics.items) |diag_item| {
                _ = try sink.emit(diag_item);
            }
        }
        const tree = try db.extractItemTree(check_fid);
        const def_ids = try db.allocator.alloc(corex.DefId, tree.entries.len);
        defer db.allocator.free(def_ids);
        for (tree.entries, 0..) |entry, i| {
            def_ids[i] = entry.def_id;
        }
        for (def_ids) |def_id| {
            _ = try db.typecheckBody(def_id);
            if (db.getBodyDiagnostics(def_id)) |body_sink| {
                for (body_sink.diagnostics.items) |diag_item| {
                    _ = try sink.emit(diag_item);
                }
            }
            _ = try db.verifySastMir(def_id);
            if (db.getSastDiagnostics(def_id)) |sast_sink| {
                for (sast_sink.diagnostics.items) |diag_item| {
                    _ = try sink.emit(diag_item);
                }
            }
        }
    }
    if (sink.diagnostics.items.len > 0) {
        for (sink.diagnostics.items) |diag_item| {
            std.debug.print("[{s}] {s}: {s}\n", .{ label, @tagName(diag_item.code), diag_item.message });
        }
    }
    try std.testing.expectEqual(@as(usize, 0), sink.diagnostics.items.len);

    var vm_sink = DiagnosticSink.init(allocator);
    defer vm_sink.deinit();
    var report = try corex.runFourTierDiffOracleOnDb(
        allocator,
        &db,
        app_fid,
        .{
            .io = io,
            .extra_file_ids = bundle.asSlice(),
            .comptime_step_limit = 2_000_000_000,
            .comptime_mem_limit = 512 * 1024 * 1024,
            .diagnostic_sink = &vm_sink,
        },
    );
    defer report.deinit(allocator);
    if (vm_sink.diagnostics.items.len > 0) {
        for (vm_sink.diagnostics.items) |diag_item| {
            std.debug.print("[{s}:vm] {s}: {s}\n", .{ label, @tagName(diag_item.code), diag_item.message });
        }
    }
    if (!report.is_all_matching) {
        std.debug.print("{s}\n", .{report.rendered_diff_table});
    }
    try std.testing.expect(report.is_all_matching);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    try std.testing.expectEqual(expected_rc, report.outcomes[0].return_scalar_i64);
}

/// Compiles and executes high-iteration `probe_src` (`run_fuzz_native`) across all 4 native host configurations.
fn runFuzzProbeNativeHostDevAndRelease(
    allocator: std.mem.Allocator,
    io: std.Io,
    label: []const u8,
    probe_src: []const u8,
    expected_rc: u8,
) !void {
    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());

    const bundle = try mountStdAndFuzzProbeIntoDb(allocator, io, &db, 1, probe_src);
    const app_fid = FileId.fromInt(0);
    _ = try db.setInput(
        app_fid,
        "pub fn main() -> i32 {\n    cx.__std03_fuzz_probe.run_fuzz_native()\n}\n",
        .low,
    );

    const tmp_dir = try std.fmt.allocPrint(
        allocator,
        ".zig-cache/std03_fuzz_tmp_{s}_{d}",
        .{ label, next_fuzz_tmp_seq.fetchAdd(1, .monotonic) },
    );
    defer allocator.free(tmp_dir);
    std.Io.Dir.cwd().deleteTree(io, tmp_dir) catch {};
    try std.Io.Dir.cwd().createDirPath(io, tmp_dir);
    defer std.Io.Dir.cwd().deleteTree(io, tmp_dir) catch {};

    const exe_ext = if (builtin.os.tag == .windows) ".exe" else "";
    const c99_dev = try std.fmt.allocPrint(allocator, "{s}/c99_dev{s}", .{ tmp_dir, exe_ext });
    defer allocator.free(c99_dev);
    const c99_rel = try std.fmt.allocPrint(allocator, "{s}/c99_rel{s}", .{ tmp_dir, exe_ext });
    defer allocator.free(c99_rel);
    const llvm_dev = try std.fmt.allocPrint(allocator, "{s}/llvm_dev{s}", .{ tmp_dir, exe_ext });
    defer allocator.free(llvm_dev);
    const llvm_rel = try std.fmt.allocPrint(allocator, "{s}/llvm_rel{s}", .{ tmp_dir, exe_ext });
    defer allocator.free(llvm_rel);

    var native_sink = DiagnosticSink.init(allocator);
    defer native_sink.deinit();

    const configs = [_]struct { path: []const u8, backend: corex.codegen_abi.CodegenBackend }{
        .{
            .path = c99_dev,
            .backend = .{
                .tier_a_c99 = .{
                    .target = TargetSpec.host(),
                    .is_release_mode = false,
                    .has_line_directives = false,
                },
            },
        },
        .{
            .path = c99_rel,
            .backend = .{
                .tier_a_c99 = .{
                    .target = TargetSpec.host(),
                    .is_release_mode = true,
                    .has_line_directives = false,
                },
            },
        },
        .{
            .path = llvm_dev,
            .backend = .{
                .tier_b_llvm = .{
                    .target = TargetSpec.host(),
                    .opt_level = .debug_o0,
                    .is_release_mode = false,
                },
            },
        },
        .{
            .path = llvm_rel,
            .backend = .{
                .tier_b_llvm = .{
                    .target = TargetSpec.host(),
                    .is_release_mode = true,
                },
            },
        },
    };

    for (configs) |cfg| {
        var art = try db.compileModuleArtifact(
            app_fid,
            cfg.backend,
            .{
                .artifact_kind = .executable,
                .output_path = cfg.path,
                .extra_file_ids = bundle.asSlice(),
                .io = io,
                .diagnostic_sink = &native_sink,
            },
        );
        defer art.deinit(allocator);

        const run_res = try std.process.run(allocator, io, .{ .argv = &.{cfg.path} });
        defer allocator.free(run_res.stdout);
        defer allocator.free(run_res.stderr);
        try std.testing.expect(run_res.term == .exited);
        try std.testing.expectEqual(expected_rc, run_res.term.exited);
    }
}

// ------------------------------------- PUBLIC API --------------------------------------

// --------------- Fuzz 1: IP & Socket Addresses ----------------

test "test_phase11_std03_fuzz_net_ipv4_ipv6_and_socket_addr_parsers" {
    const fuzz_net_addr_src =
        "use cx.col.Vec;\n" ++
        "use cx.net.{\n" ++
        "    IpAddr,\n" ++
        "    Ipv4Addr,\n" ++
        "    Ipv6Addr,\n" ++
        "    SocketAddr,\n" ++
        "    SocketAddrV4,\n" ++
        "    SocketAddrV6,\n" ++
        "};\n" ++
        "use cx.str.{String, from_utf8};\n\n" ++
        "fn next_rng(state: &mut u64, /) -> u64 {\n" ++
        "    state.* = state.* +% 0x9E37_79B9_7F4A_7C15_u64;\n" ++
        "    var z_val: u64 = state.*;\n" ++
        "    z_val = (z_val ^ (z_val >> 30_u64)) *% 0xBF58_476D_1CE4_E5B9_u64;\n" ++
        "    z_val = (z_val ^ (z_val >> 27_u64)) *% 0x94D0_49BB_1331_11EB_u64;\n" ++
        "    z_val ^ (z_val >> 31_u64)\n" ++
        "}\n\n" ++
        "fn has_leading_zero_octet(text: str, /) -> bool {\n" ++
        "    let raw: &[u8] = text.as_bytes();\n" ++
        "    var pos: usize = 0;\n" ++
        "    while pos < raw.len() {\n" ++
        "        let start: usize = pos;\n" ++
        "        while pos < raw.len() and raw[pos] != b'.' {\n" ++
        "            pos += 1_usize;\n" ++
        "        }\n" ++
        "        if pos -% start > 1_usize and raw[start] == b'0' {\n" ++
        "            return true;\n" ++
        "        }\n" ++
        "        pos += 1_usize;\n" ++
        "    }\n" ++
        "    false\n" ++
        "}\n\n" ++
        "pub fn run_fuzz() -> i32 {\n" ++
        "    var rng = 0x57D0_3F01_A11CE001_u64;\n\n" ++
        "    // [1] 160 random valid IPv4/IPv6/SocketAddr round-trips (`Display -> parse`):\n" ++
        "    var round: usize = 0;\n" ++
        "    while round < 160_usize {\n" ++
        "        let r0: u64 = next_rng(&mut rng);\n" ++
        "        let v4 = Ipv4Addr.new(\n" ++
        "            (r0 & 0xFF_u64) as u8,\n" ++
        "            ((r0 >> 8_u64) & 0xFF_u64) as u8,\n" ++
        "            ((r0 >> 16_u64) & 0xFF_u64) as u8,\n" ++
        "            ((r0 >> 24_u64) & 0xFF_u64) as u8,\n" ++
        "        );\n" ++
        "        let v4_str: String = f\"{v4}\";\n" ++
        "        if Ipv4Addr.parse(v4_str.as_str()) != .Ok(v4) { return 10; }\n" ++
        "        let port_val = ((r0 >> 32_u64) & 0xFFFF_u64) as u16;\n" ++
        "        let sa4: SocketAddr = .V4(SocketAddrV4.new(v4, port_val));\n" ++
        "        let sa4_str: String = f\"{sa4}\";\n" ++
        "        if SocketAddr.parse(sa4_str.as_str()) != .Ok(sa4) { return 11; }\n\n" ++
        "        var segs: [u16; 8] = [0; 8];\n" ++
        "        var s_i: usize = 0;\n" ++
        "        while s_i < 8_usize {\n" ++
        "            let rw: u64 = next_rng(&mut rng);\n" ++
        "            segs[s_i] = if (rw & 3_u64) == 0_u64 => 0_u16 else (rw & 0xFFFF_u64) as u16;\n" ++
        "            s_i += 1_usize;\n" ++
        "        }\n" ++
        "        let v6 = Ipv6Addr { segments: segs };\n" ++
        "        let v6_str: String = f\"{v6}\";\n" ++
        "        if Ipv6Addr.parse(v6_str.as_str()) != .Ok(v6) { return 12; }\n" ++
        "        let sa6: SocketAddr = .V6(SocketAddrV6.new(v6, port_val));\n" ++
        "        let sa6_str: String = f\"{sa6}\";\n" ++
        "        if SocketAddr.parse(sa6_str.as_str()) != .Ok(sa6) { return 13; }\n" ++
        "        round += 1_usize;\n" ++
        "    }\n\n" ++
        "    // [2] 240 mutated & adversarial ASCII strings across all 4 address parsers:\n" ++
        "    let seeds = [\n" ++
        "        \"127.0.0.1:8080\",\n" ++
        "        \"010.0.0.1\",\n" ++
        "        \"[::1]:443\",\n" ++
        "        \"[::ffff:192.0.2.1]:65535\",\n" ++
        "        \"2001:db8::1::2\",\n" ++
        "        \"[fe80::1%12]:53\",\n" ++
        "        \"255.255.255.255:0\",\n" ++
        "        \"[::]:99999\",\n" ++
        "    ];\n" ++
        "    let alphabet: &[u8] = b\"0123456789abcdefABCDEF.:[]%/-_ \\t\\r\\n\\x00\";\n" ++
        "    var m_idx: usize = 0;\n" ++
        "    while m_idx < 240_usize {\n" ++
        "        let base_str: str = seeds[m_idx % seeds.len()];\n" ++
        "        var buf = Vec[u8].new();\n" ++
        "        buf.extend_from_slice(base_str.as_bytes());\n" ++
        "        let mut_cnt: usize = ((next_rng(&mut rng) % 4_u64) as usize) +% 1_usize;\n" ++
        "        var k: usize = 0;\n" ++
        "        while k < mut_cnt {\n" ++
        "            let op: u64 = next_rng(&mut rng) % 3_u64;\n" ++
        "            if op == 0_u64 and not buf.is_empty() {\n" ++
        "                let pos = (next_rng(&mut rng) as usize) % buf.len();\n" ++
        "                let ch_idx = (next_rng(&mut rng) as usize) % alphabet.len();\n" ++
        "                buf.as_mut_slice()[pos] = alphabet[ch_idx];\n" ++
        "            } else if op == 1_u64 and buf.len() < 64_usize {\n" ++
        "                let ch_idx = (next_rng(&mut rng) as usize) % alphabet.len();\n" ++
        "                buf.push(alphabet[ch_idx]);\n" ++
        "            } else if not buf.is_empty() {\n" ++
        "                _ = buf.pop();\n" ++
        "            }\n" ++
        "            k += 1_usize;\n" ++
        "        }\n" ++
        "        if from_utf8(buf.as_slice()) is .Ok(cand_str) {\n" ++
        "            if Ipv4Addr.parse(cand_str) is .Ok(ok_v4) {\n" ++
        "                if has_leading_zero_octet(cand_str) { return 20; }\n" ++
        "                let rt_v4: String = f\"{ok_v4}\";\n" ++
        "                if Ipv4Addr.parse(rt_v4.as_str()) != .Ok(ok_v4) { return 21; }\n" ++
        "            }\n" ++
        "            if Ipv6Addr.parse(cand_str) is .Ok(ok_v6) {\n" ++
        "                let rt_v6: String = f\"{ok_v6}\";\n" ++
        "                if Ipv6Addr.parse(rt_v6.as_str()) != .Ok(ok_v6) { return 22; }\n" ++
        "            }\n" ++
        "            if IpAddr.parse(cand_str) is .Ok(_) {}\n" ++
        "            if SocketAddr.parse(cand_str) is .Ok(ok_sa) {\n" ++
        "                let rt_sa: String = f\"{ok_sa}\";\n" ++
        "                if SocketAddr.parse(rt_sa.as_str()) is .Err(_) { return 23; }\n" ++
        "            }\n" ++
        "        }\n" ++
        "        m_idx += 1_usize;\n" ++
        "    }\n" ++
        "    61\n" ++
        "}\n";

    try runFuzzProbeFourTier(
        std.testing.allocator,
        std.testing.io,
        "fuzz_std03_net_addrs",
        fuzz_net_addr_src,
        61,
    );
}

// --------------- Fuzz 2: X.509v3 DER Mutations ----------------

test "test_phase11_std03_fuzz_x509_der_chain_mutations" {
    const fuzz_x509_src =
        "use cx.col.Vec;\n" ++
        "use cx.crypto.ed25519;\n" ++
        "use cx.net.{CertBundle, verify_x509_chain};\n\n" ++
        "fn next_rng(state: &mut u64, /) -> u64 {\n" ++
        "    state.* = state.* +% 0x9E37_79B9_7F4A_7C15_u64;\n" ++
        "    var z_val: u64 = state.*;\n" ++
        "    z_val = (z_val ^ (z_val >> 30_u64)) *% 0xBF58_476D_1CE4_E5B9_u64;\n" ++
        "    z_val = (z_val ^ (z_val >> 27_u64)) *% 0x94D0_49BB_1331_11EB_u64;\n" ++
        "    z_val ^ (z_val >> 31_u64)\n" ++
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
        "fn build_cn_name(cn: str) -> Vec[u8] {\n" ++
        "    var attr = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut attr, 0x06_u8, &[0x55_u8, 0x04_u8, 0x03_u8]);\n" ++
        "    push_der_tlv(&mut attr, 0x0C_u8, cn.as_bytes());\n" ++
        "    var rdn = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut rdn, 0x30_u8, attr.as_slice());\n" ++
        "    var set_v = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut set_v, 0x31_u8, rdn.as_slice());\n" ++
        "    var seq = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut seq, 0x30_u8, set_v.as_slice());\n" ++
        "    own seq\n" ++
        "}\n\n" ++
        "fn build_seed_cert(serial: u8, iss: str, sub: str, sub_s: &[u8; 32], iss_s: &[u8; 32], is_ca: bool, san: &[u8]) -> Vec[u8] {\n" ++
        "    let ed_alg: [u8; 7] = [0x30_u8, 0x05_u8, 0x06_u8, 0x03_u8, 0x2B_u8, 0x65_u8, 0x70_u8];\n" ++
        "    let pub32: [u8; 32] = ed25519.public_key_from_seed(sub_s);\n" ++
        "    var tbs = Vec[u8].new();\n" ++
        "    tbs.extend_from_slice(&[0xA0_u8, 0x03_u8, 0x02_u8, 0x01_u8, 0x02_u8, 0x02_u8, 0x01_u8, serial]);\n" ++
        "    tbs.extend_from_slice(&ed_alg);\n" ++
        "    let iss_b: Vec[u8] = build_cn_name(iss);\n" ++
        "    tbs.extend_from_slice(iss_b.as_slice());\n" ++
        "    var val_s = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut val_s, 0x18_u8, b\"20200101000000Z\");\n" ++
        "    push_der_tlv(&mut val_s, 0x18_u8, b\"20350101000000Z\");\n" ++
        "    push_der_tlv(&mut tbs, 0x30_u8, val_s.as_slice());\n" ++
        "    let sub_b: Vec[u8] = build_cn_name(sub);\n" ++
        "    tbs.extend_from_slice(sub_b.as_slice());\n" ++
        "    var spki = Vec[u8].new();\n" ++
        "    spki.extend_from_slice(&ed_alg);\n" ++
        "    var bits = Vec[u8].with_capacity(33_usize);\n" ++
        "    bits.push(0_u8);\n" ++
        "    bits.extend_from_slice(&pub32);\n" ++
        "    push_der_tlv(&mut spki, 0x03_u8, bits.as_slice());\n" ++
        "    push_der_tlv(&mut tbs, 0x30_u8, spki.as_slice());\n" ++
        "    var exts = Vec[u8].new();\n" ++
        "    if is_ca {\n" ++
        "        exts.extend_from_slice(&[\n" ++
        "            0x30_u8, 0x0F_u8, 0x06_u8, 0x03_u8, 0x55_u8, 0x1D_u8, 0x13_u8,\n" ++
        "            0x01_u8, 0x01_u8, 0xFF_u8, 0x04_u8, 0x05_u8, 0x30_u8, 0x03_u8, 0x01_u8, 0x01_u8, 0xFF_u8,\n" ++
        "        ]);\n" ++
        "    } else {\n" ++
        "        var gn = Vec[u8].new();\n" ++
        "        push_der_tlv(&mut gn, 0x82_u8, san);\n" ++
        "        var gn_seq = Vec[u8].new();\n" ++
        "        push_der_tlv(&mut gn_seq, 0x30_u8, gn.as_slice());\n" ++
        "        var san_ext = Vec[u8].new();\n" ++
        "        push_der_tlv(&mut san_ext, 0x06_u8, &[0x55_u8, 0x1D_u8, 0x11_u8]);\n" ++
        "        push_der_tlv(&mut san_ext, 0x04_u8, gn_seq.as_slice());\n" ++
        "        push_der_tlv(&mut exts, 0x30_u8, san_ext.as_slice());\n" ++
        "    }\n" ++
        "    var exts_seq = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut exts_seq, 0x30_u8, exts.as_slice());\n" ++
        "    push_der_tlv(&mut tbs, 0xA3_u8, exts_seq.as_slice());\n" ++
        "    var tbs_full = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut tbs_full, 0x30_u8, tbs.as_slice());\n" ++
        "    let sig64: [u8; 64] = ed25519.sign(iss_s, tbs_full.as_slice());\n" ++
        "    var cert_in = Vec[u8].new();\n" ++
        "    cert_in.extend_from_slice(tbs_full.as_slice());\n" ++
        "    cert_in.extend_from_slice(&ed_alg);\n" ++
        "    var sig_b = Vec[u8].with_capacity(65_usize);\n" ++
        "    sig_b.push(0_u8);\n" ++
        "    sig_b.extend_from_slice(&sig64);\n" ++
        "    push_der_tlv(&mut cert_in, 0x03_u8, sig_b.as_slice());\n" ++
        "    var cert_out = Vec[u8].new();\n" ++
        "    push_der_tlv(&mut cert_out, 0x30_u8, cert_in.as_slice());\n" ++
        "    own cert_out\n" ++
        "}\n\n" ++
        "fn run_x509_fuzz_rounds(round_count: usize, /) -> i32 {\n" ++
        "    var rng = 0x57D0_3F02_CE87_9902_u64;\n" ++
        "    let root_s: [u8; 32] = [0xA1_u8; 32];\n" ++
        "    let inter_s: [u8; 32] = [0xB2_u8; 32];\n" ++
        "    let leaf_s: [u8; 32] = [0xC3_u8; 32];\n" ++
        "    let root_der: Vec[u8] = build_seed_cert(1_u8, \"Fuzz Root\", \"Fuzz Root\", &root_s, &root_s, true, &[]);\n" ++
        "    let inter_der: Vec[u8] = build_seed_cert(2_u8, \"Fuzz Root\", \"Fuzz Inter\", &inter_s, &root_s, true, &[]);\n" ++
        "    let leaf_der: Vec[u8] = build_seed_cert(\n" ++
        "        3_u8, \"Fuzz Inter\", \"fuzz.example.com\", &leaf_s, &inter_s, false, b\"fuzz.example.com\",\n" ++
        "    );\n" ++
        "    var roots = CertBundle.new();\n" ++
        "    roots.add_der(root_der.as_slice()) catch return 10;\n" ++
        "    let now_ts = 1_750_000_000_i64;\n" ++
        "    let valid_chain: [&[u8]; 2] = [leaf_der.as_slice(), inter_der.as_slice()];\n" ++
        "    if verify_x509_chain(&valid_chain, \"fuzz.example.com\", &roots, now_ts) != .Ok(()) {\n" ++
        "        return 11;\n" ++
        "    }\n\n" ++
        "    // Deterministic DER mutation rounds: truncations, bit-flips, length bombs, & trailing bytes:\n" ++
        "    var iter: usize = 0;\n" ++
        "    while iter < round_count {\n" ++
        "        var mut_leaf = Vec[u8].with_capacity(leaf_der.len() +% 8_usize);\n" ++
        "        mut_leaf.extend_from_slice(leaf_der.as_slice());\n" ++
        "        let mode: u64 = next_rng(&mut rng) % 4_u64;\n" ++
        "        match mode {\n" ++
        "            0_u64 => {\n" ++
        "                let cut = (next_rng(&mut rng) as usize) % mut_leaf.len();\n" ++
        "                mut_leaf.truncate(cut);\n" ++
        "            },\n" ++
        "            1_u64 => {\n" ++
        "                let pos = (next_rng(&mut rng) as usize) % mut_leaf.len();\n" ++
        "                let bit: u8 = 1_u8 << (((next_rng(&mut rng) % 8_u64) as u8) & 7_u8);\n" ++
        "                mut_leaf.as_mut_slice()[pos] ^= bit;\n" ++
        "            },\n" ++
        "            2_u64 => {\n" ++
        "                let pos = (next_rng(&mut rng) as usize) % mut_leaf.len();\n" ++
        "                mut_leaf.as_mut_slice()[pos] = if (iter & 1_usize) == 0_usize => 0x80_u8 else 0xFF_u8;\n" ++
        "            },\n" ++
        "            _ => {\n" ++
        "                mut_leaf.push(0x00_u8);\n" ++
        "            },\n" ++
        "        }\n" ++
        "        let fuzzed_chain: [&[u8]; 2] = [mut_leaf.as_slice(), inter_der.as_slice()];\n" ++
        "        // Every single mutation alters TBS/sig/framing and MUST be rejected without panic:\n" ++
        "        if verify_x509_chain(&fuzzed_chain, \"fuzz.example.com\", &roots, now_ts) == .Ok(()) {\n" ++
        "            return 20;\n" ++
        "        }\n" ++
        "        var tmp_bundle = CertBundle.new();\n" ++
        "        tmp_bundle.add_der(mut_leaf.as_slice()) catch {};\n" ++
        "        iter += 1_usize;\n" ++
        "    }\n" ++
        "    62\n" ++
        "}\n\n" ++
        "pub fn run_fuzz() -> i32 {\n" ++
        "    run_x509_fuzz_rounds(12_usize)\n" ++
        "}\n\n" ++
        "pub fn run_fuzz_native() -> i32 {\n" ++
        "    run_x509_fuzz_rounds(256_usize)\n" ++
        "}\n";

    try runFuzzProbeFourTier(
        std.testing.allocator,
        std.testing.io,
        "fuzz_std03_x509_der",
        fuzz_x509_src,
        62,
    );
    try runFuzzProbeNativeHostDevAndRelease(
        std.testing.allocator,
        std.testing.io,
        "fuzz_std03_x509_der_native256",
        fuzz_x509_src,
        62,
    );
}

// -------------- Fuzz 3: HTTP/1.1, Chunked & URLs --------------

test "test_phase11_std03_fuzz_http_head_chunked_and_url_parsers" {
    const fuzz_http_src =
        "use cx.col.Vec;\n" ++
        "use cx.http.{\n" ++
        "    ChunkDecoder,\n" ++
        "    HeaderSpan,\n" ++
        "    Method,\n" ++
        "    ResponseHead,\n" ++
        "    Scheme,\n" ++
        "    decode_chunked_step,\n" ++
        "    parse_response_head,\n" ++
        "    parse_url,\n" ++
        "    resolve_redirect_url,\n" ++
        "};\n" ++
        "use cx.str.{String, from_utf8};\n\n" ++
        "fn next_rng(state: &mut u64, /) -> u64 {\n" ++
        "    state.* = state.* +% 0x9E37_79B9_7F4A_7C15_u64;\n" ++
        "    var z_val: u64 = state.*;\n" ++
        "    z_val = (z_val ^ (z_val >> 30_u64)) *% 0xBF58_476D_1CE4_E5B9_u64;\n" ++
        "    z_val = (z_val ^ (z_val >> 27_u64)) *% 0x94D0_49BB_1331_11EB_u64;\n" ++
        "    z_val ^ (z_val >> 31_u64)\n" ++
        "}\n\n" ++
        "fn append_hex_usize(out: &mut Vec[u8], val: usize) {\n" ++
        "    let digits = b\"0123456789abcdef\";\n" ++
        "    if val == 0_usize {\n" ++
        "        out.push(b'0');\n" ++
        "        return;\n" ++
        "    }\n" ++
        "    var tmp: [u8; 16] = [0; 16];\n" ++
        "    var rem: usize = val;\n" ++
        "    var cnt: usize = 0;\n" ++
        "    while rem > 0_usize and cnt < 16_usize {\n" ++
        "        tmp[cnt] = digits[rem & 0x0F_usize];\n" ++
        "        rem >>= 4_usize;\n" ++
        "        cnt += 1_usize;\n" ++
        "    }\n" ++
        "    while cnt > 0_usize {\n" ++
        "        cnt -= 1_usize;\n" ++
        "        out.push(tmp[cnt]);\n" ++
        "    }\n" ++
        "}\n\n" ++
        "pub fn run_fuzz() -> i32 {\n" ++
        "    var rng = 0x57D0_3F03_4770_1103_u64;\n\n" ++
        "    // [1] 300 mutated `parse_response_head` buffers asserting `Span16` in-bounds safety:\n" ++
        "    let head_seeds: [&[u8]; 4] = [\n" ++
        "        b\"HTTP/1.1 200 OK\\r\\nContent-Length: 12\\r\\nX-Tag: alpha\\r\\n\\r\\nbody\",\n" ++
        "        b\"HTTP/1.1 200 OK\\r\\nTransfer-Encoding: chunked\\r\\nConnection: keep-alive\\r\\n\\r\\n\",\n" ++
        "        b\"HTTP/1.1 302 Found\\r\\nLocation: https://corex.dev/a\\r\\nContent-Length: 0\\r\\n\\r\\n\",\n" ++
        "        b\"HTTP/1.0 204 No Content\\r\\nServer: cx\\r\\n\\r\\n\",\n" ++
        "    ];\n" ++
        "    let hdr_bytes_pool: &[u8] = b\"HTTP/1.1 200\\r\\n:\\t Content-LengthTransfer-Encodingchunked09\\x00\\x7F\";\n" ++
        "    var h_iter: usize = 0;\n" ++
        "    while h_iter < 300_usize {\n" ++
        "        var raw = Vec[u8].new();\n" ++
        "        raw.extend_from_slice(head_seeds[h_iter % 4_usize]);\n" ++
        "        let edits: usize = ((next_rng(&mut rng) % 4_u64) as usize) +% 1_usize;\n" ++
        "        var e_i: usize = 0;\n" ++
        "        while e_i < edits {\n" ++
        "            let act: u64 = next_rng(&mut rng) % 3_u64;\n" ++
        "            if act == 0_u64 and not raw.is_empty() {\n" ++
        "                let p_idx = (next_rng(&mut rng) as usize) % raw.len();\n" ++
        "                let c_idx = (next_rng(&mut rng) as usize) % hdr_bytes_pool.len();\n" ++
        "                raw.as_mut_slice()[p_idx] = hdr_bytes_pool[c_idx];\n" ++
        "            } else if act == 1_u64 and not raw.is_empty() {\n" ++
        "                let cut = (next_rng(&mut rng) as usize) % raw.len();\n" ++
        "                raw.truncate(cut);\n" ++
        "            } else {\n" ++
        "                raw.extend_from_slice(b\"\\r\\nX-Dup: 1\");\n" ++
        "            }\n" ++
        "            e_i += 1_usize;\n" ++
        "        }\n" ++
        "        var parsed_h: ResponseHead;\n" ++
        "        if parse_response_head(raw.as_slice(), .Get, &out parsed_h) is .Ok(is_complete) {\n" ++
        "            if is_complete {\n" ++
        "                let h_end = parsed_h.header_bytes_len as usize;\n" ++
        "                if h_end > raw.len() or (parsed_h.header_count as usize) > 64_usize {\n" ++
        "                    return 10;\n" ++
        "                }\n" ++
        "                var c_i: usize = 0;\n" ++
        "                while c_i < (parsed_h.header_count as usize) {\n" ++
        "                    let sp: HeaderSpan = parsed_h.headers[c_i];\n" ++
        "                    if (sp.name.off as usize) +% (sp.name.len as usize) > h_end {\n" ++
        "                        return 11;\n" ++
        "                    }\n" ++
        "                    if (sp.value.off as usize) +% (sp.value.len as usize) > h_end {\n" ++
        "                        return 12;\n" ++
        "                    }\n" ++
        "                    c_i += 1_usize;\n" ++
        "                }\n" ++
        "            }\n" ++
        "        }\n" ++
        "        h_iter += 1_usize;\n" ++
        "    }\n\n" ++
        "    // [2] 150 random-split valid chunked streams + 150 adversarial mutated chunk frames:\n" ++
        "    var c_iter: usize = 0;\n" ++
        "    while c_iter < 150_usize {\n" ++
        "        var expected = Vec[u8].new();\n" ++
        "        var wire = Vec[u8].new();\n" ++
        "        let seg_cnt: usize = ((next_rng(&mut rng) % 5_u64) as usize) +% 1_usize;\n" ++
        "        var s_i: usize = 0;\n" ++
        "        while s_i < seg_cnt {\n" ++
        "            let seg_len: usize = ((next_rng(&mut rng) % 29_u64) as usize) +% 1_usize;\n" ++
        "            append_hex_usize(&mut wire, seg_len);\n" ++
        "            if (s_i & 1_usize) == 1_usize { wire.extend_from_slice(b\";k=v\"); }\n" ++
        "            wire.extend_from_slice(b\"\\r\\n\");\n" ++
        "            var b_i: usize = 0;\n" ++
        "            while b_i < seg_len {\n" ++
        "                let byte_v = (next_rng(&mut rng) & 0xFF_u64) as u8;\n" ++
        "                expected.push(byte_v);\n" ++
        "                wire.push(byte_v);\n" ++
        "                b_i += 1_usize;\n" ++
        "            }\n" ++
        "            wire.extend_from_slice(b\"\\r\\n\");\n" ++
        "            s_i += 1_usize;\n" ++
        "        }\n" ++
        "        wire.extend_from_slice(b\"0\\r\\nX-Trail: ok\\r\\n\\r\\n\");\n\n" ++
        "        var dec = ChunkDecoder.new();\n" ++
        "        var actual = Vec[u8].new();\n" ++
        "        var dst_win: [u8; 11] = [0; 11];\n" ++
        "        var r_off: usize = 0;\n" ++
        "        var finished = false;\n" ++
        "        while r_off < wire.len() and not finished {\n" ++
        "            let step_in: usize = ((next_rng(&mut rng) % 7_u64) as usize) +% 1_usize;\n" ++
        "            let end_in: usize = if r_off +% step_in < wire.len() => r_off +% step_in else wire.len();\n" ++
        "            let (cons, prod, done) = decode_chunked_step(\n" ++
        "                &mut dec, wire.as_slice()[r_off..end_in], &mut dst_win,\n" ++
        "            ) catch return 20;\n" ++
        "            actual.extend_from_slice(dst_win[0..prod]);\n" ++
        "            r_off += cons;\n" ++
        "            finished = done;\n" ++
        "        }\n" ++
        "        if not finished or actual.as_slice() != expected.as_slice() {\n" ++
        "            return 21;\n" ++
        "        }\n\n" ++
        "        // Mutate `wire` adversarially and assert zero panics/hangs:\n" ++
        "        var bad_wire = Vec[u8].new();\n" ++
        "        bad_wire.extend_from_slice(wire.as_slice());\n" ++
        "        let m_pos = (next_rng(&mut rng) as usize) % bad_wire.len();\n" ++
        "        bad_wire.as_mut_slice()[m_pos] ^= ((next_rng(&mut rng) % 255_u64) as u8) +% 1_u8;\n" ++
        "        var bad_dec = ChunkDecoder.new();\n" ++
        "        var guard_steps: usize = 0;\n" ++
        "        var b_off: usize = 0;\n" ++
        "        while b_off < bad_wire.len() and guard_steps < 512_usize {\n" ++
        "            match decode_chunked_step(&mut bad_dec, bad_wire.as_slice()[b_off..bad_wire.len()], &mut dst_win) {\n" ++
        "                .Ok((c_n, _, is_d)) => {\n" ++
        "                    b_off += c_n;\n" ++
        "                    if is_d or c_n == 0_usize { break; }\n" ++
        "                },\n" ++
        "                .Err(_) => break,\n" ++
        "            }\n" ++
        "            guard_steps += 1_usize;\n" ++
        "        }\n" ++
        "        c_iter += 1_usize;\n" ++
        "    }\n\n" ++
        "    // [3] 250 mutated `parse_url` & `resolve_redirect_url` inputs:\n" ++
        "    let base_https = parse_url(\"https://registry.corex.dev/pkg/index\") catch return 30;\n" ++
        "    let url_seeds = [\n" ++
        "        \"https://registry.corex.dev:8443/a/b?x=1#top\",\n" ++
        "        \"http://[::1]:8080/test\",\n" ++
        "        \"http://user:pass@evil.example/a\",\n" ++
        "        \"http://downgrade.example/plain\",\n" ++
        "        \"javascript:alert(1)\",\n" ++
        "    ];\n" ++
        "    let url_chars: &[u8] = b\"htps:/[]0123456789abcdef.:?#@%_ -\\r\\n\";\n" ++
        "    var u_iter: usize = 0;\n" ++
        "    while u_iter < 250_usize {\n" ++
        "        var u_buf = Vec[u8].new();\n" ++
        "        u_buf.extend_from_slice(url_seeds[u_iter % url_seeds.len()].as_bytes());\n" ++
        "        if not u_buf.is_empty() {\n" ++
        "            let pos = (next_rng(&mut rng) as usize) % u_buf.len();\n" ++
        "            let ch = url_chars[(next_rng(&mut rng) as usize) % url_chars.len()];\n" ++
        "            u_buf.as_mut_slice()[pos] = ch;\n" ++
        "        }\n" ++
        "        if from_utf8(u_buf.as_slice()) is .Ok(u_str) {\n" ++
        "            if parse_url(u_str) is .Ok(parsed_u) {\n" ++
        "                if parsed_u.host.is_empty() { return 31; }\n" ++
        "            }\n" ++
        "            var out_redir = String.new();\n" ++
        "            if resolve_redirect_url(&base_https, u_str, &mut out_redir) is .Ok(res_u) {\n" ++
        "                if res_u.scheme != .Https { return 32; }\n" ++
        "            }\n" ++
        "        }\n" ++
        "        u_iter += 1_usize;\n" ++
        "    }\n" ++
        "    63\n" ++
        "}\n";

    try runFuzzProbeFourTier(
        std.testing.allocator,
        std.testing.io,
        "fuzz_std03_http_chunked_url",
        fuzz_http_src,
        63,
    );
}

// --------------- Fuzz 4: Bao Outboard Streaming ---------------

test "test_phase11_std03_fuzz_bao_streaming_verifier_mutations" {
    const fuzz_bao_src =
        "use cx.col.Vec;\n" ++
        "use cx.crypto.blake3;\n\n" ++
        "fn next_rng(state: &mut u64, /) -> u64 {\n" ++
        "    state.* = state.* +% 0x9E37_79B9_7F4A_7C15_u64;\n" ++
        "    var z_val: u64 = state.*;\n" ++
        "    z_val = (z_val ^ (z_val >> 30_u64)) *% 0xBF58_476D_1CE4_E5B9_u64;\n" ++
        "    z_val = (z_val ^ (z_val >> 27_u64)) *% 0x94D0_49BB_1331_11EB_u64;\n" ++
        "    z_val ^ (z_val >> 31_u64)\n" ++
        "}\n\n" ++
        "fn is_stream_verified(payload: &[u8], obao: &[u8], root: [u8; 32]) -> bool {\n" ++
        "    var ver = match blake3.BaoVerifier.new(obao, root) {\n" ++
        "        .Ok(v) => v,\n" ++
        "        .Err(_) => return false,\n" ++
        "    };\n" ++
        "    var out_plain: [u8; 1_024] = [0xCC_u8; 1_024];\n" ++
        "    if payload.is_empty() {\n" ++
        "        if ver.verify_chunk(obao, b\"\", &mut out_plain) is .Err(_) { return false; }\n" ++
        "    } else {\n" ++
        "        var off: usize = 0;\n" ++
        "        while off < payload.len() {\n" ++
        "            let rem: usize = payload.len() -% off;\n" ++
        "            let take: usize = if rem > 1_024_usize => 1_024_usize else rem;\n" ++
        "            out_plain = [0xCC_u8; 1_024];\n" ++
        "            match ver.verify_chunk(obao, payload[off..off +% take], &mut out_plain) {\n" ++
        "                .Ok(n_ok) => {\n" ++
        "                    let plain_view: &[u8] = (&out_plain)[0..take];\n" ++
        "                    if n_ok != take or plain_view != payload[off..off +% take] {\n" ++
        "                        return false;\n" ++
        "                    }\n" ++
        "                },\n" ++
        "                .Err(_) => {\n" ++
        "                    // Any rejected chunk MUST leave `out_plain` sentinel `0xCC` untouched:\n" ++
        "                    var g_i: usize = 0;\n" ++
        "                    while g_i < 1_024_usize {\n" ++
        "                        if out_plain[g_i] != 0xCC_u8 {\n" ++
        "                            panic(\"unauthenticated Bao plaintext leak\");\n" ++
        "                        }\n" ++
        "                        g_i += 1_usize;\n" ++
        "                    }\n" ++
        "                    return false;\n" ++
        "                },\n" ++
        "            }\n" ++
        "            off += take;\n" ++
        "        }\n" ++
        "    }\n" ++
        "    (ver.finish(obao) catch return false) == (payload.len() as u64)\n" ++
        "}\n\n" ++
        "pub fn run_fuzz() -> i32 {\n" ++
        "    var rng = 0x57D0_3F04_BA00_7704_u64;\n" ++
        "    let sizes: [usize; 8] = [0, 1, 64, 1_024, 1_025, 2_048, 2_049, 4_097];\n\n" ++
        "    var s_idx: usize = 0;\n" ++
        "    while s_idx < sizes.len() {\n" ++
        "        let sz: usize = sizes[s_idx];\n" ++
        "        var data = Vec[u8].with_capacity(sz);\n" ++
        "        var b_i: usize = 0;\n" ++
        "        while b_i < sz {\n" ++
        "            data.push((next_rng(&mut rng) & 0xFF_u64) as u8);\n" ++
        "            b_i += 1_usize;\n" ++
        "        }\n" ++
        "        var obao = Vec[u8].new();\n" ++
        "        let root: [u8; 32] = blake3.encode_obao(data.as_slice(), &mut obao);\n" ++
        "        if not is_stream_verified(data.as_slice(), obao.as_slice(), root) {\n" ++
        "            return 10;\n" ++
        "        }\n\n" ++
        "        // 30 deterministic mutations per payload size (`240` total):\n" ++
        "        var m_i: usize = 0;\n" ++
        "        while m_i < 30_usize {\n" ++
        "            var mut_obao = Vec[u8].new();\n" ++
        "            mut_obao.extend_from_slice(obao.as_slice());\n" ++
        "            var mut_data = Vec[u8].new();\n" ++
        "            mut_data.extend_from_slice(data.as_slice());\n" ++
        "            let kind: u64 = next_rng(&mut rng) % 4_u64;\n" ++
        "            if kind == 0_u64 and not mut_obao.is_empty() {\n" ++
        "                let pos = (next_rng(&mut rng) as usize) % mut_obao.len();\n" ++
        "                let bit: u8 = 1_u8 << (((next_rng(&mut rng) % 8_u64) as u8) & 7_u8);\n" ++
        "                mut_obao.as_mut_slice()[pos] ^= bit;\n" ++
        "            } else if kind == 1_u64 and not mut_data.is_empty() {\n" ++
        "                let pos = (next_rng(&mut rng) as usize) % mut_data.len();\n" ++
        "                let bit: u8 = 1_u8 << (((next_rng(&mut rng) % 8_u64) as u8) & 7_u8);\n" ++
        "                mut_data.as_mut_slice()[pos] ^= bit;\n" ++
        "            } else if kind == 2_u64 {\n" ++
        "                let cut = (next_rng(&mut rng) as usize) % mut_obao.len();\n" ++
        "                mut_obao.truncate(cut);\n" ++
        "            } else {\n" ++
        "                mut_obao.push(0xAA_u8);\n" ++
        "            }\n" ++
        "            if is_stream_verified(mut_data.as_slice(), mut_obao.as_slice(), root) {\n" ++
        "                return 20;\n" ++
        "            }\n" ++
        "            m_i += 1_usize;\n" ++
        "        }\n" ++
        "        s_idx += 1_usize;\n" ++
        "    }\n" ++
        "    64\n" ++
        "}\n";

    try runFuzzProbeFourTier(
        std.testing.allocator,
        std.testing.io,
        "fuzz_std03_bao_streaming",
        fuzz_bao_src,
        64,
    );
}
