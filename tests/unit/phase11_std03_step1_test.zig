//! Phase 11.2b (`STD-03` Mandatory Step 1) Compiler Seams, SIMD, Async & `MirVm` Shims Suite
//!
//! Verifies all Phase 11.2b Mandatory Step 1 prerequisites prior to authoring `stdlib/cx/{crypto,sync,async,net,http}.cx`:
//! - Tier-1 compiler bug regressions: `.array_repeat` (`[elem; N]`) return & `W0201` read tracking in `mir_sast.zig`,
//!   `@cfg`-specialized nominal `struct` + `@cfg` `impl` (`LinuxEpollEvent` `12 B` on `x86_64` vs `16 B` on `aarch64`)
//!   in `symbol_resolver.zig`, and zero false-positive `E0317` self-cycles on `with_timeout` / `park_if_eq`.
//! - 4-tier `diff_oracle` parity (`Pre-Opt MirVm`, `Post-Opt MirVm`, `-ofmt=c`, `LLVM`) across all 5 new `@simd_*`
//!   word-lane intrinsics (`@simd_shl`, `@simd_shr` signed/unsigned `bits >= W`, `@simd_rotl`, `@simd_rotr`,
//!   `@simd_shuffle` constant & dynamic masks), `core.simd` `u32x4`/`u32x8` helpers, and `E0401` on array `+`/`^`.
//! - Variance-aware `STD_CORE_SEND_SYNC_MAP`, generic `@derive(Copy)` (`SendError[T]`), `current_waker` + `park_if_eq`,
//!   `with_timeout`, `TaskGroup.{cancel_remaining, token, for_each_chunk_mut}`, and `MirVm` host OS shims (entropy,
//!   futex, loopback sockets, and Windows `CertOpenSystemStoreW`).

const std = @import("std");
const builtin = @import("builtin");
const corex = @import("corex");

const FileId = corex.FileId;
const CompilerDb = corex.CompilerDb;
const DiagnosticSink = corex.DiagnosticSink;
const DiagnosticCode = corex.DiagnosticCode;
const TargetSpec = corex.TargetSpec;
const VfsSourceMap = corex.VfsSourceMap;

// --------------------------------------- CONSTS ----------------------------------------

/// Canonical `core/` (`0..14`) and `stdlib/cx/` (`14..53`) module paths (`53` files).
const STD_CORE_MODULES = corex.query_db.STD_CORE_CANONICAL_MODULES;

/// Number of `core/` kernel files at the prefix of `STD_CORE_MODULES`.
const CORE_MODULE_COUNT: usize = 14;

// -------------------------------------- INTERNALS --------------------------------------

/// Returns `true` if `sink` contains at least one diagnostic matching `code`.
fn sinkHasCode(sink: *const DiagnosticSink, code: DiagnosticCode) bool {
    for (sink.diagnostics.items) |diag_item| {
        if (diag_item.code == code) return true;
    }
    return false;
}

/// Normalizes CRLF line endings to LF so in-memory `CompilerDb` inputs stay OS-independent.
fn normalizeLfAlloc(allocator: std.mem.Allocator, raw_bytes: []const u8) ![]u8 {
    var out_buf = try std.ArrayList(u8).initCapacity(allocator, raw_bytes.len);
    errdefer out_buf.deinit(allocator);
    for (raw_bytes) |byte_val| {
        if (byte_val != '\r') out_buf.appendAssumeCapacity(byte_val);
    }
    return out_buf.toOwnedSlice(allocator);
}

/// Collects all parse, signature, body, and 4-pass SAST diagnostics for `fid` into `out_sink`.
fn collectAllDiagnostics(db: *CompilerDb, fid: FileId, out_sink: *DiagnosticSink) !void {
    const parsed = try db.parseCst(fid);
    for (parsed.diagnostics.diagnostics.items) |diag_item| _ = try out_sink.emit(diag_item);
    _ = try db.resolveSignatures(fid);
    if (db.getSignatureDiagnostics(fid)) |sig_sink| {
        for (sig_sink.diagnostics.items) |diag_item| _ = try out_sink.emit(diag_item);
    }
    for ((try db.extractItemTree(fid)).entries) |entry| {
        _ = try db.typecheckBody(entry.def_id);
        if (db.getBodyDiagnostics(entry.def_id)) |body_sink| {
            for (body_sink.diagnostics.items) |diag_item| _ = try out_sink.emit(diag_item);
        }
        _ = try db.verifySastMir(entry.def_id);
        if (db.getSastDiagnostics(entry.def_id)) |sast_sink| {
            for (sast_sink.diagnostics.items) |diag_item| _ = try out_sink.emit(diag_item);
        }
    }
}

/// Prints unexpected diagnostics in `sink` to `stderr` for immediate failure diagnosis.
fn dumpUnexpectedDiagnostics(label: []const u8, sink: *const DiagnosticSink) void {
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

/// Runs `runFourTierDiffOracleOnDb` and dumps any post-opt, linker, or backend diagnostics on failure.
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
    return corex.runFourTierDiffOracleOnDb(allocator, db, root_fid, merged_opts) catch |oracle_err| {
        if (opt_sink.diagnostics.items.len > 0) dumpUnexpectedDiagnostics(label, &opt_sink);
        return oracle_err;
    };
}

/// Loads all 14 `core/**/*.cx` files into `db` starting at `base_file_id` and discovers their `use` graph.
fn loadCoreTreeIntoDb(
    allocator: std.mem.Allocator,
    io: std.Io,
    db: *CompilerDb,
    vfs_map: *VfsSourceMap,
    base_file_id: u32,
) ![CORE_MODULE_COUNT]FileId {
    var file_ids: [CORE_MODULE_COUNT]FileId = undefined;
    for (STD_CORE_MODULES[0..CORE_MODULE_COUNT], 0..) |mod_path, i| {
        const raw_bytes = try std.Io.Dir.cwd().readFileAlloc(io, mod_path, allocator, .limited(1024 * 1024));
        defer allocator.free(raw_bytes);
        const norm_bytes = try normalizeLfAlloc(allocator, raw_bytes);
        defer allocator.free(norm_bytes);
        const fid = FileId.fromInt(base_file_id + @as(u32, @intCast(i)));
        file_ids[i] = fid;
        try db.setFilePackageId(fid, .std_core);
        try db.symbol_table.markCoreKernelFile(fid);
        try db.setFilePath(fid, mod_path);
        _ = try db.setInput(fid, norm_bytes, .high);
    }
    const core_root_fid = file_ids[0];
    try db.registerRootModule("core", core_root_fid);
    try db.registerRootModule("cx", core_root_fid);
    try db.discoverAndMountReachableUseGraph(&file_ids, .{
        .io = null,
        .vfs_map = vfs_map,
        .default_durability = .high,
    });
    for (file_ids) |mounted_fid| {
        _ = try db.parseCst(mounted_fid);
        _ = try db.resolveSignatures(mounted_fid);
    }
    return file_ids;
}

/// Mounts a user `.cx` test buffer at `path` into `db` and discovers its reachable `use` graph.
fn mountUserSourceIntoDb(
    io: std.Io,
    db: *CompilerDb,
    vfs_map: *VfsSourceMap,
    fid: FileId,
    path: []const u8,
    source: []const u8,
) !void {
    _ = io;
    try db.setFilePath(fid, path);
    _ = try db.setInput(fid, source, .low);
    try db.discoverAndMountReachableUseGraph(&.{fid}, .{
        .io = null,
        .vfs_map = vfs_map,
    });
}

// ------------------------------------- PUBLIC API --------------------------------------

test "test_phase11_std03_step1_tier1_bug_regressions_array_repeat_cfg_impl_and_timeout_frame" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] Regression for `mir_sast.zig`: `.array_repeat` (`[elem; N]`) returned directly + `W0201` read tracking:
    {
        const repeat_src =
            "fn make_quad(seed_lane: u32): [u32; 4] {\n" ++
            "    let lane_copy: u32 = seed_lane +% 7_u32;\n" ++
            "    return [lane_copy; 4];\n" ++
            "}\n\n" ++
            "pub fn main(): i32 {\n" ++
            "    let lanes = make_quad(10_u32);\n" ++
            "    return (lanes[0] + lanes[3]) as% i32;\n" ++
            "}\n";

        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        db.setTargetSpec(TargetSpec.host());
        db.setSastStrict(true);
        const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 1);
        const app_fid = FileId.fromInt(0);
        try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", repeat_src);

        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        try collectAllDiagnostics(&db, app_fid, &sink);
        if (sink.diagnostics.items.len > 0) dumpUnexpectedDiagnostics("array_repeat_regression", &sink);
        try std.testing.expectEqual(@as(usize, 0), sink.diagnostics.items.len);

        var report = try corex.runFourTierDiffOracleOnDb(
            allocator,
            &db,
            app_fid,
            .{ .io = io, .extra_file_ids = &core_fids },
        );
        defer report.deinit(allocator);
        try std.testing.expect(report.is_all_matching);
        try std.testing.expectEqual(@as(i64, 34), report.outcomes[0].return_scalar_i64);
    }

    // [2] Regression for `symbol_resolver.zig`: `@cfg`-specialized `LinuxEpollEvent` + `@cfg` `impl`
    //     on `x86_64` (`12 B`) vs `aarch64` (`16 B`):
    const linux_targets = [_]struct { spec: TargetSpec, expected_size: usize }{
        .{ .spec = TargetSpec.X86_64_LINUX, .expected_size = 12 },
        .{ .spec = TargetSpec.AARCH64_LINUX, .expected_size = 16 },
    };
    for (linux_targets) |lt| {
        const epoll_src = try std.fmt.allocPrint(
            allocator,
            "use core/sys/linux.{{EPOLLIN, LinuxEpollEvent}};\n" ++
                "pub fn check_ev(): u64 {{\n" ++
                "    @compile_assert(@size_of[LinuxEpollEvent]() == {d});\n" ++
                "    let ev = LinuxEpollEvent.new(EPOLLIN, 0xCAFE_BABE_1234_5678_u64);\n" ++
                "    return ev.user_data();\n" ++
                "}}\n",
            .{lt.expected_size},
        );
        defer allocator.free(epoll_src);

        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        db.setTargetSpec(lt.spec);
        db.setSastStrict(true);
        try db.setInternalCore(true);
        _ = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 1);
        const app_fid = FileId.fromInt(0);
        try db.setFilePackageId(app_fid, .std_core);
        try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "core/epoll_probe.cx", epoll_src);

        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        try collectAllDiagnostics(&db, app_fid, &sink);
        if (sink.diagnostics.items.len > 0) dumpUnexpectedDiagnostics("cfg_epoll_impl_regression", &sink);
        try std.testing.expectEqual(@as(usize, 0), sink.diagnostics.items.len);
    }
}

test "test_phase11_std03_step1_simd_word_lane_4tier_parity_and_array_binop_e0401" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] 4-tier parity across `@simd_{shl,shr,rotl,rotr,shuffle}` + `core.simd` `u32x4`/`u32x8` helpers:
    {
        const simd_src =
            "use core/simd.{\n" ++
            "    add_u32x4,\n" ++
            "    add_u32x8,\n" ++
            "    and_u32x4,\n" ++
            "    load_u32x4_le,\n" ++
            "    or_u32x4,\n" ++
            "    rotl_u32x4,\n" ++
            "    rotr_u32x4,\n" ++
            "    rotr_u32x8,\n" ++
            "    shl_u32x4,\n" ++
            "    shr_u32x4,\n" ++
            "    shuffle_u32x4,\n" ++
            "    splat_u32x4,\n" ++
            "    splat_u32x8,\n" ++
            "    store_u32x4_le,\n" ++
            "    sub_u32x4,\n" ++
            "    xor_u32x4,\n" ++
            "    xor_u32x8,\n" ++
            "};\n\n" ++
            "fn dyn_shuffle(vec_in: [u32; 4], shift_idx: u32): [u32; 4] {\n" ++
            "    let mask: [u32; 4] = [shift_idx, shift_idx +% 1_u32, shift_idx +% 2_u32, shift_idx +% 3_u32];\n" ++
            "    return @simd_shuffle(vec_in, mask);\n" ++
            "}\n\n" ++
            "pub fn main(): i32 {\n" ++
            "    let raw_in: [u8; 16] = [\n" ++
            "        1_u8, 0_u8, 0_u8, 0_u8,\n" ++
            "        2_u8, 0_u8, 0_u8, 0_u8,\n" ++
            "        3_u8, 0_u8, 0_u8, 0_u8,\n" ++
            "        4_u8, 0_u8, 0_u8, 0_u8,\n" ++
            "    ];\n" ++
            "    let loaded = load_u32x4_le(&raw_in);\n" ++
            "    let sum4 = add_u32x4(loaded, splat_u32x4(10_u32));\n" ++
            "    let diff4 = sub_u32x4(sum4, splat_u32x4(1_u32));\n" ++
            "    let rot_r = rotr_u32x4(rotl_u32x4(diff4, 7_u32), 7_u32);\n" ++
            "    let const_shuf = shuffle_u32x4(rot_r, [1_u32, 2_u32, 3_u32, 0_u32]);\n" ++
            "    let dyn_shuf = dyn_shuffle(const_shuf, 3_u32);\n" ++
            "    let lhs_mix = and_u32x4(dyn_shuf, splat_u32x4(0xFF_u32));\n" ++
            "    let rhs_mix = or_u32x4(shl_u32x4(loaded, 1_u32), shr_u32x4(loaded, 1_u32));\n" ++
            "    let bit_mix = xor_u32x4(lhs_mix, rhs_mix);\n" ++
            "    let over_shl = shl_u32x4(loaded, 40_u32);\n" ++
            "    let over_ushr = shr_u32x4(loaded, 40_u32);\n" ++
            "    let signed_vec: [i32; 4] = [-8_i32, 8_i32, -1_i32, 0_i32];\n" ++
            "    let over_sshr: [i32; 4] = @simd_shr(signed_vec, 40_u32);\n" ++
            "    var stored: [u8; 16] = [0_u8; 16];\n" ++
            "    store_u32x4_le(&mut stored, dyn_shuf);\n" ++
            "    let v8_sum = add_u32x8(splat_u32x8(0x1234_5678_u32), splat_u32x8(1_u32));\n" ++
            "    let v8 = xor_u32x8(rotr_u32x8(v8_sum, 8_u32), splat_u32x8(0_u32));\n" ++
            "    let ok_shuf: i32 = if dyn_shuf == [10_u32, 11_u32, 12_u32, 13_u32] and\n" ++
            "        stored[0] == 10_u8 and stored[12] == 13_u8 { 1 } else { 0 };\n" ++
            "    let exp_sshr: [i32; 4] = [-1_i32, 0_i32, -1_i32, 0_i32];\n" ++
            "    let ok_over: i32 = if over_shl == [0_u32; 4] and over_ushr == [0_u32; 4] and\n" ++
            "        over_sshr == exp_sshr { 10 } else { 0 };\n" ++
            "    let ok_v8: i32 = if v8[0] == v8[7] and bit_mix[0] == 8_u32 => 100 else 0;\n" ++
            "    return ok_shuf + ok_over + ok_v8;\n" ++
            "}\n";

        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        db.setTargetSpec(TargetSpec.host());
        db.setSastStrict(true);
        try db.setInternalCore(true);
        const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 1);
        const app_fid = FileId.fromInt(0);
        try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", simd_src);

        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        try collectAllDiagnostics(&db, app_fid, &sink);
        if (sink.diagnostics.items.len > 0) dumpUnexpectedDiagnostics("simd_word_lane_4tier", &sink);
        try std.testing.expectEqual(@as(usize, 0), sink.diagnostics.items.len);

        var report = try corex.runFourTierDiffOracleOnDb(
            allocator,
            &db,
            app_fid,
            .{ .io = io, .extra_file_ids = &core_fids },
        );
        defer report.deinit(allocator);
        if (!report.is_all_matching) std.debug.print("{s}\n", .{report.rendered_diff_table});
        try std.testing.expect(report.is_all_matching);
        try std.testing.expectEqual(@as(i64, 111), report.outcomes[0].return_scalar_i64);
    }

    // [2] Negative safety test: direct `+` / `^` on `[u32; 4]` arrays emits `E0401`:
    {
        const bad_binop_src =
            "pub fn bad_vec_add(lhs: [u32; 4], rhs: [u32; 4]): [u32; 4] {\n" ++
            "    return lhs ^ rhs;\n" ++
            "}\n";

        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        db.setTargetSpec(TargetSpec.host());
        _ = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 1);
        const app_fid = FileId.fromInt(0);
        try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", bad_binop_src);

        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        try collectAllDiagnostics(&db, app_fid, &sink);
        try std.testing.expect(sinkHasCode(&sink, .e0401_type_mismatch));
    }
}

test "test_phase11_std03_step1_structured_async_waker_park_timeout_and_for_each_chunk_4tier" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const probe_src =
        "use ./async.{TimeoutError, block_on, current_waker, park_if_eq, task_group, with_timeout, yield_now};\n\n" ++
        "@derive(Copy, Equatable, Debug)\n" ++
        "pub enum DemoSendErr[T] {\n" ++
        "    Closed(T),\n" ++
        "    Canceled(T),\n" ++
        "}\n\n" ++
        "async fn compute_fast(val: i32): i32 {\n" ++
        "    yield_now().await;\n" ++
        "    return val + 5;\n" ++
        "}\n\n" ++
        "async fn run_workflow(): i32 {\n" ++
        "    let ready_word = 1_u32;\n" ++
        "    let snap_waker = current_waker();\n" ++
        "    _ = snap_waker;\n" ++
        "    park_if_eq(&raw ready_word, 0_u32).await;\n" ++
        "    let fast_res = with_timeout(50_000_000_u64, compute_fast(15)).await;\n" ++
        "    let base_val: i32 = match fast_res {\n" ++
        "        .Ok(num) => num,\n" ++
        "        .Err(_) => return -1,\n" ++
        "    };\n" ++
        "    var items: [i32; 6] = [1, 2, 3, 4, 5, 6];\n" ++
        "    let items_slice: &mut [i32] = &mut items;\n" ++
        "    let group_sum = task_group(|grp| {\n" ++
        "        let tok = grp.token();\n" ++
        "        if tok.is_canceled() {\n" ++
        "            return -2;\n" ++
        "        }\n" ++
        "        grp.for_each_chunk_mut(items_slice, 2_usize, |chunk_idx: usize, sub: &mut [i32]| {\n" ++
        "            var idx: usize = 0;\n" ++
        "            while idx < sub.len() {\n" ++
        "                sub[idx] += (chunk_idx as% i32) * 10;\n" ++
        "                idx += 1;\n" ++
        "            }\n" ++
        "        });\n" ++
        "        var local_arr: [i32; 4] = [2, 2, 2, 2];\n" ++
        "        grp.for_each_chunk_mut(&mut local_arr, 2_usize, |chunk_idx: usize, sub: &mut [i32]| {\n" ++
        "            if sub.len() > 0 {\n" ++
        "                sub[0] += chunk_idx as% i32;\n" ++
        "            }\n" ++
        "        });\n" ++
        "        let child_a = grp.spawn(own async { 10 });\n" ++
        "        let child_b = grp.spawn_local(own async { 17 });\n" ++
        "        child_a.join().await + child_b.join().await + local_arr[0] + local_arr[2]\n" ++
        "    }).await;\n" ++
        "    let copy_err = DemoSendErr.Closed(7_i32);\n" ++
        "    let copy_err2 = copy_err;\n" ++
        "    let is_eq_ok = copy_err == copy_err2 and copy_err != DemoSendErr.Closed(8_i32);\n" ++
        "    let bonus: i32 = if is_eq_ok and TimeoutError.Elapsed != TimeoutError.Canceled => 1 else 0;\n" ++
        "    return base_val + group_sum + items[0] + items[2] + items[4] + bonus;\n" ++
        "}\n\n" ++
        "pub fn run_entry(): i32 {\n" ++
        "    return block_on(run_workflow());\n" ++
        "}\n";

    const app_src =
        "use core/step1_probe;\n\n" ++
        "pub fn main(): i32 {\n" ++
        "    return step1_probe.run_entry();\n" ++
        "}\n";

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);
    try db.setInternalCore(true);
    const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 1);

    const probe_fid = FileId.fromInt(20);
    try db.setFilePackageId(probe_fid, .std_core);
    try db.symbol_table.markCoreKernelFile(probe_fid);
    try db.setFilePath(probe_fid, "core/step1_probe.cx");
    _ = try db.setInput(probe_fid, probe_src, .high);
    try db.discoverAndMountReachableUseGraph(&.{probe_fid}, .{
        .io = null,
        .vfs_map = &vfs_map,
        .default_durability = .high,
    });
    for (core_fids) |cfid| {
        _ = try db.resolveSignatures(cfid);
    }
    _ = try db.parseCst(probe_fid);
    _ = try db.resolveSignatures(probe_fid);

    const app_fid = FileId.fromInt(0);
    try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", app_src);

    var extra_fids: [CORE_MODULE_COUNT + 1]FileId = undefined;
    @memcpy(extra_fids[0..CORE_MODULE_COUNT], &core_fids);
    extra_fids[CORE_MODULE_COUNT] = probe_fid;

    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();
    try collectAllDiagnostics(&db, probe_fid, &sink);
    try collectAllDiagnostics(&db, app_fid, &sink);
    if (sink.diagnostics.items.len > 0) dumpUnexpectedDiagnostics("structured_async_step1_4tier", &sink);
    try std.testing.expectEqual(@as(usize, 0), sink.diagnostics.items.len);

    var report = try runOracleDiagnosed(
        allocator,
        "structured_async_step1_4tier",
        &db,
        app_fid,
        .{ .io = io, .extra_file_ids = &extra_fids },
    );
    defer report.deinit(allocator);
    if (!report.is_all_matching) std.debug.print("{s}\n", .{report.rendered_diff_table});
    try std.testing.expect(report.is_all_matching);
    // `base_val(20) + group_sum(32) + items[0](1) + items[2](13) + items[4](25) + bonus(1) = 92`:
    try std.testing.expectEqual(@as(i64, 92), report.outcomes[0].return_scalar_i64);
}

test "test_phase11_std03_step1_mir_vm_host_sys_shims_4tier_entropy_futex_and_loopback_socket" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const host_shim_src = if (builtin.os.tag == .windows)
        "use core/sys/windows.{\n" ++
            "    AF_INET,\n" ++
            "    BCRYPT_USE_SYSTEM_PREFERRED_RNG,\n" ++
            "    INVALID_SOCKET,\n" ++
            "    IPPROTO_UDP,\n" ++
            "    SOCK_DGRAM,\n" ++
            "    WINSOCK_VERSION_2_2,\n" ++
            "    Win32CertContext,\n" ++
            "    Win32SockaddrIn,\n" ++
            "    Win32SystemInfo,\n" ++
            "    Win32WsaData,\n" ++
            "    win32_bcrypt_gen_random,\n" ++
            "    win32_bind,\n" ++
            "    win32_cert_close_store,\n" ++
            "    win32_cert_enum_certificates_in_store,\n" ++
            "    win32_cert_open_system_store_w,\n" ++
            "    win32_closesocket,\n" ++
            "    win32_get_system_info,\n" ++
            "    win32_getsockname,\n" ++
            "    win32_wait_on_address,\n" ++
            "    win32_wsa_get_last_error,\n" ++
            "    win32_wsa_socket_w,\n" ++
            "    win32_wsa_startup,\n" ++
            "};\n\n" ++
            "pub fn main(): i32 {\n" ++
            "    var rand_buf: [u8; 32] = [0_u8; 32];\n" ++
            "    let rng_rc = unsafe {\n" ++
            "        win32_bcrypt_gen_random(\n" ++
            "            .null,\n" ++
            "            rand_buf.as_mut_ptr(),\n" ++
            "            32_u32,\n" ++
            "            BCRYPT_USE_SYSTEM_PREFERRED_RNG,\n" ++
            "        )\n" ++
            "    };\n" ++
            "    var any_nonzero = false;\n" ++
            "    var idx: usize = 0;\n" ++
            "    while idx < 32 {\n" ++
            "        if rand_buf[idx] != 0_u8 {\n" ++
            "            any_nonzero = true;\n" ++
            "        }\n" ++
            "        idx += 1;\n" ++
            "    }\n" ++
            "    let futex_word = 10_u32;\n" ++
            "    let mismatch_cmp = 99_u32;\n" ++
            "    let wait_rc = unsafe {\n" ++
            "        win32_wait_on_address((&raw futex_word) as *opaque, (&raw mismatch_cmp) as *opaque, 4_usize, 5_u32)\n" ++
            "    };\n" ++
            "    var sys_info = Win32SystemInfo {\n" ++
            "        arch_and_reserved: 0,\n" ++
            "        page_size: 0,\n" ++
            "        min_app_addr: .null,\n" ++
            "        max_app_addr: .null,\n" ++
            "        active_processor_mask: 0,\n" ++
            "        number_of_processors: 0,\n" ++
            "        processor_type: 0,\n" ++
            "        allocation_granularity: 0,\n" ++
            "        processor_level: 0,\n" ++
            "        processor_revision: 0,\n" ++
            "    };\n" ++
            "    unsafe { win32_get_system_info(&raw mut sys_info); }\n" ++
            "    var wsa_data = Win32WsaData {\n" ++
            "        version: 0,\n" ++
            "        high_version: 0,\n" ++
            "        max_sockets: 0,\n" ++
            "        max_udp_dg: 0,\n" ++
            "        vendor_info: .null,\n" ++
            "        description: [0_u8; 257],\n" ++
            "        system_status: [0_u8; 129],\n" ++
            "        reserved_pad: [0_u8; 6],\n" ++
            "    };\n" ++
            "    let wsa_rc = unsafe { win32_wsa_startup(WINSOCK_VERSION_2_2, &raw mut wsa_data) };\n" ++
            "    let sock = unsafe { win32_wsa_socket_w(AF_INET, SOCK_DGRAM, IPPROTO_UDP, .null, 0_u32, 0_u32) };\n" ++
            "    var bind_addr = Win32SockaddrIn {\n" ++
            "        sin_family: AF_INET as% u16,\n" ++
            "        sin_port: 0_u16,\n" ++
            "        sin_addr: [127_u8, 0_u8, 0_u8, 1_u8],\n" ++
            "        sin_zero: [0_u8; 8],\n" ++
            "    };\n" ++
            "    let bind_rc = unsafe { win32_bind(sock, (&raw bind_addr) as *opaque, 16_i32) };\n" ++
            "    var addr_len = 16_i32;\n" ++
            "    let name_rc = unsafe { win32_getsockname(sock, (&raw mut bind_addr) as *mut opaque, &raw mut addr_len) };\n" ++
            "    _ = unsafe { win32_closesocket(sock) };\n" ++
            "    let root_name: [u16; 5] = [82_u16, 79_u16, 79_u16, 84_u16, 0_u16];\n" ++
            "    let store = unsafe { win32_cert_open_system_store_w(0_usize, (&raw root_name[0])) };\n" ++
            "    let first_cert = unsafe { win32_cert_enum_certificates_in_store(store, .null) };\n" ++
            "    let has_cert = not first_cert.is_null() and unsafe { first_cert.*.cert_encoded_len } > 0_u32;\n" ++
            "    _ = unsafe { win32_cert_close_store(store, 0_u32) };\n" ++
            "    let ok_rng: i32 = if rng_rc == 0 and any_nonzero => 1 else 0;\n" ++
            "    let ok_futex: i32 = if wait_rc != 0 and sys_info.number_of_processors >= 1_u32 => 10 else 0;\n" ++
            "    let is_sock_valid = wsa_rc == 0 and sock != INVALID_SOCKET and bind_rc == 0;\n" ++
            "    let ok_sock: i32 = if is_sock_valid and name_rc == 0 and bind_addr.sin_port != 0_u16 => 100 else 0;\n" ++
            "    let ok_cert: i32 = if has_cert => 1000 else 0;\n" ++
            "    return ok_rng + ok_futex + ok_sock + ok_cert;\n" ++
            "}\n"
    else if (builtin.os.tag == .linux)
        "use core/sys/linux.{\n" ++
            "    AF_INET,\n" ++
            "    FUTEX_WAIT_PRIVATE,\n" ++
            "    IPPROTO_UDP,\n" ++
            "    PosixSockaddrIn,\n" ++
            "    PosixTimespec,\n" ++
            "    SC_NPROCESSORS_ONLN,\n" ++
            "    SOCK_CLOEXEC,\n" ++
            "    SOCK_DGRAM,\n" ++
            "    SOCK_NONBLOCK,\n" ++
            "    linux_bind,\n" ++
            "    linux_close,\n" ++
            "    linux_getsockname,\n" ++
            "    linux_socket,\n" ++
            "    linux_sys_futex,\n" ++
            "    linux_sys_getrandom,\n" ++
            "    linux_sysconf,\n" ++
            "};\n\n" ++
            "pub fn main(): i32 {\n" ++
            "    var rand_buf: [u8; 32] = [0_u8; 32];\n" ++
            "    let rng_n = unsafe { linux_sys_getrandom(rand_buf.as_mut_ptr(), 32_usize, 0_u32) };\n" ++
            "    let futex_word = 10_u32;\n" ++
            "    let ts = PosixTimespec { tv_sec: 0, tv_nsec: 1_000_000 };\n" ++
            "    let fut_rc = unsafe { linux_sys_futex(&raw futex_word, FUTEX_WAIT_PRIVATE, 99_u32, &raw ts) };\n" ++
            "    let cpus = unsafe { linux_sysconf(SC_NPROCESSORS_ONLN) };\n" ++
            "    let sock_fd = unsafe { linux_socket(AF_INET, SOCK_DGRAM | SOCK_NONBLOCK | SOCK_CLOEXEC, IPPROTO_UDP) };\n" ++
            "    var bind_addr = PosixSockaddrIn {\n" ++
            "        sin_family: AF_INET as% u16,\n" ++
            "        sin_port: 0_u16,\n" ++
            "        sin_addr: [127, 0, 0, 1],\n" ++
            "        sin_zero: [0; 8],\n" ++
            "    };\n" ++
            "    let bind_rc = unsafe { linux_bind(sock_fd, (&raw bind_addr) as *opaque, 16_u32) };\n" ++
            "    var addr_len = 16_u32;\n" ++
            "    let name_rc = unsafe { linux_getsockname(sock_fd, (&raw mut bind_addr) as *mut opaque, &raw mut addr_len) };\n" ++
            "    _ = unsafe { linux_close(sock_fd) };\n" ++
            "    let is_sys_ok = rng_n == 32 and fut_rc < 0 and cpus >= 1 and sock_fd >= 0;\n" ++
            "    return if is_sys_ok and bind_rc == 0 and name_rc == 0 and bind_addr.sin_port != 0_u16 => 1111 else 0;\n" ++
            "}\n"
    else
        "use core/sys/macos.{\n" ++
            "    AF_INET,\n" ++
            "    DarwinSockaddrIn,\n" ++
            "    IPPROTO_UDP,\n" ++
            "    SC_NPROCESSORS_ONLN,\n" ++
            "    SOCK_DGRAM,\n" ++
            "    ULF_NO_ERRNO,\n" ++
            "    UL_COMPARE_AND_WAIT,\n" ++
            "    darwin_bind,\n" ++
            "    darwin_close,\n" ++
            "    darwin_getentropy,\n" ++
            "    darwin_getsockname,\n" ++
            "    darwin_socket,\n" ++
            "    darwin_sysconf,\n" ++
            "    darwin_ulock_wait2,\n" ++
            "};\n\n" ++
            "pub fn main(): i32 {\n" ++
            "    var rand_buf: [u8; 32] = [0_u8; 32];\n" ++
            "    let rng_rc = unsafe { darwin_getentropy(rand_buf.as_mut_ptr(), 32_usize) };\n" ++
            "    let futex_word = 10_u32;\n" ++
            "    let ulock_op = UL_COMPARE_AND_WAIT | ULF_NO_ERRNO;\n" ++
            "    let fut_rc = unsafe { darwin_ulock_wait2(ulock_op, (&raw futex_word) as *opaque, 99_u64, 1_000_000_u64, 0_u64) };\n" ++
            "    let cpus = unsafe { darwin_sysconf(SC_NPROCESSORS_ONLN) };\n" ++
            "    let sock_fd = unsafe { darwin_socket(AF_INET, SOCK_DGRAM, IPPROTO_UDP) };\n" ++
            "    var bind_addr = DarwinSockaddrIn {\n" ++
            "        sin_len: 16,\n" ++
            "        sin_family: AF_INET as% u8,\n" ++
            "        sin_port: 0_u16,\n" ++
            "        sin_addr: [127, 0, 0, 1],\n" ++
            "        sin_zero: [0; 8],\n" ++
            "    };\n" ++
            "    let bind_rc = unsafe { darwin_bind(sock_fd, (&raw bind_addr) as *opaque, 16_u32) };\n" ++
            "    var addr_len = 16_u32;\n" ++
            "    let name_rc = unsafe { darwin_getsockname(sock_fd, (&raw mut bind_addr) as *mut opaque, &raw mut addr_len) };\n" ++
            "    _ = unsafe { darwin_close(sock_fd) };\n" ++
            "    let is_sys_ok = rng_rc == 0 and fut_rc <= 0 and cpus >= 1 and sock_fd >= 0;\n" ++
            "    return if is_sys_ok and bind_rc == 0 and name_rc == 0 and bind_addr.sin_port != 0_u16 => 1111 else 0;\n" ++
            "}\n";

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);
    try db.setInternalCore(true);
    const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 1);
    const app_fid = FileId.fromInt(0);
    try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", host_shim_src);

    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();
    try collectAllDiagnostics(&db, app_fid, &sink);
    if (sink.diagnostics.items.len > 0) dumpUnexpectedDiagnostics("host_sys_shims_step1_4tier", &sink);
    try std.testing.expectEqual(@as(usize, 0), sink.diagnostics.items.len);

    var report = try runOracleDiagnosed(
        allocator,
        "host_sys_shims_step1_4tier",
        &db,
        app_fid,
        .{ .io = io, .extra_file_ids = &core_fids },
    );
    defer report.deinit(allocator);
    if (!report.is_all_matching) std.debug.print("{s}\n", .{report.rendered_diff_table});
    try std.testing.expect(report.is_all_matching);
    try std.testing.expectEqual(@as(i64, 1111), report.outcomes[0].return_scalar_i64);
}

test "test_phase11_std03_tier1_inline_mod_future_arg_shared_close_and_channel_send_sync_4tier" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const inner_src =
        "use ../tier1_probe.parent_base;\n\n" ++
        "const K_OFFSET: i32 = 10;\n\n" ++
        "pub struct SharedGate {\n" ++
        "    pub val: i32,\n" ++
        "}\n\n" ++
        "impl SharedGate {\n" ++
        "    pub fn new(seed: i32): SharedGate {\n" ++
        "        return SharedGate { val: seed + K_OFFSET };\n" ++
        "    }\n\n" ++
        "    pub fn close(&self): i32 {\n" ++
        "        return self.val;\n" ++
        "    }\n" ++
        "}\n\n" ++
        "pub fn compute_with_parent(delta: i32): i32 {\n" ++
        "    return parent_base() + K_OFFSET + delta;\n" ++
        "}\n";

    const probe_src =
        "pub use ./tier1_probe/inner;\n" ++
        "use ./async.{TimeoutError, block_on, task_group, with_timeout, yield_now};\n\n" ++
        "pub struct Channel[T] {\n" ++
        "    raw_slot: *mut u8,\n" ++
        "}\n\n" ++
        "pub(super) fn parent_base(): i32 {\n" ++
        "    return 7;\n" ++
        "}\n\n" ++
        "async fn forward_future[T](fut: own Future[T]): T!TimeoutError {\n" ++
        "    return with_timeout(50_000_000_u64, own fut).await;\n" ++
        "}\n\n" ++
        "pub fn run_tier1_regressions(): i32 {\n" ++
        "    let gate = inner.SharedGate.new(4);\n" ++
        "    let first_close = gate.close();\n" ++
        "    let second_close = gate.close();\n" ++
        "    var dummy_byte: u8 = 0;\n" ++
        "    let chan = Channel[i32] { raw_slot: &raw mut dummy_byte };\n" ++
        "    let chan_ref = &chan;\n" ++
        "    let sync_ok = block_on(task_group(|grp| {\n" ++
        "        let child = grp.spawn(own async {\n" ++
        "            _ = chan_ref;\n" ++
        "            5_i32\n" ++
        "        });\n" ++
        "        child.join().await\n" ++
        "    }));\n" ++
        "    let inline_val = inner.compute_with_parent(3);\n" ++
        "    let async_res = block_on(forward_future(own async {\n" ++
        "        yield_now().await;\n" ++
        "        19_i32\n" ++
        "    }));\n" ++
        "    let async_val = match async_res {\n" ++
        "        .Ok(num) => num,\n" ++
        "        .Err(_) => return -1,\n" ++
        "    };\n" ++
        "    return first_close + second_close + sync_ok + inline_val + async_val;\n" ++
        "}\n";

    const app_src =
        "use core/tier1_probe;\n\n" ++
        "pub fn main(): i32 {\n" ++
        "    return tier1_probe.run_tier1_regressions();\n" ++
        "}\n";

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);
    try db.setInternalCore(true);

    const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 1);
    const probe_fid = FileId.fromInt(20);
    const inner_fid = FileId.fromInt(21);
    try db.setFilePackageId(probe_fid, .std_core);
    try db.symbol_table.markCoreKernelFile(probe_fid);
    try db.setFilePath(probe_fid, "core/tier1_probe.cx");
    _ = try db.setInput(probe_fid, probe_src, .low);

    try db.setFilePackageId(inner_fid, .std_core);
    try db.symbol_table.markCoreKernelFile(inner_fid);
    try db.setFilePath(inner_fid, "core/tier1_probe/inner.cx");
    _ = try db.setInput(inner_fid, inner_src, .low);

    try db.discoverAndMountReachableUseGraph(&.{ probe_fid, inner_fid }, .{
        .io = null,
        .vfs_map = &vfs_map,
        .default_durability = .high,
    });
    for (core_fids) |cfid| {
        _ = try db.resolveSignatures(cfid);
    }
    for ([_]FileId{ inner_fid, probe_fid }) |extra_probe_fid| {
        _ = try db.parseCst(extra_probe_fid);
        _ = try db.resolveSignatures(extra_probe_fid);
    }

    var extra_fids: [CORE_MODULE_COUNT + 2]FileId = undefined;
    @memcpy(extra_fids[0..CORE_MODULE_COUNT], &core_fids);
    extra_fids[CORE_MODULE_COUNT] = probe_fid;
    extra_fids[CORE_MODULE_COUNT + 1] = inner_fid;

    const app_fid = FileId.fromInt(0);
    try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", app_src);

    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();
    try collectAllDiagnostics(&db, inner_fid, &sink);
    try collectAllDiagnostics(&db, probe_fid, &sink);
    try collectAllDiagnostics(&db, app_fid, &sink);
    if (sink.diagnostics.items.len > 0) dumpUnexpectedDiagnostics("tier1_regressions_4tier", &sink);
    try std.testing.expectEqual(@as(usize, 0), sink.diagnostics.items.len);

    var report = try runOracleDiagnosed(
        allocator,
        "tier1_regressions_4tier",
        &db,
        app_fid,
        .{ .io = io, .extra_file_ids = &extra_fids },
    );
    defer report.deinit(allocator);
    if (!report.is_all_matching) std.debug.print("{s}\n", .{report.rendered_diff_table});
    try std.testing.expect(report.is_all_matching);
    try std.testing.expectEqual(@as(i64, 72), report.outcomes[0].return_scalar_i64);
}

test "test_std03_step1_redteam_and_gate_stage0_regressions_4tier" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const hash_traits_src =
        "pub trait Hasher {\n" ++
        "    fn write(&mut self, bytes: &[u8], /);\n" ++
        "    fn finish(&self): u64;\n" ++
        "}\n\n" ++
        "pub trait Hash {\n" ++
        "    fn hash[H: Hasher](&self, state: &mut H, /);\n" ++
        "}\n";

    const nested_derive_src =
        "use ../hash_traits.{Hash, Hasher};\n\n" ++
        "@derive(Copy, Equatable, Hash)\n" ++
        "pub struct TagPair {\n" ++
        "    pub low: u64,\n" ++
        "    pub high: u64,\n" ++
        "}\n";

    const probe_src =
        "pub use ./stage0_reg_probe/nested_derive;\n" ++
        "use ./async.{block_on, park_if_eq, task_group, with_timeout, yield_now};\n" ++
        "use ./atomic.AtomicU32;\n\n" ++
        "pub struct LockCell {\n" ++
        "    state: AtomicU32,\n" ++
        "}\n\n" ++
        "impl LockCell {\n" ++
        "    pub fn new(): LockCell => LockCell { state: AtomicU32.new(0_u32) };\n\n" ++
        "    pub fn read(&self): u32 => self.state.load(order: .Acquire);\n\n" ++
        "    pub fn with_lock[R](&self, body: ||: R, /): R {\n" ++
        "        self.state.store(9_u32, order: .Release);\n" ++
        "        defer self.state.store(0_u32, order: .Release);\n" ++
        "        return body();\n" ++
        "    }\n" ++
        "}\n\n" ++
        "impl AutoDrop for LockCell {\n" ++
        "    pub fn drop(&mut self) {\n" ++
        "        _ = self;\n" ++
        "    }\n" ++
        "}\n\n" ++
        "pub async fn make_async_val(val: i32, /): i32 {\n" ++
        "    yield_now().await;\n" ++
        "    return val;\n" ++
        "}\n\n" ++
        "pub fn wrap_sync_future(val: i32, /): Future[i32] {\n" ++
        "    return make_async_val(val);\n" ++
        "}\n\n" ++
        "pub async fn sleep_brief_ns(dur_ns: u64, /) {\n" ++
        "    let word = AtomicU32.new(1_u32);\n" ++
        "    with_timeout(dur_ns, park_if_eq((&raw word).cast[u32](), 1_u32)).await catch {};\n" ++
        "}\n\n" ++
        "fn peek_first(src: &[u8], /): u8 => if src.len() > 0 => src[0] else 0_u8;\n\n" ++
        "pub fn fill_half(dst: &mut [u8], /) {\n" ++
        "    if dst.len() > 0 and peek_first(dst) == 0_u8 {\n" ++
        "        dst[0] = 7_u8;\n" ++
        "    }\n" ++
        "    if dst.len() > 0 and peek_first(dst) == 7_u8 {\n" ++
        "        dst[0] = 8_u8;\n" ++
        "    }\n" ++
        "}\n\n" ++
        "pub fn run_stage0_regressions(): i32 {\n" ++
        "    let opt_fut: Future[i32]? = .Some(make_async_val(11));\n" ++
        "    let res_fut: Future[i32]!i32 = .Ok(make_async_val(13));\n" ++
        "    let v_opt = match opt_fut {\n" ++
        "        .Some(fut) => block_on(own fut),\n" ++
        "        .None => return -10,\n" ++
        "    };\n" ++
        "    let v_res = match res_fut {\n" ++
        "        .Ok(fut) => block_on(own fut),\n" ++
        "        .Err(_) => return -11,\n" ++
        "    };\n" ++
        "    let v_ret = block_on(wrap_sync_future(17));\n\n" ++
        "    let cell = LockCell.new();\n" ++
        "    let v_lock = cell.with_lock(||: i32 {\n" ++
        "        cell.read() as% i32\n" ++
        "    });\n\n" ++
        "    let v_spawn = block_on(task_group(|grp| {\n" ++
        "        let left_h = grp.spawn(own async {\n" ++
        "            sleep_brief_ns(2_000_000_u64).await;\n" ++
        "            20_i32\n" ++
        "        });\n" ++
        "        let right_h = grp.spawn(own async {\n" ++
        "            sleep_brief_ns(2_000_000_u64).await;\n" ++
        "            22_i32\n" ++
        "        });\n" ++
        "        left_h.join().await + right_h.join().await\n" ++
        "    }));\n\n" ++
        "    var buf: [u8; 8] = [0; 8];\n" ++
        "    fill_half(buf[0..4]);\n" ++
        "    return v_opt + v_res + v_ret + v_lock + v_spawn + (buf[0] as i32);\n" ++
        "}\n";

    const app_src =
        "use core/hash_traits.{Hash, Hasher};\n" ++
        "use core/stage0_reg_probe.{nested_derive, run_stage0_regressions};\n\n" ++
        "struct SumHasher {\n" ++
        "    acc: u64,\n" ++
        "}\n\n" ++
        "impl Hasher for SumHasher {\n" ++
        "    pub fn write(&mut self, bytes: &[u8], /) {\n" ++
        "        for byte_val in bytes {\n" ++
        "            self.acc = (self.acc *% 131_u64) +% (byte_val as u64);\n" ++
        "        }\n" ++
        "    }\n\n" ++
        "    pub fn finish(&self): u64 => self.acc;\n" ++
        "}\n\n" ++
        "fn hash_pair[T: Hash](item: &T, /): u64 {\n" ++
        "    var hasher = SumHasher { acc: 0_u64 };\n" ++
        "    item.hash(&mut hasher);\n" ++
        "    return hasher.finish();\n" ++
        "}\n\n" ++
        "pub fn main(): i32 {\n" ++
        "    let pair_a = nested_derive.TagPair { low: 3_u64, high: 5_u64 };\n" ++
        "    let pair_b = nested_derive.TagPair { low: 3_u64, high: 6_u64 };\n" ++
        "    let ha = hash_pair(&pair_a);\n" ++
        "    let hb = hash_pair(&pair_b);\n" ++
        "    let derive_ok: i32 = if ha != 0_u64 and ha != hb and pair_a != pair_b => 8 else 0;\n" ++
        "    return run_stage0_regressions() + derive_ok;\n" ++
        "}\n";

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);
    try db.setInternalCore(true);

    const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 1);
    const traits_fid = FileId.fromInt(19);
    const probe_fid = FileId.fromInt(20);
    const nested_fid = FileId.fromInt(22);

    try db.setFilePackageId(traits_fid, .std_core);
    try db.symbol_table.markCoreKernelFile(traits_fid);
    try db.setFilePath(traits_fid, "core/hash_traits.cx");
    _ = try db.setInput(traits_fid, hash_traits_src, .high);

    try db.setFilePackageId(probe_fid, .std_core);
    try db.symbol_table.markCoreKernelFile(probe_fid);
    try db.setFilePath(probe_fid, "core/stage0_reg_probe.cx");
    _ = try db.setInput(probe_fid, probe_src, .low);

    try db.setFilePackageId(nested_fid, .std_core);
    try db.symbol_table.markCoreKernelFile(nested_fid);
    try db.setFilePath(nested_fid, "core/stage0_reg_probe/nested_derive.cx");
    _ = try db.setInput(nested_fid, nested_derive_src, .low);

    try db.discoverAndMountReachableUseGraph(&.{ traits_fid, probe_fid, nested_fid }, .{
        .io = null,
        .vfs_map = &vfs_map,
        .default_durability = .high,
    });
    for (core_fids) |cfid| {
        _ = try db.resolveSignatures(cfid);
    }
    for ([_]FileId{ traits_fid, nested_fid, probe_fid }) |extra_probe_fid| {
        _ = try db.parseCst(extra_probe_fid);
        _ = try db.resolveSignatures(extra_probe_fid);
    }

    var extra_fids: [CORE_MODULE_COUNT + 3]FileId = undefined;
    @memcpy(extra_fids[0..CORE_MODULE_COUNT], &core_fids);
    extra_fids[CORE_MODULE_COUNT] = traits_fid;
    extra_fids[CORE_MODULE_COUNT + 1] = probe_fid;
    extra_fids[CORE_MODULE_COUNT + 2] = nested_fid;

    const app_fid = FileId.fromInt(0);
    try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", app_src);

    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();
    try collectAllDiagnostics(&db, traits_fid, &sink);
    try collectAllDiagnostics(&db, nested_fid, &sink);
    try collectAllDiagnostics(&db, probe_fid, &sink);
    try collectAllDiagnostics(&db, app_fid, &sink);
    if (sink.diagnostics.items.len > 0) dumpUnexpectedDiagnostics("stage0_reg_4tier", &sink);
    try std.testing.expectEqual(@as(usize, 0), sink.diagnostics.items.len);

    var report = try runOracleDiagnosed(
        allocator,
        "stage0_reg_4tier",
        &db,
        app_fid,
        .{ .io = io, .extra_file_ids = &extra_fids },
    );
    defer report.deinit(allocator);
    if (!report.is_all_matching) std.debug.print("{s}\n", .{report.rendered_diff_table});
    try std.testing.expect(report.is_all_matching);
    try std.testing.expectEqual(@as(i64, 108), report.outcomes[0].return_scalar_i64);

    // Also verify read-only range-slicing of `var` still emits `W0405`:
    const neg_w0405_src =
        "fn read_half(src: &[u8], /): u8 => if src.len() > 0 => src[0] else 0_u8;\n" ++
        "pub fn main(): i32 {\n" ++
        "    var unused_mut_arr: [u8; 8] = [0; 8];\n" ++
        "    return read_half(unused_mut_arr[0..4]) as i32;\n" ++
        "}\n";
    const neg_fid = FileId.fromInt(21);
    try mountUserSourceIntoDb(io, &db, &vfs_map, neg_fid, "src/neg_w0405.cx", neg_w0405_src);
    var neg_sink = DiagnosticSink.init(allocator);
    defer neg_sink.deinit();
    try collectAllDiagnostics(&db, neg_fid, &neg_sink);
    var saw_w0405 = false;
    for (neg_sink.diagnostics.items) |diag_item| {
        if (diag_item.code == .w0405_unused_mut_binding) saw_w0405 = true;
    }
    try std.testing.expect(saw_w0405);
}
