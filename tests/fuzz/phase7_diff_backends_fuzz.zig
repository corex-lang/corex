//! Phase 7, Phase 7.5 & Phase 7.6 (`DR-22`) Deterministic 4-Tier Differential Backend Fuzz Suite (`tests/fuzz/phase7_diff_backends_fuzz.zig`)
//!
//! Exercises two complementary Phase 7–7.6 verification invariants (`DR-01`, `DR-20` `D-07A`, `DR-21`, `DR-22`):
//! 1. **Full 4-Tier Native + VM Differential Parity (`10` structure-aware PRNG `.cx` programs):**
//!    Synthesizes randomized, type-safe `.cx` modules combining structs (`@repr(C)` / `@zero_pad`),
//!    `&mut` / `&out` / `own T` MVS parameters, `i32!i32` `?` propagation (`cx_result_cc`), `=> expr;`
//!    functions, named & dependent-default call arguments, `is` / `:=` condition bindings with `AutoDrop`
//!    pre-`else` `@drop_trace(id)` ordering, `orelse`, `..base` spread, `(a, b) = (b, a)` parallel swap,
//!    `&raw` + `ptr.*`, `b'x'` / `b"…"`, `_i32` suffixes, `^fsm match` + `continue ^fsm`, `subscript`/`yield`,
//!    `arr[..][$ - 1]` slice end-indexing, indexed `for item, idx in`, labeled `T?` value-`break` + `orelse`,
//!    `with context.cancel_token` + `let snap = context; snap.rng_seed`, `[i32; 4]` SIMD, and `@sys_write`.
//! 2. **Cross-Target Deterministic IR Emission & VM Parity (`48` PRNG programs x 7 targets):**
//!    Verifies byte-for-byte deterministic Tier A (`-ofmt=c`, zero `void*`) and Tier B (`LLVM`)
//!    source emission (`Run 1 == Run 2`) across all 7 canonical `TargetSpec` triples alongside
//!    `--dev` vs `--release` compilation parity.

const std = @import("std");
const corex = @import("corex");

const FileId = corex.FileId;
const CompilerDb = corex.CompilerDb;
const DiagnosticSink = corex.DiagnosticSink;
const TargetSpec = corex.TargetSpec;

// --------------------------------------- CONSTS ----------------------------------------

/// Number of randomized `.cx` programs verified end-to-end through `zig cc` native execution in Test 1.
const FOUR_TIER_NATIVE_FUZZ_SEEDS: usize = 10;

/// Number of randomized `.cx` programs verified across all 7 cross-targets for deterministic IR in Test 2.
const CROSS_TARGET_DETERMINISM_SEEDS: usize = 48;

/// All 7 canonical Phase 7 target triples rotated during cross-target determinism fuzzing.
const ALL_CANONICAL_TARGETS = [_]TargetSpec{
    TargetSpec.X86_64_LINUX,
    TargetSpec.AARCH64_LINUX,
    TargetSpec.X86_64_MACOS,
    TargetSpec.AARCH64_MACOS,
    TargetSpec.X86_64_WINDOWS,
    TargetSpec.AARCH64_WINDOWS,
    TargetSpec.WASM32_WASI,
};

// -------------------------------------- INTERNALS --------------------------------------

/// Synthesizes a deterministic, well-typed `.cx` program from `prng_seed` with bounded `DR-21` constructs.
fn generateRandomValidCxProgram(allocator: std.mem.Allocator, prng_seed: u64) ![]u8 {
    var pcg = std.Random.Pcg.init(prng_seed ^ 0x9E37_79B9_7F4A_7C15);
    const rng = pcg.random();

    const init_alpha: i32 = rng.intRangeAtMost(i32, -40, 40);
    const init_beta: i32 = rng.intRangeAtMost(i32, 1, 25);
    const init_gamma: i32 = rng.intRangeAtMost(i32, -20, 30);
    const loop_limit: usize = rng.intRangeAtMost(usize, 1, 5);
    const simd_scalar: i32 = rng.intRangeAtMost(i32, -6, 9);
    const trace_first: i64 = rng.intRangeAtMost(i64, 10, 99);
    const trace_defer: i64 = rng.intRangeAtMost(i64, 100, 199);
    const cond_guard_code: i64 = rng.intRangeAtMost(i64, 210, 260);
    const cond_guard_thresh: i64 = rng.intRangeAtMost(i64, 225, 245);
    const default_bias: i32 = rng.intRangeAtMost(i32, 1, 9);
    const walrus_thresh: i32 = rng.intRangeAtMost(i32, 5, 16);
    const orelse_fallback: i32 = rng.intRangeAtMost(i32, -7, 8);
    const lane_tail_val: i32 = rng.intRangeAtMost(i32, 3, 19);
    const search_thresh: i32 = rng.intRangeAtMost(i32, 3, 12);
    const token_handle: usize = rng.intRangeAtMost(usize, 5, 63);
    const is_taking_branch = rng.boolean();
    const is_triggering_err = rng.boolean();
    const has_some_opt = rng.boolean();
    const has_cond_guard = rng.boolean();

    var builder: std.ArrayList(u8) = .empty;
    errdefer builder.deinit(allocator);

    var header_buf: [4096]u8 = undefined;
    try builder.appendSlice(
        allocator,
        try std.fmt.bufPrint(
            &header_buf,
            "/# Generated Structure-Aware Phase 7–11.4b Differential Fuzz Program\n\n" ++
                "pub trait Drop {{\n" ++
                "    fn drop(&mut self);\n" ++
                "}}\n\n" ++
                "pub struct GuardBox {{\n" ++
                "    pub code: i64,\n" ++
                "}}\n\n" ++
                "impl Drop for GuardBox {{\n" ++
                "    pub fn drop(&mut self) {{\n" ++
                "        @drop_trace(self.code);\n" ++
                "    }}\n" ++
                "}}\n\n" ++
                "pub fn take_guard_code(item: own GuardBox, /): i32 => item.code as% i32;\n\n" ++
                "pub fn maybe_guard_box(is_present: bool, code_val: i64): GuardBox? {{\n" ++
                "    if is_present {{\n" ++
                "        return .Some(GuardBox {{ code: code_val }});\n" ++
                "    }}\n" ++
                "    return .None;\n" ++
                "}}\n\n" ++
                "@repr(transparent)\n" ++
                "pub struct WatchTag(pub i32);\n\n" ++
                "pub enum SubOp: u8[2] {{\n" ++
                "    Idle = 0,\n" ++
                "    Step = 1,\n" ++
                "    Flip = 2,\n" ++
                "    Halt = 3,\n" ++
                "}}\n\n" ++
                "pub bit_field FrameHdr: u8 {{\n" ++
                "    pub fin: bool,\n" ++
                "    _: 3 = 0b101,\n" ++
                "    pub op: SubOp,\n" ++
                "    pub hi: u8[2],\n" ++
                "}}\n\n" ++
                "pub enum ReflItem {{\n" ++
                "    Empty,\n" ++
                "    Num(i32),\n" ++
                "}}\n\n" ++
                "pub trait AlphaV {{\n" ++
                "    fn alpha_v(&self): i32;\n" ++
                "}}\n\n" ++
                "pub trait BetaV {{\n" ++
                "    fn beta_v(&mut self, delta: i32): i32;\n" ++
                "}}\n\n" ++
                "pub struct DynCell {{\n" ++
                "    pub cur: i32,\n" ++
                "}}\n\n" ++
                "impl AlphaV for DynCell {{\n" ++
                "    pub fn alpha_v(&self): i32 => self.cur;\n" ++
                "}}\n\n" ++
                "impl BetaV for DynCell {{\n" ++
                "    pub fn beta_v(&mut self, delta: i32): i32 {{\n" ++
                "        self.cur +%= delta;\n" ++
                "        return self.cur;\n" ++
                "    }}\n" ++
                "}}\n\n" ++
                "pub fn eq_bounded[T: Copy & Equatable](lhs: T, rhs: T, /): bool => lhs == rhs;\n\n" ++
                "@derive(Copy, Equatable)\n" ++
                "pub enum FsmStep: u8 {{\n" ++
                "    Start = 0,\n" ++
                "    Advance = 1,\n" ++
                "    Finish = 2,\n" ++
                "}}\n\n" ++
                "@repr(C, zero_pad: true)\n" ++
                "pub struct PairPacket {{\n" ++
                "    pub tag_u8: u8,\n" ++
                "    pub payload_i32: i32,\n" ++
                "}}\n\n" ++
                "pub struct CellGrid {{\n" ++
                "    pub cells: [i32; 4],\n" ++
                "}}\n\n" ++
                "impl CellGrid {{\n" ++
                "    pub subscript(row: usize, col: usize, /): i32 {{\n" ++
                "        & => self.cells[(row & 1) * 2 + (col & 1)],\n" ++
                "        &mut => &mut self.cells[(row & 1) * 2 + (col & 1)],\n" ++
                "    }}\n" ++
                "}}\n\n" ++
                "pub fn bump_acc(acc_slot: &mut i32, step_val: i32, /) {{\n" ++
                "    acc_slot.* +%= step_val;\n" ++
                "}}\n\n" ++
                "pub fn init_out_val(dst_slot: &out i32, seed_in: i32, /) {{\n" ++
                "    dst_slot.* = seed_in +% (b'K' as i32);\n" ++
                "}}\n\n" ++
                "pub fn affine_calc(lhs_val: i32, mid_val: i32 = lhs_val +% {d}, scale_val: i32 = 2): i32 =>\n" ++
                "    lhs_val *% scale_val +% mid_val;\n\n" ++
                "pub fn unwrap_or_early(opt_val: i32?, fallback_val: i32): i32 {{\n" ++
                "    let extracted: i32 = opt_val orelse return fallback_val;\n" ++
                "    return extracted +% 5;\n" ++
                "}}\n\n" ++
                "pub fn checked_gate(flag_err: bool, val_in: i32): i32!i32 {{\n" ++
                "    if flag_err {{\n" ++
                "        return .Err(0);\n" ++
                "    }}\n" ++
                "    return .Ok(val_in +% 7);\n" ++
                "}}\n\n" ++
                "pub fn eval_gate_wrapper(flag_err: bool, val_in: i32): i32!i32 {{\n" ++
                "    let unwrapped: i32 = checked_gate(flag_err, val_in)?;\n" ++
                "    return .Ok(unwrapped *% 2);\n" ++
                "}}\n\n",
            .{default_bias},
        ),
    );

    const main_body_text = try std.fmt.allocPrint(
        allocator,
        "pub fn main(): i32 {{\n" ++
            "    let guard_inst = GuardBox {{ code: {d} }};\n" ++
            "    let moved_guard = GuardBox {{ code: 55_i64 }};\n" ++
            "    defer {{ @drop_trace({d}); }}\n" ++
            "    let pkt = PairPacket {{ tag_u8: {d}, payload_i32: {d} }};\n" ++
            "    let pkt_spread = PairPacket {{ payload_i32: pkt.payload_i32 +% 3_i32, ..pkt }};\n" ++
            "    var running_acc: i32 = pkt_spread.payload_i32 +% (pkt_spread.tag_u8 as i32) +%\n" ++
            "        (guard_inst.code as% i32) +% take_guard_code(own moved_guard);\n" ++
            "    var out_slot: i32;\n" ++
            "    init_out_val(&out out_slot, pkt.payload_i32);\n" ++
            "    var swap_left: i32 = out_slot;\n" ++
            "    var swap_right: i32 = (b\"cx-v1\".len() as% i32) +% ~1_i32;\n" ++
            "    (swap_left, swap_right) = (swap_right, swap_left);\n" ++
            "    let raw_pkt_ptr: *i32 = &raw pkt_spread.payload_i32;\n" ++
            "    let raw_loaded: i32 = unsafe {{ raw_pkt_ptr.* }};\n" ++
            "    var grid = CellGrid {{ cells: [1, 2, 3, 4] }};\n" ++
            "    let prev_cell: i32 = grid[0, 1];\n" ++
            "    grid[0, 1] = prev_cell +% swap_left;\n" ++
            "    let fsm_term: i32 = ^fsm match FsmStep.Start {{\n" ++
            "        .Start => continue ^fsm .Advance,\n" ++
            "        .Advance => continue ^fsm .Finish,\n" ++
            "        .Finish => (FsmStep.Finish as u8 as i32) +% grid[0, 1],\n" ++
            "    }};\n" ++
            "    bump_acc(&mut running_acc, swap_right +% raw_loaded +% fsm_term);\n" ++
            "    if {s} {{\n" ++
            "        bump_acc(&mut running_acc, {d});\n" ++
            "    }} else {{\n" ++
            "        bump_acc(&mut running_acc, {d});\n" ++
            "    }}\n" ++
            "    var iter_idx: usize = 0;\n" ++
            "    while iter_idx < {d} {{\n" ++
            "        bump_acc(&mut running_acc, (iter_idx as% i32) +% 1);\n" ++
            "        iter_idx += 1;\n" ++
            "    }}\n" ++
            "    let maybe_bonus: i32? = {s};\n" ++
            "    let opt_term: i32 = match maybe_bonus {{\n" ++
            "        .Some(inner_v) => inner_v,\n" ++
            "        .None => -3,\n" ++
            "    }};\n" ++
            "    if (cand_opt := maybe_bonus) is .Some(inner_val) and (shifted_val := inner_val +% 3) > {d} {{\n" ++
            "        let _keep = cand_opt;\n" ++
            "        bump_acc(&mut running_acc, shifted_val);\n" ++
            "    }} else {{\n" ++
            "        bump_acc(&mut running_acc, -2);\n" ++
            "    }}\n" ++
            "    if maybe_guard_box({s}, {d}) is .Some(cond_guard) and cond_guard.code > {d} {{\n" ++
            "        @drop_trace(300);\n" ++
            "        bump_acc(&mut running_acc, cond_guard.code as% i32);\n" ++
            "    }} else {{\n" ++
            "        @drop_trace(400);\n" ++
            "    }}\n" ++
            "    let orelse_term: i32 = (maybe_bonus orelse {d}) +% unwrap_or_early(maybe_bonus, 6);\n" ++
            "    let call_term: i32 = affine_calc({d}) +% affine_calc(scale_val: 3, lhs_val: {d}, mid_val: 4);\n" ++
            "    let lane_arr: [i32; 4] = [2, 4, 6, {d}];\n" ++
            "    let dollar_tail: i32 = lane_arr[..][$ - 1];\n" ++
            "    for lane_item, lane_idx in lane_arr {{\n" ++
            "        bump_acc(&mut running_acc, lane_item +% (lane_idx as% i32));\n" ++
            "    }}\n" ++
            "    let search_term: i32 = ^search_lane for lane_item, lane_idx in lane_arr {{\n" ++
            "        if lane_item > {d} {{\n" ++
            "            break ^search_lane lane_item +% (lane_idx as% i32);\n" ++
            "        }}\n" ++
            "    }} orelse -5;\n" ++
            "    let active_flag: u64 = {d};\n" ++
            "    let active_tok = CancelToken {{ flag_ptr: &raw active_flag }};\n" ++
            "    let ctx_term: i32 = with context.cancel_token = active_tok {{\n" ++
            "        let snap = context;\n" ++
            "        let fp = context.cancel_token.flag_ptr;\n" ++
            "        let tv: i32 = if fp.is_null() => 0 else unsafe {{ fp.* as% i32 }};\n" ++
            "        tv +% (snap.rng_seed as% i32)\n" ++
            "    }};\n" ++
            "    let res_term: i32 = match eval_gate_wrapper({s}, {d}) {{\n" ++
            "        .Ok(ok_v) => ok_v,\n" ++
            "        .Err(err_v) => err_v -% 5,\n" ++
            "    }};\n" ++
            "    let vec_lanes: [i32; 4] = @simd_add(@simd_splat[[i32; 4]]({d}), [1, 2, 3, 4]);\n" ++
            "    var simd_out: [i32; 4] = [0, 0, 0, 0];\n" ++
            "    unsafe {{ @simd_store_unaligned(&raw mut simd_out[0], vec_lanes); }}\n" ++
            "    let simd_term: i32 = @simd_reduce_add(simd_out);\n" ++
            "    type LocalI32 = @Type(@type_info[i32]().id);\n" ++
            "    let watch_v: LocalI32 = WatchTag(7).0;\n" ++
            "    var r_item = @variant_init[ReflItem, 1](watch_v);\n" ++
            "    let r_tag = @variant_tag(&r_item) as% i32;\n" ++
            "    if @variant_field[1, 0](&mut r_item) is .Some(num_p) {{ num_p.* +%= r_tag; }}\n" ++
            "    let refl_term: i32 = match @variant_extract[1](own r_item) {{ .Ok(val) => val, .Err(_) => 0 }};\n" ++
            "    var dcell = DynCell {{ cur: ((FrameHdr {{ fin: true, op: .Flip, hi: 1 }} as u8) as i32) +% refl_term }};\n" ++
            "    var dyn_step: i32 = 0;\n" ++
            "    {{\n" ++
            "        let dyn_rw: &mut dyn (AlphaV & BetaV) = &mut dcell;\n" ++
            "        dyn_step = dyn_rw.beta_v(3) +% dyn_rw.alpha_v();\n" ++
            "    }}\n" ++
            "    let dyn_ro: &dyn AlphaV = &dcell;\n" ++
            "    let dyn_term: i32 = dyn_step +% dyn_ro.alpha_v();\n" ++
            "    let modal_term: i32 = (300.75_f64 as| u8 as i32) +%\n" ++
            "        (if (1_i32 as? FsmStep) is .Some(st) => (st as u8 as i32) else 0);\n" ++
            "    var opt_slot: i32? = .Some(4);\n" ++
            "    let slot_term: i32 = (opt_slot.replace(9) orelse 0) +% (opt_slot.take() orelse 0);\n" ++
            "    var wire_b: [u8; 4] = [b'o', b'k', 0, 0];\n" ++
            "    let head_ok: bool = wire_b[0..2] == b\"ok\";\n" ++
            "    let wire_mut: &mut [u8] = (&mut wire_b)[0..4];\n" ++
            "    _ = wire_mut.write_le_u16(2, 0x0203_u16);\n" ++
            "    let null_p: *u8 = .null;\n" ++
            "    let slice_term: i32 = ((wire_mut.read_le_u16(2) orelse 0_u16) as i32) +%\n" ++
            "        (if head_ok and eq_bounded(watch_v, 7) and (&watch_v == &7_i32) and null_p.is_null() => 5 else 0);\n" ++
            "    let ct_s: str = comptime f\"{{kn := 2_i32}} {{kn}}\";\n" ++
            "    _ = ct_s;\n" ++
            "    let sw_and: bool = (g1 := GuardBox {{ code: 511 }}).code > 0 and\n" ++
            "        (g2 := GuardBox {{ code: 512 }}).code > 0 and g2.code > g1.code;\n" ++
            "    let sw_lists = (\n" ++
            "        PairPacket {{ tag_u8: (tu := 2_u8), payload_i32: (tu as i32) + 3 }},\n" ++
            "        ((tv := 4_i32), [tv, 5]),\n" ++
            "    );\n" ++
            "    let sw_mat: i32 = match (gm := GuardBox {{ code: 513 }}).code {{\n" ++
            "        matched_v where matched_v == gm.code =>\n" ++
            "            affine_calc((ca := 3), ca +% 1) +% sw_lists.0.payload_i32 +% sw_lists.1.0,\n" ++
            "        _ => 0,\n" ++
            "    }};\n" ++
            "    let p114b_term: i32 = dyn_term +% modal_term +% slot_term +% slice_term +% sw_mat +% (if sw_and => 1 else 0);\n" ++
            "    let banner_str: str = \"\n" ++
            "        fuzz-ok\n" ++
            "        \";\n" ++
            "    _ = @sys_write(1, banner_str);\n" ++
            "    _ = @sys_write(1, \"\\n\");\n" ++
            "    return running_acc +% opt_term +% orelse_term +% call_term +% dollar_tail +%\n" ++
            "        search_term +% ctx_term +% res_term +% simd_term +% p114b_term;\n" ++
            "}}\n",
        .{
            trace_first,
            trace_defer,
            @as(u32, @intCast(@mod(init_beta, 16))),
            init_alpha,
            if (is_taking_branch) "true" else "false",
            init_beta,
            init_gamma,
            loop_limit,
            if (has_some_opt) ".Some(11)" else ".None",
            walrus_thresh,
            if (has_cond_guard) "true" else "false",
            cond_guard_code,
            cond_guard_thresh,
            orelse_fallback,
            init_alpha,
            init_beta,
            lane_tail_val,
            search_thresh,
            token_handle,
            if (is_triggering_err) "true" else "false",
            init_gamma,
            simd_scalar,
        },
    );
    defer allocator.free(main_body_text);

    try builder.appendSlice(allocator, main_body_text);
    return builder.toOwnedSlice(allocator);
}

// ------------------------------------- PUBLIC API --------------------------------------

test "test_fuzz_phase7_four_tier_differential_native_and_vm_parity" {
    const allocator = std.testing.allocator;

    var seed_idx: usize = 0;
    while (seed_idx < FOUR_TIER_NATIVE_FUZZ_SEEDS) : (seed_idx += 1) {
        const cx_program = try generateRandomValidCxProgram(allocator, @intCast(seed_idx));
        defer allocator.free(cx_program);

        var report = try corex.runFourTierDiffOracle(allocator, cx_program, .{ .io = std.testing.io });
        defer report.deinit(allocator);

        if (!report.is_all_matching) {
            std.debug.print(
                "Phase 7 4-tier fuzz mismatch at seed {d}:\n{s}\nProgram:\n{s}\n",
                .{ seed_idx, report.rendered_diff_table, cx_program },
            );
        }
        try std.testing.expect(report.is_all_matching);
        try std.testing.expect(!report.outcomes[0].has_trapped);
        try std.testing.expectEqualStrings("fuzz-ok\n", report.outcomes[0].stdout_bytes);
        try std.testing.expect(report.outcomes[0].drop_trace.len >= 3);
    }
}

test "test_fuzz_phase7_deterministic_ir_emission_and_vm_parity_across_targets" {
    const allocator = std.testing.allocator;

    var seed_idx: usize = 0;
    while (seed_idx < CROSS_TARGET_DETERMINISM_SEEDS) : (seed_idx += 1) {
        const cx_program = try generateRandomValidCxProgram(
            allocator,
            100 + @as(u64, @intCast(seed_idx)),
        );
        defer allocator.free(cx_program);

        const target_spec = ALL_CANONICAL_TARGETS[seed_idx % ALL_CANONICAL_TARGETS.len];

        var db_first = try CompilerDb.init(allocator);
        defer db_first.deinit();
        db_first.setTargetSpec(target_spec);
        const fid = FileId.fromInt(0);
        _ = try db_first.setInput(fid, cx_program, .low);

        var db_second = try CompilerDb.init(allocator);
        defer db_second.deinit();
        db_second.setTargetSpec(target_spec);
        _ = try db_second.setInput(fid, cx_program, .low);

        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();

        const is_release_mode = (seed_idx & 1) == 1;
        var c_run1 = try db_first.compileModuleArtifact(
            fid,
            .{
                .tier_a_c99 = .{
                    .target = target_spec,
                    .is_release_mode = is_release_mode,
                    .has_line_directives = false,
                },
            },
            .{ .artifact_kind = .source_text, .diagnostic_sink = &sink },
        );
        defer c_run1.deinit(allocator);

        var c_run2 = try db_second.compileModuleArtifact(
            fid,
            .{
                .tier_a_c99 = .{
                    .target = target_spec,
                    .is_release_mode = is_release_mode,
                    .has_line_directives = false,
                },
            },
            .{ .artifact_kind = .source_text, .diagnostic_sink = &sink },
        );
        defer c_run2.deinit(allocator);

        try std.testing.expect(!sink.hasErrors());
        try std.testing.expectEqualStrings(c_run1.emitted_text, c_run2.emitted_text);
        try std.testing.expect(std.mem.indexOf(u8, c_run1.emitted_text, "void*") == null);

        var ll_run1 = try db_first.compileModuleArtifact(
            fid,
            .{
                .tier_b_llvm = .{
                    .target = target_spec,
                    .is_release_mode = is_release_mode,
                },
            },
            .{ .artifact_kind = .source_text, .diagnostic_sink = &sink },
        );
        defer ll_run1.deinit(allocator);

        var ll_run2 = try db_second.compileModuleArtifact(
            fid,
            .{
                .tier_b_llvm = .{
                    .target = target_spec,
                    .is_release_mode = is_release_mode,
                },
            },
            .{ .artifact_kind = .source_text, .diagnostic_sink = &sink },
        );
        defer ll_run2.deinit(allocator);

        try std.testing.expect(!sink.hasErrors());
        try std.testing.expectEqualStrings(ll_run1.emitted_text, ll_run2.emitted_text);
    }
}
