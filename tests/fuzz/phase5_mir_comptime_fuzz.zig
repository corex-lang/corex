//! Phase 5, Phase 7.5 & Phase 7.6 Deterministic HIR, MIR, Comptime VM, Optimizer & `DR-22` Fuzzing Suite (`tests/fuzz/phase5_mir_comptime_fuzz.zig`)
//!
//! Exercises three complementary verification invariants across the Phase 5–7.6 middle-end:
//! 1. **Fault Tolerance & Verifier Soundness (`>= 400` iterations):** Combines Phase 5 & `DR-21`..`DR-32`
//!    `.cx` constructs (`T!E` `?`/`catch`, `is`, `:=`, `orelse`, `$` indexing/slicing, indexed
//!    `for item, idx in`, labeled `^lbl` `T?` value-`break` loops, `=> expr;`, named/default args,
//!    `with context`, `@soa`, `bit_field`, `@derive(From)`, `comptime if`/`for`, `defer`/`errdefer`,
//!    `&out`, `own T`, `ptr.*`, `&raw`, `..base`, `(a, b) = (b, a)`, `^fsm match`, and `subscript`/`yield`)
//!    with malformed snippets and byte perturbations, asserting zero leaks and `V1`–`V6` `MirVerifier`
//!    acceptance whenever `!diagnostics.hasErrors()`.
//! 2. **Differential `--dev` vs `--release` `MirVm` Parity (`>= 200` programs x 2 target layouts):**
//!    Generates structure-aware, well-typed multi-function `.cx` programs exercising `DR-21` & `DR-22`
//!    features and evaluates `entry_main(seed)` on `--dev` vs `--release` across `NATIVE_64` and `WASM32`.
//! 3. **Incremental `CompilerDb` Stages 10–13 Parity (`>= 120` revisions):** Mutates a multi-item `.cx`
//!    module in a persistent `CompilerDb` vs a fresh scratch `CompilerDb`, asserting 100% fingerprint
//!    and value parity across `lowerDefHir`, `buildDefMir`, `evalComptimeDef`, and `optimizeMirModule`.

const std = @import("std");
const corex = @import("corex");

const mir = corex.mir;
const mir_vm = corex.mir_vm;
const mir_opt = corex.mir_opt;
const FileId = corex.FileId;
const DefId = corex.DefId;
const Durability = corex.Durability;
const Fingerprint128 = corex.Fingerprint128;
const QueryKey = corex.QueryKey;
const CompilerDb = corex.CompilerDb;
const DiagnosticSink = corex.DiagnosticSink;
const TargetLayout = corex.TargetLayout;
const RegSlot = corex.RegSlot;
const RodataPool = mir_vm.RodataPool;
const MirVm = corex.MirVm;
const MirSourceBundle = mir.MirSourceBundle;
const MirOptConfig = mir_opt.MirOptConfig;
const MirOptModuleResult = mir_opt.MirOptModuleResult;

// ---------------------------------------- TYPES ----------------------------------------

/// Deterministic scalar outcome or trap classification when evaluating `entry_main` in `MirVm`.
const DifferentialOutcome = union(enum) {
    /// Normal termination returning a 64-bit signed scalar register.
    scalar_i64: i64,
    /// Deterministic compile-time / VM trap error (`IntegerOverflow`, `ArithmeticTrap`, etc.).
    vm_trap: mir_vm.VmEvalError,
};

// --------------------------------------- CONSTS ----------------------------------------

/// Number of mutated/malformed `.cx` modules verified in `test_fuzz_phase5_malformed_and_mutated_hir_mir_fault_tolerance`.
const MALFORMED_HIR_MIR_ITERATIONS: usize = 420;

/// Number of generated well-typed `.cx` programs verified in `test_fuzz_phase5_differential_dev_vs_release_mir_vm_parity`.
const DIFFERENTIAL_DEV_RELEASE_ITERATIONS: usize = 210;

/// Number of incremental `CompilerDb` revision steps verified in `test_fuzz_phase5_incremental_compiler_db_stages_10_to_13_parity`.
const INCREMENTAL_DB_ITERATIONS: usize = 128;

/// Valid Phase 5 & `Phase 11.4a` (`DR-21`..`DR-32`) seed items covering all `AST -> HIR -> MIR` desugarings.
const PHASE5_SEED_ITEMS = [_][]const u8{
    "pub const ENABLE_FAST_PATH: bool = true;\n",
    "pub struct IoFault { pub code: i32 }\n",
    "@derive(From)\npub enum PipelineErr { Io(IoFault), BadInput, }\n",
    "@derive(Equatable, Clone)\npub struct RowPoint { pub x: i32, pub y: i32 }\n",
    "pub bit_field RegControl: u16 { pub is_active: bool, pub mode_bits: u16[15] }\n",
    "pub fn scale_pipe(val: i32, factor: i32): i32 => val * factor + 1;\n",
    "pub fn generic_mix(lhs: Number, rhs: Number): Number => lhs + rhs;\n",
    "pub fn fetch_checked(is_ok: bool): i32!IoFault {\n" ++
        "    if is_ok { return .Ok(12); }\n" ++
        "    return .Err(IoFault { code: 7 });\n" ++
        "}\n",
    "pub fn affine_default(lhs: i32, rhs: i32 = lhs + 3, scale: i32 = 2): i32 => lhs * scale + rhs;\n",
    "pub fn lift_pipeline(is_ok: bool, seed: i32): i32!PipelineErr {\n" ++
        "    var err_trace: i32 = 0;\n" ++
        "    errdefer { err_trace += 1; }\n" ++
        "    let base = fetch_checked(is_ok)?;\n" ++
        "    let piped = scale_pipe(seed, 2);\n" ++
        "    return .Ok(piped + base + err_trace);\n" ++
        "}\n",
    "pub fn recover_and_loop(opt_in: i32?, is_ok: bool): i32 {\n" ++
        "    let start_val = opt_in orelse return 0;\n" ++
        "    let lifted = lift_pipeline(is_ok, start_val) catch |err| match err {\n" ++
        "        .Io(fault) => fault.code,\n" ++
        "        .BadInput => -1,\n" ++
        "    };\n" ++
        "    var acc: i32 = lifted;\n" ++
        "    for step in 0..3 { acc += step; }\n" ++
        "    var rem_steps: i32 = 2;\n" ++
        "    while rem_steps > 0 { acc += 1; rem_steps -= 1; }\n" ++
        "    return acc;\n" ++
        "}\n",
    "pub fn soa_and_bitfield_ops(): i32 {\n" ++
        "    var pts: @soa [RowPoint; 2] = @default_init[@soa [RowPoint; 2]]();\n" ++
        "    pts[0].x = 4;\n" ++
        "    pts.y[1] += 6;\n" ++
        "    var reg = RegControl { is_active: true, mode_bits: 9 };\n" ++
        "    reg.mode_bits = 11;\n" ++
        "    let bonus: i32 = comptime if ENABLE_FAST_PATH { 5 } else { 1 };\n" ++
        "    var unrolled: i32 = 0;\n" ++
        "    comptime for idx in 0..2 { unrolled += idx; }\n" ++
        "    defer { unrolled += 0; }\n" ++
        "    return pts[0].x + pts[1].y + (reg.mode_bits as i32) + bonus + unrolled;\n" ++
        "}\n",
    "pub struct LanePair {\n    pub lanes: [i32; 2],\n}\n" ++
        "impl LanePair {\n" ++
        "    pub subscript(idx: usize, /): i32 {\n" ++
        "        & { yield self.lanes[idx]; },\n" ++
        "        &mut { yield &mut self.lanes[idx]; }\n" ++
        "    }\n" ++
        "}\n",
    "pub fn dr21_flow_and_search(opt_in: i32?, seed_in: i32): i32 {\n" ++
        "    let base_val: i32 = opt_in orelse return 5;\n" ++
        "    let bonus_val: i32 = if (cand_opt := opt_in) is .Some(inner_val) and (shifted_val := inner_val + 2) > 3 {\n" ++
        "        let _keep = cand_opt;\n" ++
        "        affine_default(scale: 3, lhs: shifted_val)\n" ++
        "    } else {\n" ++
        "        affine_default(seed_in)\n" ++
        "    };\n" ++
        "    let nums: [i32; 4] = [base_val, bonus_val, 7, 11];\n" ++
        "    let head_sub: &[i32] = nums[..$ - 1];\n" ++
        "    var idx_acc: i32 = nums[$ - 1] + head_sub[$ - 1];\n" ++
        "    for item_val, item_idx in nums {\n" ++
        "        idx_acc += item_val + (item_idx as% i32);\n" ++
        "    }\n" ++
        "    let found_val: i32 = ^search for item_val, item_idx in nums {\n" ++
        "        if item_val > 8 {\n" ++
        "            break ^search item_val + (item_idx as% i32);\n" ++
        "        }\n" ++
        "    } orelse 2;\n" ++
        "    return idx_acc + found_val;\n" ++
        "}\n",
    "pub fn dr21_scoped_context(): i64 {\n" ++
        "    let local_flag: u64 = 9;\n" ++
        "    let local_tok = CancelToken { flag_ptr: &raw local_flag };\n" ++
        "    return with context.cancel_token = local_tok {\n" ++
        "        let fp = context.cancel_token.flag_ptr;\n" ++
        "        let tv: i64 = if fp.is_null() => 0_i64 else unsafe { fp.* as% i64 };\n" ++
        "        tv + (context.rng_seed as% i64)\n" ++
        "    };\n" ++
        "}\n",
    "pub fn consume_fault_into(fault_in: own IoFault, out_code: &out i32, /) {\n" ++
        "    out_code.* = fault_in.code + (b'A' as i32);\n" ++
        "}\n" ++
        "pub fn dr22_mvs_fsm_and_swap(flag: bool): i32 {\n" ++
        "    enum FsmStep: u8 { Start = 0, Advance = 1, Done = 2 }\n" ++
        "    let fault = IoFault { code: 6_i32 };\n" ++
        "    var out_v: i32;\n" ++
        "    consume_fault_into(own fault, &out out_v);\n" ++
        "    let pt_base = RowPoint { x: 2, y: 8 };\n" ++
        "    let pt_next = RowPoint { x: out_v, ..pt_base };\n" ++
        "    var swap_a: i32 = pt_next.x;\n" ++
        "    var swap_b: i32 = pt_next.y + (flag as i32) + (b\"ok\".len() as% i32);\n" ++
        "    (swap_a, swap_b) = (swap_b, swap_a);\n" ++
        "    let raw_p: *i32 = &raw swap_a;\n" ++
        "    let fsm_bonus: i32 = ^fsm match FsmStep.Start {\n" ++
        "        .Start => continue ^fsm .Advance,\n" ++
        "        .Advance => continue ^fsm .Done,\n" ++
        "        .Done => (FsmStep.Done as u8 as i32),\n" ++
        "    };\n" ++
        "    return unsafe { raw_p.* } + swap_b + fsm_bonus;\n" ++
        "}\n",
    "@repr(transparent)\npub struct WatchNum(pub u32);\n" ++
        "pub enum TwoBitTag: u8[2] { Zero = 0, One = 1, Two = 2, Three = 3 }\n" ++
        "pub bit_field WireByte: u8 { pub fin: bool, _: 3 = 0b101, pub op: TwoBitTag, pub hi: u8[2] }\n" ++
        "extern \"C\" { @trusted pub let EXT_SEED_WORD: u32; pub var ext_mut_slot: i32; }\n" ++
        "pub struct DirectPair { pub cells: [i32; 2] }\n" ++
        "impl DirectPair {\n" ++
        "    pub subscript(idx: usize, /): i32 {\n" ++
        "        & => self.cells[idx & 1_usize],\n" ++
        "        &mut => &mut self.cells[idx & 1_usize],\n" ++
        "    }\n" ++
        "}\n" ++
        "pub trait AlphaRead { fn alpha_read(&self): i32; }\n" ++
        "pub trait BetaStep { fn beta_step(&mut self, delta: i32): i32; }\n" ++
        "pub struct CounterNode { pub cur: i32 }\n" ++
        "impl AlphaRead for CounterNode { pub fn alpha_read(&self): i32 => self.cur; }\n" ++
        "impl BetaStep for CounterNode {\n" ++
        "    pub fn beta_step(&mut self, delta: i32): i32 { self.cur += delta; return self.cur; }\n" ++
        "}\n" ++
        "pub enum ReflSlot { Empty, Num(u32) }\n" ++
        "pub fn phase114b_hir_mir_probe[T: Copy & Equatable](seed_val: i32, eq_a: T, eq_b: T): i32 {\n" ++
        "    type ReifiedU32 = @Type(@type_info[u32]().id);\n" ++
        "    let watch_v = WatchNum(9_u32);\n" ++
        "    let init_u32: ReifiedU32 = watch_v.0;\n" ++
        "    var rslot = @variant_init[ReflSlot, 1](init_u32);\n" ++
        "    let rslot_tag = @variant_tag(&rslot);\n" ++
        "    if @variant_field[1, 0](&mut rslot) is .Some(num_p) { num_p.* += rslot_tag; }\n" ++
        "    let unpacked: u32 = match @variant_extract[1](own rslot) { .Ok(val) => val, .Err(_) => 0_u32 };\n" ++
        "    let frame_u8: u8 = (WireByte { fin: true, op: .Two, hi: 1 }) as u8;\n" ++
        "    var node = CounterNode { cur: (frame_u8 as i32) + (seed_val as| i16 as i32) };\n" ++
        "    let dyn_rw: &mut dyn (AlphaRead & BetaStep) = &mut node;\n" ++
        "    let stepped = dyn_rw.beta_step(3) + dyn_rw.alpha_read();\n" ++
        "    var direct = DirectPair { cells: [1, 2] };\n" ++
        "    direct[1] = direct[0] + (unpacked as% i32);\n" ++
        "    let ct_s: str = comptime f\"{kn := 2_i32} {kn}\";\n" ++
        "    let sw_and = (an := direct[1]) > -1000 and (bn := an + 1) > -999 and bn > an;\n" ++
        "    let sw_tup = ((tn := 4_i32), [tn, (en := 5_i32), en + 1_i32]);\n" ++
        "    let sw_row = RowPoint { x: (rx := 2_i32), y: rx + 3_i32 };\n" ++
        "    let sw_mat: i32 = match (mn := scale_pipe((cn := 2_i32), cn + 1_i32)) {\n" ++
        "        matched_v where matched_v == mn => mn + sw_tup.0 + sw_row.y,\n" ++
        "        _ => 0,\n" ++
        "    };\n" ++
        "    let null_p: *u8 = .null;\n" ++
        "    _ = (ct_s, null_p, &raw mut ext_mut_slot, eq_a == eq_b);\n" ++
        "    return stepped + sw_mat + (if sw_and => 1 else 0) + (((seed_val as? u8) orelse 1_u8) as i32);\n" ++
        "}\n",
};

/// Deliberately malformed, poison-typed, or error-triggering snippets for fault-tolerance fuzzing.
const PHASE5_MUTATION_SNIPPETS = [_][]const u8{
    "pub fn syntax_hole_fn(seed: i32): i32 { let broken: = ; return broken + seed; }\n",
    "pub fn mismatched_pipe(seed: i32): bool { return scale_pipe(seed, 3); }\n",
    "pub fn non_exhaustive_bool(flag: bool): i32 { return match flag { true => 10 }; }\n",
    "pub fn invalid_try_context(is_ok: bool): i32 { return fetch_checked(is_ok)?; }\n",
    "pub bit_field BrokenBits: u16 { pub flag: bool, pub tiny: u8[4] }\n",
    "pub fn conflicting_number_args(left: i32, right: i64): i32 { return generic_mix(left, right); }\n",
    "pub fn unresolved_ident_use(val: i32): i32 { return missing_callee(val) + unknown_var; }\n",
    "pub fn bad_outer_dollar(): usize => $;\n",
    "pub fn bad_or_walrus(flag: bool): i32 { if flag or (leaked_v := 4) > 0 { return leaked_v; } return 0; }\n",
    "pub fn bad_named_order(): i32 => affine_default(scale: 2, 5);\n",
    "pub fn bad_rng_override(): i32 { return with context.rng_seed = 7 { 1 }; }\n",
};

/// `const` initializer variants for Stage 12 `evalComptimeDef` Early Cutoff & backdating parity.
const INCREMENTAL_CONST_VARIANTS = [_][]const u8{
    "pub const SCALE_FACTOR: i64 = 6 * 7;\n\n",
    "// Trivia-only edit preserving evaluated value 42:\npub const SCALE_FACTOR: i64 = 40 + 2;\n\n",
    "pub const SCALE_FACTOR: i64 = ct_dr21_probe(10);\n\n",
    "pub const SCALE_FACTOR: i64 = 19;\n\n",
};

/// Worker function body variants for incremental `CompilerDb` Stages 10–13 parity fuzzing.
const INCREMENTAL_WORKER_VARIANTS = [_][]const u8{
    "    let base = mix_generic(input_val, SCALE_FACTOR);\n    return base + 1;\n",
    "    // Formatting and comment-only edit:\n" ++
        "    let base = mix_generic(input_val, SCALE_FACTOR);\n\n" ++
        "    return base + 1;\n",
    "    let lanes: [i64; 4] = [input_val, SCALE_FACTOR, 6, 12];\n" ++
        "    let head_view: &[i64] = lanes[..$ - 1];\n" ++
        "    var total: i64 = lanes[$ - 1] + head_view[$ - 1];\n" ++
        "    for item_val, item_idx in lanes {\n" ++
        "        total += item_val + (item_idx as% i64);\n" ++
        "    }\n" ++
        "    let hit_val: i64 = ^search for item_val, item_idx in lanes {\n" ++
        "        if item_val > 10 { break ^search item_val + (item_idx as% i64); }\n" ++
        "    } orelse 3;\n" ++
        "    return mix_generic(total, hit_val);\n",
    "    let opt_num: i64? = if input_val > 0 => .Some(input_val) else .None;\n" ++
        "    if (cand_opt := opt_num) is .Some(unwrapped) and (shifted := unwrapped + 2) > 4 {\n" ++
        "        let _keep = cand_opt;\n" ++
        "        return add_offset(offset: SCALE_FACTOR, val: shifted);\n" ++
        "    }\n" ++
        "    return (opt_num orelse 5) + add_offset(input_val);\n",
    "    let local_flag: u64 = 14;\n" ++
        "    let local_tok = CancelToken { flag_ptr: &raw local_flag };\n" ++
        "    let ctx_bonus: i64 = with context.cancel_token = local_tok {\n" ++
        "        let fp = context.cancel_token.flag_ptr;\n" ++
        "        let tv: i64 = if fp.is_null() => 0_i64 else unsafe { fp.* as% i64 };\n" ++
        "        tv + (context.rng_seed as% i64)\n" ++
        "    };\n" ++
        "    return add_offset(input_val, SCALE_FACTOR) + ctx_bonus;\n",
    "    type ReifiedI64 = @Type(@type_info[i64]().id);\n" ++
        "    let clamped_v: ReifiedI64 = (input_val as| i32) as i64;\n" ++
        "    let sw_ok = (ax := clamped_v + 1) > -999999 and (bx := ax + 2) > -999998 and bx > ax;\n" ++
        "    let sw_tup = ((tx := 3_i64), [tx, (ey := 4_i64), ey + 1_i64]);\n" ++
        "    let sw_mat: i64 = match (mx := add_offset((ca := 2_i64), ca + SCALE_FACTOR)) {\n" ++
        "        matched_v where matched_v == mx => mx + sw_tup.0 + (if sw_ok => 1_i64 else 0_i64),\n" ++
        "        _ => 0_i64,\n" ++
        "    };\n" ++
        "    return sw_mat + (((input_val as? u8) orelse 3_u8) as i64);\n",
};

// -------------------------------------- INTERNALS --------------------------------------

/// Returns `true` if `err` is an expected Phase 6 ownership/move/init rejection on random valid-typed mutations.
fn isExpectedMutationVerifierError(err: anyerror) bool {
    return switch (err) {
        error.V4GhostExclusivityConflict,
        error.V5ReadUninitializedOrMoved,
        error.V5IncompleteExitInitialization,
        error.V6LocalClosureEscape,
        => true,
        else => false,
    };
}

/// Generates a deterministic, well-typed multi-function `.cx` program from `random` and `prog_idx`.
fn generateWellTypedDifferentialProgram(
    allocator: std.mem.Allocator,
    random: std.Random,
    prog_idx: usize,
) ![]u8 {
    var src_buf: std.ArrayList(u8) = .empty;
    errdefer src_buf.deinit(allocator);

    const inline_op_choice = random.uintLessThan(u8, 6);
    const loop_bound = random.intRangeAtMost(i64, 1, 5);
    const range_bound = random.intRangeAtMost(i64, 1, 4);
    const defer_delta = random.intRangeAtMost(i64, 2, 11);
    const shift_amt = random.intRangeAtMost(i64, 1, 3);
    const guard_thresh = random.intRangeAtMost(i64, 4, 20);
    const const_bias = random.intRangeAtMost(i64, -9, 15);
    const default_bias = random.intRangeAtMost(i64, 1, 9);
    const opt_thresh = random.intRangeAtMost(i64, 3, 18);
    const orelse_fallback = random.intRangeAtMost(i64, 2, 14);
    const search_thresh = random.intRangeAtMost(i64, 6, 22);
    const token_handle = random.intRangeAtMost(usize, 5, 45);
    const is_overflow_probe = (prog_idx % 19 == 18);

    try src_buf.appendSlice(
        allocator,
        "pub struct AccPair {\n    pub left: i64,\n    pub right: i64,\n}\n" ++
            "@repr(transparent)\npub struct WatchSlot(pub i64);\n" ++
            "pub bit_field MiniByte: u8 {\n    pub fin: bool,\n    _: 3 = 0b101,\n    pub hi: u8[4],\n}\n" ++
            "pub struct DirectCells {\n    pub cells: [i64; 2],\n}\n" ++
            "impl DirectCells {\n" ++
            "    pub subscript(idx: usize, /): i64 {\n" ++
            "        & => self.cells[idx & 1_usize],\n" ++
            "        &mut => &mut self.cells[idx & 1_usize],\n" ++
            "    }\n" ++
            "}\n" ++
            "pub trait ReadMetric { fn read_metric(&self): i64; }\n" ++
            "pub trait StepMetric { fn step_metric(&mut self, delta: i64): i64; }\n" ++
            "pub struct MetricBox { pub val: i64 }\n" ++
            "impl ReadMetric for MetricBox { pub fn read_metric(&self): i64 => self.val; }\n" ++
            "impl StepMetric for MetricBox {\n" ++
            "    pub fn step_metric(&mut self, delta: i64): i64 { self.val += delta; return self.val; }\n" ++
            "}\n" ++
            "pub enum StepMode {\n    Idle,\n    Shift(i64),\n    Scale(i64),\n}\n" ++
            "@derive(Copy, Equatable)\npub enum FsmPhase: u8 {\n    Init = 0,\n    Next = 1,\n    Done = 2,\n}\n" ++
            "pub fn bump_defer_log(slot: &mut i64, delta: i64) {\n    slot.* += delta;\n}\n" ++
            "pub fn write_out_slot(dst: &out i64, val_in: i64, /) {\n    dst.* = val_in + (b'B' as i64);\n}\n" ++
            "pub fn generic_combine(lhs: Number, rhs: Number): Number => lhs + rhs;\n" ++
            "pub fn opt_probe(raw_seed: i64, thresh: i64): i64? {\n" ++
            "    if raw_seed > thresh { return .Some((raw_seed & 31) + 4); }\n" ++
            "    return .None;\n" ++
            "}\n" ++
            "pub fn unwrap_or_early(opt_in: i64?, fallback_ret: i64): i64 {\n" ++
            "    let core_val: i64 = opt_in orelse return fallback_ret;\n" ++
            "    return core_val + 5;\n" ++
            "}\n",
    );

    // [1] Emit `=> expr;` single-expression helper & dependent-default function:
    const inline_expr = switch (inline_op_choice) {
        0 => "(val + delta) ^ 5",
        1 => "(val - delta) | 3",
        2 => "(val & 255) * 3 + delta",
        3 => "((val & 127) << 1) + delta",
        4 => "((val & 255) >> 1) - delta",
        else => "(val ^ delta) + 7",
    };
    var helper_buf: [768]u8 = undefined;
    try src_buf.appendSlice(
        allocator,
        try std.fmt.bufPrint(
            &helper_buf,
            "pub fn inline_step(val: i64, delta: i64 = 3): i64 => {s};\n" ++
                "pub fn affine_window(lhs_val: i64, mid_val: i64 = lhs_val + {d}, scale_val: i64 = 2): i64 =>\n" ++
                "    (lhs_val & 63) * scale_val + mid_val;\n",
            .{ inline_expr, default_bias },
        ),
    );

    // [2] Emit worker exercising LIFO `defer` cleanup + `StepMode` enum `match`:
    var worker_buf: [768]u8 = undefined;
    try src_buf.appendSlice(
        allocator,
        try std.fmt.bufPrint(
            &worker_buf,
            "pub fn run_mode_worker(mode: StepMode, audit_log: &mut i64): i64 {{\n" ++
                "    defer bump_defer_log(audit_log, {d});\n" ++
                "    return match mode {{\n" ++
                "        .Idle => 1,\n" ++
                "        .Shift(amount) => (amount & 31) << {d},\n" ++
                "        .Scale(factor) => inline_step(factor),\n" ++
                "    }};\n" ++
                "}}\n",
            .{ defer_delta, shift_amt },
        ),
    );

    // [3] Emit `entry_main(seed: i64): i64` exercising `is`, `:=`, `orelse`, `$`, `for`, `^search`, & `with`:
    const final_tail = if (is_overflow_probe)
        "    _ = dr21_total;\n    let max_pos: i64 = 9223372036854775806;\n    return max_pos + (safe_seed & 7);\n}\n"
    else
        "    return pair.left + pair.right + tup.0 - tup.1 + matched + mode_val + audit_acc + (small_sum as i64) + dr21_total;\n}\n";

    var main_buf: [8192]u8 = undefined;
    try src_buf.appendSlice(
        allocator,
        try std.fmt.bufPrint(
            &main_buf,
            "pub fn entry_main(seed: i64): i64 {{\n" ++
                "    let safe_seed: i64 = (seed & 31) + 1_i64;\n" ++
                "    let two_i64: i64 = 2_i64;\n" ++
                "    var pair = AccPair {{ left: safe_seed, right: {d} }};\n" ++
                "    let tup: (i64, i64) = (safe_seed + 2, 4);\n" ++
                "    if (safe_seed & 1) == 0 {{\n" ++
                "        pair.left = inline_step(pair.left, tup.0);\n" ++
                "    }} else {{\n" ++
                "        pair.right = generic_combine(pair.right, tup.1);\n" ++
                "    }}\n" ++
                "    var iter_idx: i64 = 0;\n" ++
                "    while iter_idx < {d} {{\n" ++
                "        pair.left = generic_combine(pair.left, iter_idx);\n" ++
                "        iter_idx += 1;\n" ++
                "    }}\n" ++
                "    for step_num in 0..{d} {{\n" ++
                "        pair.right += (step_num as i64);\n" ++
                "    }}\n" ++
                "    let spread_pair = AccPair {{ left: pair.left + 1, ..pair }};\n" ++
                "    (pair.left, pair.right) = (spread_pair.right, spread_pair.left);\n" ++
                "    var out_slot_val: i64;\n" ++
                "    write_out_slot(&out out_slot_val, safe_seed);\n" ++
                "    let raw_left_ptr: *i64 = &raw pair.left;\n" ++
                "    let raw_read_val: i64 = unsafe {{ raw_left_ptr.* }};\n" ++
                "    let fsm_term: i64 = ^fsm match FsmPhase.Init {{\n" ++
                "        .Init => continue ^fsm .Next,\n" ++
                "        .Next => continue ^fsm .Done,\n" ++
                "        .Done => (FsmPhase.Done as u8 as i64) + ((safe_seed > 2) as i64),\n" ++
                "    }};\n" ++
                "    let matched: i64 = match safe_seed {{\n" ++
                "        0..=4 => pair.left + 3,\n" ++
                "        5 | 6 | 7 => pair.right + 5,\n" ++
                "        other where other > {d} => inline_step(other, 1),\n" ++
                "        _ => generic_combine(pair.left, two_i64),\n" ++
                "    }};\n" ++
                "    var audit_acc: i64 = 0;\n" ++
                "    let chosen_mode: StepMode = if (safe_seed & 2) == 0 => .Shift(safe_seed) else .Scale(safe_seed);\n" ++
                "    let mode_val = run_mode_worker(chosen_mode, &mut audit_acc);\n" ++
                "    let small_lhs: i32 = (safe_seed as% i32) & 15;\n" ++
                "    let small_rhs: i32 = 6;\n" ++
                "    let small_sum: i32 = generic_combine(small_lhs, small_rhs);\n" ++
                "    let first_opt: i64? = opt_probe(safe_seed, {d});\n" ++
                "    let is_val: i64 = if first_opt is .Some(inner_v) => inner_v + 2 else 1;\n" ++
                "    let walrus_val: i64 = if (cand_opt := opt_probe(safe_seed + 3, {d})) is .Some(got_v) and\n" ++
                "        (shifted_v := got_v + 3) > 6\n" ++
                "    {{\n" ++
                "        let _keep = cand_opt;\n" ++
                "        shifted_v\n" ++
                "    }} else {{\n" ++
                "        3\n" ++
                "    }};\n" ++
                "    let orelse_val: i64 = (first_opt orelse {d}) + unwrap_or_early(opt_probe(safe_seed, 10), 4);\n" ++
                "    let lane_arr: [i64; 4] = [safe_seed, safe_seed + 2, safe_seed + 5, safe_seed + 9];\n" ++
                "    let trimmed_lanes: &[i64] = lane_arr[..$ - 1];\n" ++
                "    var indexed_sum: i64 = lane_arr[$ - 1] + trimmed_lanes[$ - 1];\n" ++
                "    for lane_item, lane_idx in lane_arr {{\n" ++
                "        indexed_sum += lane_item + (lane_idx as% i64);\n" ++
                "    }}\n" ++
                "    let search_val: i64 = ^search for lane_item, lane_idx in lane_arr {{\n" ++
                "        if lane_item > {d} {{\n" ++
                "            break ^search lane_item + (lane_idx as% i64);\n" ++
                "        }}\n" ++
                "    }} orelse 7;\n" ++
                "    let named_val: i64 = affine_window(safe_seed) + affine_window(scale_val: 3, lhs_val: safe_seed, mid_val: 4);\n" ++
                "    let tok_flag: u64 = {d};\n" ++
                "    let tok_override = CancelToken {{ flag_ptr: &raw tok_flag }};\n" ++
                "    let ctx_val: i64 = with context.cancel_token = tok_override {{\n" ++
                "        let fp = context.cancel_token.flag_ptr;\n" ++
                "        let tv: i64 = if fp.is_null() => 0_i64 else unsafe {{ fp.* as% i64 }};\n" ++
                "        tv + (context.rng_seed as% i64)\n" ++
                "    }};\n" ++
                "    type LocalI64 = @Type(@type_info[i64]().id);\n" ++
                "    let watch_num: LocalI64 = WatchSlot(safe_seed).0;\n" ++
                "    var refl_mode = @variant_init[StepMode, 1](watch_num);\n" ++
                "    let refl_tag = @variant_tag(&refl_mode) as i64;\n" ++
                "    if @variant_field[1, 0](&mut refl_mode) is .Some(slot_p) {{ slot_p.* += refl_tag; }}\n" ++
                "    let refl_val: i64 = match @variant_extract[1](own refl_mode) {{ .Ok(val) => val, .Err(_) => 0_i64 }};\n" ++
                "    var dcells = DirectCells {{ cells: [refl_val, 2] }};\n" ++
                "    dcells[1] = dcells[0] + ((MiniByte {{ fin: true, hi: 3 }} as u8) as i64);\n" ++
                "    var mbox = MetricBox {{ val: dcells[1] & 31 }};\n" ++
                "    let dyn_m: &mut dyn (ReadMetric & StepMetric) = &mut mbox;\n" ++
                "    let dyn_v: i64 = dyn_m.step_metric(2) + dyn_m.read_metric();\n" ++
                "    let modal_v: i64 = ((safe_seed as| i16) as i64) +\n" ++
                "        (if (safe_seed as? FsmPhase) is .Some(ph) => (ph as u8 as i64) else 1_i64);\n" ++
                "    var opt_take: i64? = .Some(4_i64);\n" ++
                "    let take_v: i64 = (opt_take.replace(7_i64) orelse 0_i64) + (opt_take.take() orelse 0_i64);\n" ++
                "    var endian_b: [u8; 4] = [0, 0, 0, 0];\n" ++
                "    let endian_sl: &mut [u8] = (&mut endian_b)[0..4];\n" ++
                "    _ = endian_sl.write_le_u16(0, 0x0105_u16);\n" ++
                "    let endian_v: i64 = (endian_sl.read_le_u16(0) orelse 0_u16) as i64;\n" ++
                "    let sw_ok: bool = (sw_a := safe_seed + 1) > 0 and (sw_b := sw_a + 2) > 0 and sw_b > sw_a;\n" ++
                "    let sw_lists = (\n" ++
                "        AccPair {{ left: (px := 2_i64), right: px + 1_i64 }},\n" ++
                "        ((tx := 3_i64), [tx, (ax := 4_i64), ax]),\n" ++
                "    );\n" ++
                "    let sw_mat: i64 = match (mx := inline_step((ca := 2_i64), ca + 1_i64)) {{\n" ++
                "        matched_v where matched_v == mx => mx + sw_lists.0.right + sw_lists.1.0 + (if sw_ok => 1_i64 else 0_i64),\n" ++
                "        _ => 0_i64,\n" ++
                "    }};\n" ++
                "    let p114b_bonus: i64 = dyn_v + modal_v + take_v + (endian_v & 15) + sw_mat;\n" ++
                "    let dr21_total: i64 = is_val + walrus_val + orelse_val + indexed_sum + search_val + named_val + ctx_val +\n" ++
                "        out_slot_val + raw_read_val + fsm_term + p114b_bonus + (b\"ok\".len() as% i64);\n" ++
                "{s}",
            .{
                const_bias,
                loop_bound,
                range_bound,
                guard_thresh,
                opt_thresh,
                opt_thresh,
                orelse_fallback,
                search_thresh,
                token_handle,
                final_tail,
            },
        ),
    );

    return src_buf.toOwnedSlice(allocator);
}

/// Evaluates `entry_main(seed_arg)` inside `opt_res` using `MirVm` and classifies its scalar or trap outcome.
fn evalEntryMainOutcome(
    allocator: std.mem.Allocator,
    bundle: *MirSourceBundle,
    opt_res: *const MirOptModuleResult,
    seed_arg: i64,
    target_layout: TargetLayout,
) !DifferentialOutcome {
    var rodata_pool = RodataPool.init(allocator);
    defer rodata_pool.deinit();

    var vm_engine = try MirVm.init(
        allocator,
        &bundle.hir_bundle.interner,
        &bundle.hir_bundle.pool,
        &bundle.hir_bundle.sym_table,
        &rodata_pool,
        null,
        null,
        .{
            .step_budget = 50_000,
            .target_layout = target_layout,
        },
    );
    defer vm_engine.deinit();

    for (opt_res.bodies.items) |*body_item| {
        _ = try vm_engine.registerBody(body_item, .none);
    }

    const entry_body = opt_res.findBodyByName(&bundle.hir_bundle.interner, "entry_main") orelse
        return error.MissingEntryMain;
    const eval_res = vm_engine.evalBody(entry_body, &[_]RegSlot{.{ .scalar_i64 = seed_arg }}) catch |vm_err| switch (vm_err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return .{ .vm_trap = vm_err },
    };
    return .{ .scalar_i64 = eval_res.slot.scalar_i64 };
}

/// Builds a multi-item `.cx` module for incremental `CompilerDb` Stages 10–13 parity testing.
fn buildIncrementalPhase5Module(
    allocator: std.mem.Allocator,
    has_banner_comment: bool,
    const_choice: usize,
    worker_choices: [3]usize,
) ![]u8 {
    var builder: std.ArrayList(u8) = .empty;
    errdefer builder.deinit(allocator);

    if (has_banner_comment) {
        try builder.appendSlice(allocator, "/# Incremental Phase 5 + DR-24 HIR/MIR/Comptime/Opt parity banner\n\n");
    }
    try builder.appendSlice(allocator, INCREMENTAL_CONST_VARIANTS[const_choice]);
    try builder.appendSlice(
        allocator,
        "pub fn mix_generic(lhs: Number, rhs: Number): Number => lhs + rhs;\n\n" ++
            "pub fn add_offset(val: i64, offset: i64 = val + 2): i64 => val + offset;\n\n" ++
            "pub fn ct_dr21_probe(seed_val: i64): i64 {\n" ++
            "    let nums: [i64; 3] = [seed_val, seed_val + 4, (seed_val << 2) + 5];\n" ++
            "    return nums[$ - 1];\n" ++
            "}\n\n",
    );

    var worker_idx: usize = 0;
    while (worker_idx < 3) : (worker_idx += 1) {
        var hdr_buf: [128]u8 = undefined;
        try builder.appendSlice(
            allocator,
            try std.fmt.bufPrint(
                &hdr_buf,
                "pub fn worker_{d}(input_val: i64): i64 {{\n",
                .{worker_idx},
            ),
        );
        try builder.appendSlice(allocator, INCREMENTAL_WORKER_VARIANTS[worker_choices[worker_idx]]);
        try builder.appendSlice(allocator, "}\n\n");
    }

    return builder.toOwnedSlice(allocator);
}

// ------------------------------------- PUBLIC API --------------------------------------

test "test_fuzz_phase5_malformed_and_mutated_hir_mir_fault_tolerance" {
    var prng = std.Random.DefaultPrng.init(0xF005_C0DE_2026_0501);
    const random = prng.random();

    var source_buf: [16384]u8 = undefined;
    var verified_clean_modules: usize = 0;

    var iter_idx: usize = 0;
    while (iter_idx < MALFORMED_HIR_MIR_ITERATIONS) : (iter_idx += 1) {
        var byte_len: usize = 0;
        const item_count = random.intRangeAtMost(usize, 2, 6);
        const is_clean_seed_round = (iter_idx % 5 == 0);

        if (is_clean_seed_round) {
            // Emit foundation items `0..9` without duplicates plus a dependency-closed subset of `9..15`:
            for (PHASE5_SEED_ITEMS[0..9]) |base_item| {
                @memcpy(source_buf[byte_len .. byte_len + base_item.len], base_item);
                byte_len += base_item.len;
            }
            if (random.boolean()) {
                const pipe_item = PHASE5_SEED_ITEMS[9];
                @memcpy(source_buf[byte_len .. byte_len + pipe_item.len], pipe_item);
                byte_len += pipe_item.len;
                if (random.boolean()) {
                    const rec_item = PHASE5_SEED_ITEMS[10];
                    @memcpy(source_buf[byte_len .. byte_len + rec_item.len], rec_item);
                    byte_len += rec_item.len;
                }
            }
            var extra_idx: usize = 11;
            while (extra_idx < PHASE5_SEED_ITEMS.len) : (extra_idx += 1) {
                if (random.boolean()) {
                    const extra_item = PHASE5_SEED_ITEMS[extra_idx];
                    @memcpy(source_buf[byte_len .. byte_len + extra_item.len], extra_item);
                    byte_len += extra_item.len;
                }
            }
        } else {
            var item_idx: usize = 0;
            while (item_idx < item_count) : (item_idx += 1) {
                const snippet = if (random.uintLessThan(u8, 3) == 0)
                    PHASE5_MUTATION_SNIPPETS[random.uintLessThan(usize, PHASE5_MUTATION_SNIPPETS.len)]
                else
                    PHASE5_SEED_ITEMS[random.uintLessThan(usize, PHASE5_SEED_ITEMS.len)];

                if (byte_len + snippet.len <= source_buf.len) {
                    @memcpy(source_buf[byte_len .. byte_len + snippet.len], snippet);
                    byte_len += snippet.len;
                }
            }
        }

        // Apply single-byte perturbation on 30% of non-clean rounds:
        if (!is_clean_seed_round and iter_idx % 3 == 0 and byte_len > 0) {
            const mut_pos = random.uintLessThan(usize, byte_len);
            source_buf[mut_pos] = switch (random.uintLessThan(u8, 9)) {
                0 => ';',
                1 => ' ',
                2 => '?',
                3 => '|',
                4 => '}',
                5 => '_',
                6 => '$',
                7 => ':',
                else => source_buf[mut_pos],
            };
        }

        var bundle = mir.lowerSourceToMir(
            std.testing.allocator,
            FileId.fromInt(@intCast((iter_idx & 0xFF) + 1)),
            source_buf[0..byte_len],
            if ((iter_idx & 1) == 0) TargetLayout.NATIVE_64 else TargetLayout.WASM32,
            .{},
        ) catch |err| {
            if (isExpectedMutationVerifierError(err)) continue;
            return err;
        };
        defer bundle.deinit();

        if (!bundle.hir_bundle.diagnostics.hasErrors()) {
            verified_clean_modules += 1;
            for (bundle.mir_bundle.bodies.items) |*body_ptr| {
                try mir.verifyMirBody(
                    std.testing.allocator,
                    body_ptr,
                    &bundle.hir_bundle.pool,
                    &bundle.hir_bundle.sym_table,
                    null,
                );
            }
        }
    }

    try std.testing.expect(verified_clean_modules >= 40);
}

test "test_fuzz_phase5_differential_dev_vs_release_mir_vm_parity" {
    var prng = std.Random.DefaultPrng.init(0xD1FF_0505_2026_BEEF);
    const random = prng.random();

    var prog_idx: usize = 0;
    while (prog_idx < DIFFERENTIAL_DEV_RELEASE_ITERATIONS) : (prog_idx += 1) {
        const prog_src = try generateWellTypedDifferentialProgram(
            std.testing.allocator,
            random,
            prog_idx,
        );
        defer std.testing.allocator.free(prog_src);

        const seed_arg = random.intRangeAtMost(i64, -50, 120);
        const file_id = FileId.fromInt(@intCast((prog_idx & 0xFF) + 1));

        for ([_]TargetLayout{ TargetLayout.NATIVE_64, TargetLayout.WASM32 }) |target_layout| {
            var bundle = try mir.lowerSourceToMir(
                std.testing.allocator,
                file_id,
                prog_src,
                target_layout,
                .{},
            );
            defer bundle.deinit();
            if (bundle.hir_bundle.diagnostics.hasErrors()) {
                for (bundle.hir_bundle.diagnostics.diagnostics.items) |diag_item| {
                    std.debug.print(
                        "Unexpected Phase 5 diff diag [{s}]: {s}\n",
                        .{ diag_item.code.asCodeStr(), diag_item.message },
                    );
                }
            }
            try std.testing.expect(!bundle.hir_bundle.diagnostics.hasErrors());

            for (bundle.mir_bundle.bodies.items) |*raw_body| {
                try mir.verifyMirBody(
                    std.testing.allocator,
                    raw_body,
                    &bundle.hir_bundle.pool,
                    &bundle.hir_bundle.sym_table,
                    null,
                );
            }

            var dev_sink = DiagnosticSink.init(std.testing.allocator);
            defer dev_sink.deinit();
            var dev_opt = try mir_opt.optimizeMirModule(
                std.testing.allocator,
                bundle.mir_bundle.bodies.items,
                &bundle.hir_bundle.pool,
                &bundle.hir_bundle.sym_table,
                &bundle.hir_bundle.interner,
                MirOptConfig{
                    .is_release_mode = false,
                    .target_layout = target_layout,
                    .syntax_view = .{
                        .source = prog_src,
                        .tokens = &bundle.hir_bundle.tokens,
                        .cst_arena = &bundle.hir_bundle.cst_arena,
                    },
                },
                &dev_sink,
            );
            defer dev_opt.deinit();
            try std.testing.expect(!dev_sink.hasErrors());
            for (dev_opt.bodies.items) |*dev_body| {
                try mir.verifyMirBody(
                    std.testing.allocator,
                    dev_body,
                    &bundle.hir_bundle.pool,
                    &bundle.hir_bundle.sym_table,
                    null,
                );
            }

            var rel_sink = DiagnosticSink.init(std.testing.allocator);
            defer rel_sink.deinit();
            var rel_opt = try mir_opt.optimizeMirModule(
                std.testing.allocator,
                bundle.mir_bundle.bodies.items,
                &bundle.hir_bundle.pool,
                &bundle.hir_bundle.sym_table,
                &bundle.hir_bundle.interner,
                MirOptConfig{
                    .is_release_mode = true,
                    .target_layout = target_layout,
                    .syntax_view = .{
                        .source = prog_src,
                        .tokens = &bundle.hir_bundle.tokens,
                        .cst_arena = &bundle.hir_bundle.cst_arena,
                    },
                },
                &rel_sink,
            );
            defer rel_opt.deinit();
            try std.testing.expect(!rel_sink.hasErrors());
            for (rel_opt.bodies.items) |*rel_body| {
                try mir.verifyMirBody(
                    std.testing.allocator,
                    rel_body,
                    &bundle.hir_bundle.pool,
                    &bundle.hir_bundle.sym_table,
                    null,
                );
            }

            const dev_outcome = try evalEntryMainOutcome(
                std.testing.allocator,
                &bundle,
                &dev_opt,
                seed_arg,
                target_layout,
            );
            const rel_outcome = try evalEntryMainOutcome(
                std.testing.allocator,
                &bundle,
                &rel_opt,
                seed_arg,
                target_layout,
            );
            try std.testing.expectEqual(dev_outcome, rel_outcome);
        }
    }
}

test "test_fuzz_phase5_incremental_compiler_db_stages_10_to_13_parity" {
    var prng = std.Random.DefaultPrng.init(0xDB05_FA5E_2026_1013);
    const random = prng.random();

    var inc_db = try CompilerDb.init(std.testing.allocator);
    defer inc_db.deinit();

    const file_id = FileId.fromInt(1);
    var has_banner_comment = false;
    var const_choice: usize = 0;
    var worker_choices = [3]usize{ 0, 2, 3 };
    var durability: Durability = .low;

    var step_idx: usize = 0;
    while (step_idx < INCREMENTAL_DB_ITERATIONS) : (step_idx += 1) {
        switch (random.uintLessThan(u8, 5)) {
            0 => has_banner_comment = !has_banner_comment,
            1 => const_choice = random.uintLessThan(usize, INCREMENTAL_CONST_VARIANTS.len),
            2 => worker_choices[random.uintLessThan(usize, 3)] =
                random.uintLessThan(usize, INCREMENTAL_WORKER_VARIANTS.len),
            3 => durability = switch (random.uintLessThan(u8, 3)) {
                0 => .low,
                1 => .medium,
                else => .high,
            },
            else => {},
        }

        const mod_src = try buildIncrementalPhase5Module(
            std.testing.allocator,
            has_banner_comment,
            const_choice,
            worker_choices,
        );
        defer std.testing.allocator.free(mod_src);

        _ = try inc_db.setInput(file_id, mod_src, durability);

        var scratch_db = try CompilerDb.init(std.testing.allocator);
        defer scratch_db.deinit();
        _ = try scratch_db.setInput(file_id, mod_src, durability);

        // [1] Stage 12 `evalComptimeDef` parity on `SCALE_FACTOR` (`item_ord = 0`):
        const const_def = DefId.init(file_id, 0);
        const inc_eval = try inc_db.evalComptimeDef(const_def);
        const scr_eval = try scratch_db.evalComptimeDef(const_def);
        try std.testing.expectEqual(inc_eval.has_errors, scr_eval.has_errors);
        try std.testing.expect(
            Fingerprint128.eql(inc_eval.value_fingerprint, scr_eval.value_fingerprint),
        );
        try std.testing.expectEqual(inc_eval.value.int_val, scr_eval.value.int_val);

        // [2] Stage 10 `lowerDefHir` & Stage 11 `buildDefMir` parity across all 7 module definitions:
        const inc_tree = try inc_db.extractItemTree(file_id);
        try std.testing.expectEqual(
            inc_tree.entries.len,
            (try scratch_db.extractItemTree(file_id)).entries.len,
        );
        for (inc_tree.entries) |entry| {
            try std.testing.expectEqual(
                (try inc_db.lowerDefHir(entry.def_id)).countNodes(),
                (try scratch_db.lowerDefHir(entry.def_id)).countNodes(),
            );
            try std.testing.expect(
                Fingerprint128.eql(
                    (try inc_db.fetchQuery(QueryKey.forDef(.lower_def_hir, entry.def_id))).output_fingerprint,
                    (try scratch_db.fetchQuery(QueryKey.forDef(.lower_def_hir, entry.def_id))).output_fingerprint,
                ),
            );
            try std.testing.expect(
                Fingerprint128.eql(
                    (try inc_db.buildDefMirArtifact(entry.def_id)).mir_fingerprint,
                    (try scratch_db.buildDefMirArtifact(entry.def_id)).mir_fingerprint,
                ),
            );

            const inc_primary = try inc_db.buildDefMir(entry.def_id);
            const scr_primary = try scratch_db.buildDefMir(entry.def_id);
            try std.testing.expectEqual(inc_primary != null, scr_primary != null);
            if (inc_primary) |inc_body| {
                try std.testing.expectEqual(
                    inc_body.blocks.items.len,
                    scr_primary.?.blocks.items.len,
                );
            }
        }

        // [3] Stage 13 `optimizeMirModule` parity across both `--dev` and `--release`:
        for ([_]bool{ false, true }) |is_release_mode| {
            const inc_opt = try inc_db.optimizeMirModule(file_id, is_release_mode);
            const scr_opt = try scratch_db.optimizeMirModule(file_id, is_release_mode);
            try std.testing.expectEqual(inc_opt.fingerprint, scr_opt.fingerprint);
            try std.testing.expectEqual(inc_opt.bodies.items.len, scr_opt.bodies.items.len);
            try std.testing.expectEqual(inc_opt.dedup_merged_count, scr_opt.dedup_merged_count);
            try std.testing.expectEqual(inc_opt.icf_folded_count, scr_opt.icf_folded_count);
        }
    }

    try std.testing.expect(inc_db.telemetry.early_cutoff_hits >= 1);
}
