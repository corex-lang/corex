//! Unit & End-to-End Tests for `diff_oracle.zig` and Phase 7 CLI (`tests/unit/diff_oracle_test.zig`)
//!
//! Verifies 4-tier differential parity (`MirVm --dev`, `MirVm --release`, Tier A `-ofmt=c`, and
//! Tier B `LLVM -O2` per `DR-20` `D-07A`) across native/C structs, `zero_pad: true`, `bit_field`, niche
//! `Option`/`Result` (`str?` `.Some("")` vs `.None`, `cx_result_cc` `?` + `Err(0)`), `defer` /
//! `errdefer` / `AutoDrop` `@drop_trace`, `@soa` + `@must_vectorize`, `@local` closures, atomics,
//! SIMD (`[i32; 4]` & `[f32; 4]` in-order horizontal reduction), `@sys_write`, `@sys_exit`, and
//! deliberate runtime traps (`@panic`, checked integer overflow).
//!
//! Also exercises end-to-end CLI workflows via `router.runCli`: `corex build`, `corex build
//! -ofmt=c --emit-c`, `corex build --emit-llvm`, `corex build --fuzz` (`COREX_FUZZ_STATS=1`),
//! `corex run -- <args…>`, `corex test --diff-backends`, and `E0006` invalid `--target`.

const std = @import("std");
const corex = @import("corex");

const router = corex.router;
const diff_oracle = corex.diff_oracle;
const FileId = corex.FileId;
const CompilerDb = corex.CompilerDb;
const VfsSourceMap = corex.VfsSourceMap;
const DiagnosticCode = corex.DiagnosticCode;
const TargetSpec = corex.TargetSpec;
const OracleTierOutcome = corex.OracleTierOutcome;

// ---------------------------------------- TYPES ----------------------------------------

/// Additional virtual `.cx` module mounted alongside `src/main.cx` in `expectFourTierParityWithStdlib`.
const ExtraVirtualModule = struct {
    /// Virtual relative path inside the root package (e.g., `"src/svc.cx"`).
    path: []const u8,
    /// UTF-8 `.cx` source buffer.
    source: []const u8,
};

// --------------------------------------- CONSTS ----------------------------------------

/// Canonical Stage-1 `core/` (`0..14`) and `stdlib/cx/` (`14..53`) module paths (`53` files).
const STD_CORE_MODULES = corex.query_db.STD_CORE_CANONICAL_MODULES;

/// Number of `core/` kernel files at the prefix of `STD_CORE_MODULES`.
const CORE_MODULE_COUNT: usize = 14;

/// Showcase `.cx` source exercising structs, `@repr(C, zero_pad: true)`, `bit_field`, niche `Option`, and `Result`.
const LAYOUT_NICHE_RESULT_SRC =
    "/# 4-Tier Struct Layout, Bitfield, Niche Option, and Result `?` Oracle Case\n" ++
    "pub struct ReorderedNative {\n" ++
    "    pub tag_byte: u8,\n" ++
    "    pub wide_val: i64,\n" ++
    "    pub mid_val: i32,\n" ++
    "}\n" ++
    "\n" ++
    "@repr(C, zero_pad: true)\n" ++
    "pub struct WireHeader {\n" ++
    "    pub opcode: u8,\n" ++
    "    pub length: u32,\n" ++
    "}\n" ++
    "\n" ++
    "pub bit_field PacketFlags: u16 {\n" ++
    "    pub version: u8[4],\n" ++
    "    pub is_urgent: bool,\n" ++
    "    pub channel: u8[5],\n" ++
    "    pub reserved_bits: u8[6],\n" ++
    "}\n" ++
    "\n" ++
    "pub fn classify_text_opt(maybe_label: str?): i32 {\n" ++
    "    return match maybe_label {\n" ++
    "        .Some(label_str) => (label_str.len() as% i32) + 10,\n" ++
    "        .None => -1,\n" ++
    "    };\n" ++
    "}\n" ++
    "\n" ++
    "pub fn fallible_step(input_code: i32): i32!i32 {\n" ++
    "    if input_code == 0 {\n" ++
    "        return .Err(0);\n" ++
    "    }\n" ++
    "    if input_code < 0 {\n" ++
    "        return .Err(-7);\n" ++
    "    }\n" ++
    "    return .Ok(input_code * 3);\n" ++
    "}\n" ++
    "\n" ++
    "pub fn propagate_chain(seed_code: i32): i32!i32 {\n" ++
    "    let first_ok: i32 = fallible_step(seed_code)?;\n" ++
    "    let second_ok: i32 = fallible_step(first_ok - 3)?;\n" ++
    "    return .Ok(first_ok + second_ok);\n" ++
    "}\n" ++
    "\n" ++
    "pub fn main(): i32 {\n" ++
    "    let nat = ReorderedNative { tag_byte: 5, wide_val: 100, mid_val: 20 };\n" ++
    "    let wire = WireHeader { opcode: 3, length: 12 };\n" ++
    "    var flags = PacketFlags { version: 6, is_urgent: true, channel: 9, reserved_bits: 0 };\n" ++
    "    flags.channel = 11;\n" ++
    "    let flag_score: i32 = (flags.version as i32) + (flags.channel as i32) +\n" ++
    "        (if flags.is_urgent { 4 } else { 0 });\n" ++
    "\n" ++
    "    let empty_some_score: i32 = classify_text_opt(.Some(\"\"));\n" ++
    "    let non_empty_score: i32 = classify_text_opt(.Some(\"cx\"));\n" ++
    "    let none_score: i32 = classify_text_opt(.None);\n" ++
    "\n" ++
    "    let ok_res: i32 = match propagate_chain(2) {\n" ++
    "        .Ok(total_v) => total_v,\n" ++
    "        .Err(err_v) => err_v,\n" ++
    "    };\n" ++
    "    let zero_err_res: i32 = match propagate_chain(1) {\n" ++
    "        .Ok(_) => 999,\n" ++
    "        .Err(err_zero) => err_zero + 8,\n" ++
    "    };\n" ++
    "\n" ++
    "    return (nat.tag_byte as i32) + (nat.wide_val as% i32) + nat.mid_val +\n" ++
    "        (wire.opcode as i32) + (wire.length as% i32) + flag_score +\n" ++
    "        empty_some_score + non_empty_score + none_score + ok_res + zero_err_res;\n" ++
    "}\n";

/// Showcase `.cx` source exercising `Drop`, conditional moves, `defer`, and `errdefer` LIFO `@drop_trace`.
const DROP_DEFER_ERRDEFER_SRC =
    "/# 4-Tier AutoDrop, Conditional Move, `defer`, and `errdefer` LIFO Oracle Case\n" ++
    "pub trait Drop {\n" ++
    "    fn drop(&mut self);\n" ++
    "}\n" ++
    "\n" ++
    "pub struct ScopeToken {\n" ++
    "    pub id: i64,\n" ++
    "}\n" ++
    "\n" ++
    "impl Drop for ScopeToken {\n" ++
    "    pub fn drop(&mut self) {\n" ++
    "        @drop_trace(self.id);\n" ++
    "    }\n" ++
    "}\n" ++
    "\n" ++
    "pub fn consume_token(token_val: own ScopeToken): i64 {\n" ++
    "    @drop_trace(token_val.id + 1000);\n" ++
    "    return token_val.id;\n" ++
    "}\n" ++
    "\n" ++
    "pub fn run_transaction(should_fail: bool, should_move: bool): i32!i32 {\n" ++
    "    let first_tok = ScopeToken { id: 10 };\n" ++
    "    defer { @drop_trace(90); }\n" ++
    "    errdefer { @drop_trace(77); }\n" ++
    "    let second_tok = ScopeToken { id: 20 };\n" ++
    "    var acc: i32 = first_tok.id as% i32;\n" ++
    "    if should_move {\n" ++
    "        acc = acc + (consume_token(own second_tok) as% i32);\n" ++
    "    }\n" ++
    "    if should_fail {\n" ++
    "        return .Err(5);\n" ++
    "    }\n" ++
    "    return .Ok(acc + 3);\n" ++
    "}\n" ++
    "\n" ++
    "pub fn main(): i32 {\n" ++
    "    let ok_score: i32 = match run_transaction(false, true) {\n" ++
    "        .Ok(val) => val,\n" ++
    "        .Err(err_code) => err_code,\n" ++
    "    };\n" ++
    "    let err_score: i32 = match run_transaction(true, false) {\n" ++
    "        .Ok(val) => val,\n" ++
    "        .Err(err_code) => err_code,\n" ++
    "    };\n" ++
    "    return ok_score + err_score;\n" ++
    "}\n";

/// Showcase `.cx` source exercising `@soa`, `@must_vectorize`, `inout` MVS, and `@local` closures.
const SOA_VECTORIZE_CLOSURE_SRC =
    "/# 4-Tier `@soa` Column Array, `@must_vectorize`, `inout` MVS, and Closure Oracle Case\n" ++
    "pub struct Particle {\n" ++
    "    pub pos_x: i32,\n" ++
    "    pub vel_x: i32,\n" ++
    "    pub mass: i32,\n" ++
    "}\n" ++
    "\n" ++
    "pub fn step_value(current: &mut i32, delta: i32) {\n" ++
    "    current.* = current.* + delta;\n" ++
    "}\n" ++
    "\n" ++
    "pub fn scale_lane(val: i32): i32 {\n" ++
    "    return val * 2;\n" ++
    "}\n" ++
    "\n" ++
    "pub fn apply_fn_ptr(seed: i32, mapper: fn(i32): i32): i32 {\n" ++
    "    return mapper(seed);\n" ++
    "}\n" ++
    "\n" ++
    "pub fn main(): i32 {\n" ++
    "    var swarm: @soa [Particle; 4] = @default_init[@soa [Particle; 4]]();\n" ++
    "    swarm[0].pos_x = 1;\n" ++
    "    swarm[1].vel_x = 5;\n" ++
    "    swarm[2].mass = 9;\n" ++
    "    swarm[3].pos_x = 10;\n" ++
    "    var lanes_a: [i32; 4] = [3, 6, 9, 12];\n" ++
    "    let lanes_b: [i32; 4] = [1, 2, 3, 4];\n" ++
    "    var idx: usize = 0;\n" ++
    "    @must_vectorize\n" ++
    "    while idx < 4 {\n" ++
    "        lanes_a[idx] = lanes_a[idx] + lanes_b[idx];\n" ++
    "        idx += 1;\n" ++
    "    }\n" ++
    "\n" ++
    "    var total_pos: i32 = swarm[0].pos_x + swarm[1].vel_x + swarm[2].mass + swarm[3].pos_x;\n" ++
    "    step_value(&mut total_pos, lanes_a[0] + lanes_a[3]);\n" ++
    "    let bias: i32 = 5;\n" ++
    "    let bias_ref: &i32 = &bias;\n" ++
    "    @local let read_biased = ||: i32 => bias_ref.* + 8;\n" ++
    "    let closure_sum: i32 = read_biased() + apply_fn_ptr(6, scale_lane) + bias_ref.*;\n" ++
    "    return total_pos + closure_sum;\n" ++
    "}\n";

/// Showcase `.cx` source exercising `@atomic_*`, `@simd_*` (`i32` & `f32`), and `@sys_write`.
const ATOMICS_SIMD_STREAMS_SRC =
    "/# 4-Tier Atomics, Integer/Float SIMD, and `@sys_write` Streams Oracle Case\n" ++
    "pub fn main(): i32 {\n" ++
    "    var cell: u32 = 12;\n" ++
    "    @atomic_store(&mut cell, 20, .SeqCst);\n" ++
    "    let prev_add: u32 = @atomic_rmw_add(&mut cell, 7, .SeqCst);\n" ++
    "    let prev_sub: u32 = @atomic_rmw_sub(&mut cell, 2, .SeqCst);\n" ++
    "    let prev_xchg: u32 = @atomic_rmw_xchg(&mut cell, 30, .SeqCst);\n" ++
    "    let (observed_u32, did_swap) = @atomic_cmpxchg(&mut cell, 30, 44, .SeqCst, .SeqCst);\n" ++
    "    @atomic_fence(.SeqCst);\n" ++
    "    let loaded_u32: u32 = @atomic_load(&cell, .SeqCst);\n" ++
    "\n" ++
    "    let iv_a: [i32; 4] = @simd_splat[[i32; 4]](4);\n" ++
    "    let iv_b: [i32; 4] = [1, 2, 3, 4];\n" ++
    "    let iv_prod: [i32; 4] = @simd_mul(@simd_add(iv_a, iv_b), @simd_sub(iv_a, [1, 1, 1, 1]));\n" ++
    "    let iv_sum: i32 = @simd_reduce_add(iv_prod);\n" ++
    "\n" ++
    "    let fv_a: [f32; 4] = @simd_splat[[f32; 4]](1.5);\n" ++
    "    let fv_b: [f32; 4] = [0.5, 1.5, 2.5, 3.5];\n" ++
    "    let fv_sum: f32 = @simd_reduce_add(@simd_add(fv_a, fv_b));\n" ++
    "\n" ++
    "    let written_out: isize = @sys_write(1, \"alpha-out\\n\");\n" ++
    "    let written_err: isize = @sys_write(2, \"beta-err\\n\");\n" ++
    "    let swap_bonus: i32 = if did_swap { 3 } else { 0 };\n" ++
    "\n" ++
    "    return (prev_add as% i32) + (prev_sub as% i32) + (prev_xchg as% i32) +\n" ++
    "        (observed_u32 as% i32) + (loaded_u32 as% i32) + iv_sum +\n" ++
    "        (fv_sum as| i32) + (written_out as% i32) + (written_err as% i32) + swap_bonus;\n" ++
    "}\n";

/// Showcase `.cx` source exercising `Phase 11.4b` (`DR-31` & `DR-26`) modal casts, `dyn` fat pointers,
/// `.data.rel.ro` vtables, reflection, slices, and `SW-035`.
const PHASE114B_ORACLE_SRC =
    \\/# Phase 11.4b (`DR-31` & `DR-26`) Comprehensive 4-Tier Differential Parity Showcase
    \\use cx/mem.OwnPtr;
    \\use cx/meta.MetaTypeId;
    \\
    \\pub const U32_TYPE_ID: MetaTypeId = @type_info[u32]().id;
    \\
    \\pub struct DropMarker {
    \\    pub id: i64,
    \\}
    \\impl DropMarker {
    \\    pub fn drop(&mut self) {
    \\        @drop_trace(self.id);
    \\    }
    \\}
    \\
    \\@derive(Copy, Clone, Equatable)
    \\@repr(transparent)
    \\pub struct WatchId(pub u32);
    \\
    \\pub enum SignedTag: i8 {
    \\    NegOne = -1,
    \\    Five = 5,
    \\}
    \\
    \\pub enum TwoBitOp: u8[2] {
    \\    Idle = 0,
    \\    Ping = 1,
    \\    Pong = 2,
    \\    Reset = 3,
    \\}
    \\
    \\pub bit_field FrameByte: u8 {
    \\    pub fin: bool,
    \\    _: 3 = 0b101,
    \\    pub op: TwoBitOp,
    \\    pub hi: u8[2],
    \\}
    \\
    \\pub enum Packet {
    \\    Empty,
    \\    Word(u32),
    \\    Pair(u32, u16),
    \\}
    \\
    \\pub trait TraitA {
    \\    fn alpha(&self): i32;
    \\}
    \\pub trait TraitB {
    \\    fn beta(&mut self, delta: i32): i32;
    \\}
    \\
    \\pub struct Widget {
    \\    pub base: i32,
    \\    pub drop_id: i64,
    \\}
    \\impl Widget {
    \\    pub fn drop(&mut self) {
    \\        @drop_trace(self.drop_id);
    \\    }
    \\}
    \\impl TraitA for Widget {
    \\    pub fn alpha(&self): i32 => self.base;
    \\}
    \\impl TraitB for Widget {
    \\    pub fn beta(&mut self, delta: i32): i32 {
    \\        self.base += delta;
    \\        return self.base * 2;
    \\    }
    \\}
    \\
    \\pub extern "C" fn local_c_add7(val: i32): i32 => val + 7;
    \\pub fn pure_double_i64(input: i64): i64 => input * 2;
    \\
    \\pub struct DispatchVtable {
    \\    pub window: &[u64],
    \\    pub c_cb: (extern "C" fn(i32): i32)?,
    \\    pub native_cb: fn(i64): i64,
    \\}
    \\pub const BACKING_WORDS: [u64; 4] = [10, 20, 30, 40];
    \\pub comptime fn make_dispatch(has_c: bool): DispatchVtable {
    \\    return DispatchVtable {
    \\        window: BACKING_WORDS[1..3],
    \\        c_cb: if has_c => .Some(local_c_add7) else .None,
    \\        native_cb: pure_double_i64,
    \\    };
    \\}
    \\pub const DISPATCH_SOME: DispatchVtable = make_dispatch(true);
    \\pub const DISPATCH_NONE: DispatchVtable = make_dispatch(false);
    \\
    \\@inline(never)
    \\pub fn hide_u128(val: u128): u128 => val;
    \\@inline(never)
    \\pub fn hide_f64(val: f64): f64 => val;
    \\@inline(never)
    \\pub fn hide_f32(val: f32): f32 => val;
    \\
    \\pub fn main(): i32 {
    \\    // [1] Modal casts (`as`, `as%`, `as|`, `as?`), including `u128 as% f32` overflow & `Float as| Int` `NaN`/clamp:
    \\    let max_u128_f32 = hide_u128(u128.MAX) as% f32;
    \\    let inf_bound_u128 = u128.MAX - ((1_u128 << 103) - 1_u128);
    \\    let fin_bound_u128 = u128.MAX - ((1_u128 << 104) - 1_u128);
    \\    let inf_bound_f32 = hide_u128(inf_bound_u128) as% f32;
    \\    let fin_bound_f32 = hide_u128(fin_bound_u128) as% f32;
    \\    let u128_f32_ok: i32 = if max_u128_f32.to_bits() == 0x7F80_0000_u32 and
    \\        inf_bound_f32.to_bits() == 0x7F80_0000_u32 and
    \\        fin_bound_f32.to_bits() == 0x7F7F_FFFF_u32
    \\    {
    \\        11
    \\    } else {
    \\        0
    \\    };
    \\
    \\    let nan_f64 = hide_f64(f64.from_bits(0x7FF8_0000_0000_0000_u64));
    \\    let pos_inf_f32 = hide_f32(f32.from_bits(0x7F80_0000_u32));
    \\    let neg_inf_f64 = hide_f64(f64.from_bits(0xFFF0_0000_0000_0000_u64));
    \\    let sat_nan = nan_f64 as| i64;
    \\    let two_pow_31_f32 = (1_u64 << 31) as% f32;
    \\    let sat_i32_hi = hide_f32(two_pow_31_f32) as| i32;
    \\    let sat_u128_hi = pos_inf_f32 as| u128;
    \\    let sat_i128_lo = neg_inf_f64 as| i128;
    \\    let sat_ok: i32 = if sat_nan == 0 and sat_i32_hi == i32.MAX and
    \\        sat_u128_hi == u128.MAX and sat_i128_lo == i128.MIN
    \\    {
    \\        13
    \\    } else {
    \\        0
    \\    };
    \\
    \\    let two_pow_63_f64 = (1_u64 << 63) as% f64;
    \\    let max_i64_f64 = ((1_u64 << 63) - 1024_u64) as% f64;
    \\    let checked_ok: i32 = if (255_u32 as? SignedTag) is .None and
    \\        ((-1_i32) as? SignedTag) is .Some(stag) and (stag as i32) == -1 and
    \\        (two_pow_63_f64 as? i64) is .None and
    \\        (max_i64_f64 as? i64) is .Some(_)
    \\    {
    \\        17
    \\    } else {
    \\        0
    \\    };
    \\
    \\    // [2] Provenance-preserving `ptr.with_addr` / `cast` / `@ptr_eq` & structural `&a == &b`:
    \\    var pair_arr: [i64; 2] = [30, 70];
    \\    let p0: *mut i64 = &raw mut pair_arr[0];
    \\    let p1_raw: *mut i64 = &raw mut pair_arr[1];
    \\    let p1_via_with: *mut i64 = unsafe { p0.with_addr(p1_raw.addr()) };
    \\    let p1_bytes: *u8 = p1_via_with.cast[u8]().cast_const();
    \\    let ptr_score: i32 = if unsafe { p1_via_with.* } == 70 and
    \\        @ptr_eq(p1_via_with, p1_raw) and
    \\        not @ptr_eq(&pair_arr[0], &pair_arr[1]) and
    \\        (&pair_arr[0] == &30_i64) and
    \\        not p1_bytes.is_null()
    \\    {
    \\        19
    \\    } else {
    \\        0
    \\    };
    \\
    \\    // [3] `dyn (TraitA & TraitB)` fat pointers, niche `(&dyn …)?`, & `OwnPtr[dyn …]`:
    \\    var dyn_score: i32 = 0;
    \\    {
    \\        var w1 = Widget { base: 4, drop_id: 501 };
    \\        let mut_dyn: &mut (dyn (TraitA & TraitB)) = &mut w1;
    \\        let b_res = mut_dyn.beta(3);
    \\        let a_res = mut_dyn.alpha();
    \\        let opt_some: (&(dyn (TraitA & TraitB)))? = .Some(&w1);
    \\        let opt_none: (&(dyn (TraitA & TraitB)))? = .None;
    \\        let niche_bonus: i32 = if @size_of[(&(dyn (TraitA & TraitB)))?]() == @size_of[&(dyn (TraitA & TraitB))]() and
    \\            opt_none is .None and
    \\            (opt_some is .Some(d_ref) and d_ref.alpha() == 7)
    \\        {
    \\            5
    \\        } else {
    \\            0
    \\        };
    \\
    \\        let concrete_own = OwnPtr[Widget].new(Widget { base: 10, drop_id: 502 });
    \\        let dyn_own: OwnPtr[dyn (TraitA & TraitB)] = own concrete_own;
    \\        let own_alpha = dyn_own.alpha();
    \\        dyn_own.free();
    \\        dyn_score = b_res + a_res + niche_bonus + own_alpha;
    \\    }
    \\
    \\    // [4] `bit_field` `Int[W]` + `_: W = Val` reserved template & `@repr(transparent)` tuple struct:
    \\    let frame_raw = (FrameByte { fin: true, op: .Pong, hi: 1 }) as u8;
    \\    let watch = WatchId(9_u32);
    \\    let WatchId(watch_inner) = watch;
    \\    let bf_tup_score: i32 = ((frame_raw as i32) - 100) + (watch_inner as% i32);
    \\
    \\    // [5] `@Type` reification + `@variant_{tag,init,field,extract}`:
    \\    type LocalU32 = @Type(U32_TYPE_ID);
    \\    let seed_u32: LocalU32 = 20;
    \\    var pkt = @variant_init[Packet, 1](seed_u32);
    \\    let pkt_tag = @variant_tag(&pkt) as% i32;
    \\    if @variant_field[1, 0](&mut pkt) is .Some(word_ptr) {
    \\        word_ptr.* += 5_u32;
    \\    }
    \\    let pkt_val: i32 = match @variant_extract[1](own pkt) {
    \\        .Ok(extracted_u32) => extracted_u32 as% i32,
    \\        .Err(_) => 0,
    \\    };
    \\    let refl_score: i32 = pkt_tag + pkt_val;
    \\
    \\    // [6] Promoted `.data.rel.ro` `(extern "C" fn(i32): i32)?` & native `fn` vtable structs:
    \\    let win0 = DISPATCH_SOME.window[0] as% i32;
    \\    let some_cb_v = if DISPATCH_SOME.c_cb is .Some(cb) => unsafe { cb(3) } else 0;
    \\    let none_cb_v = if DISPATCH_NONE.c_cb is .None => 2 else 0;
    \\    let nat_cb_v = (DISPATCH_SOME.native_cb)(4) as% i32;
    \\    let rodata_score: i32 = win0 + some_cb_v + none_cb_v + nat_cb_v;
    \\
    \\    // [7] `T?.take` / `replace`, `[T].get_copy` / `chunk_at`, `[u8].{read,write}_{le,be}_u*`:
    \\    var opt_num: i32? = .Some(5);
    \\    let rep_prev = opt_num.replace(9) orelse 0;
    \\    let take_prev = opt_num.take() orelse 0;
    \\    var byte_arr: [u8; 4] = [0, 0, 0, 0];
    \\    let byte_sl: &mut [u8] = (&mut byte_arr)[0..4];
    \\    _ = byte_sl.write_le_u16(0, 0x0201_u16);
    \\    _ = byte_sl.write_be_u16(2, 0x0304_u16);
    \\    let le_part: i32 = ((byte_sl.read_le_u16(0) orelse 0_u16) as i32) - 500;
    \\    let chunk_part = if byte_sl.chunk_at[2](2) is .Some(ch) => (ch.*[0] as i32) + (ch.*[1] as i32) else 0;
    \\    let get_bonus = if byte_sl.get_copy(0) is .Some(first_b) => first_b as i32 else 0;
    \\    let stdlib_score: i32 = rep_prev + take_prev + le_part + chunk_part + get_bonus;
    \\
    \\    // [8] `SW-035` bounded `:=` reverse-LIFO `AutoDrop`:
    \\    let sw035_score: i32 = if (g1 := DropMarker { id: 601 }).id > 0 and
    \\        (g2 := DropMarker { id: 602 }).id + g1.id < g2.id
    \\    {
    \\        999
    \\    } else {
    \\        @drop_trace(699);
    \\        8
    \\    };
    \\
    \\    return u128_f32_ok + sat_ok + checked_ok + ptr_score + dyn_score +
    \\        bf_tup_score + refl_score + rodata_score + stdlib_score + sw035_score - 200;
    \\}
;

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

/// Runs `runFourTierDiffOracle` on `source_text` and prints the diff table on unexpected failure.
fn expectFourTierParity(
    allocator: std.mem.Allocator,
    io: std.Io,
    source_text: []const u8,
) !diff_oracle.DiffOracleReport {
    var diag_sink = corex.DiagnosticSink.init(allocator);
    defer diag_sink.deinit();
    var report = corex.runFourTierDiffOracle(
        allocator,
        source_text,
        .{ .io = io, .diagnostic_sink = &diag_sink },
    ) catch |err| {
        for (diag_sink.diagnostics.items) |diag_item| {
            std.debug.print(
                "\n[expectFourTierParity] {s}: {s}\n",
                .{ diag_item.code.asCodeStr(), diag_item.message },
            );
        }
        return err;
    };
    errdefer report.deinit(allocator);
    if (!report.is_all_matching) {
        std.debug.print("\n{s}\n", .{report.rendered_diff_table});
    }
    try std.testing.expect(report.is_all_matching);
    return report;
}

/// Mounts `core/` + `stdlib/cx/` (plus optional `extra_modules`) into `CompilerDb` and verifies 4-tier parity.
fn expectFourTierParityWithStdlib(
    allocator: std.mem.Allocator,
    io: std.Io,
    main_source: []const u8,
    extra_modules: []const ExtraVirtualModule,
) !diff_oracle.DiffOracleReport {
    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);

    var std_fids: [STD_CORE_MODULES.len]FileId = undefined;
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

        const std_fid = try vfs_map.setOverlay(mod_path, norm_bytes, .std_core);
        std_fids[i] = std_fid;
        try db.setFilePackageId(std_fid, .std_core);
        if (i < CORE_MODULE_COUNT) {
            try db.symbol_table.markCoreKernelFile(std_fid);
        }
        try db.setFilePath(std_fid, mod_path);
        _ = try db.setInput(std_fid, norm_bytes, .high);
    }

    const core_root_fid = std_fids[0];
    const cx_root_fid = std_fids[CORE_MODULE_COUNT];
    try db.registerRootModule("core", core_root_fid);
    try db.registerRootModule("cx", cx_root_fid);
    try db.registerCxStdlibPreludeRoot(cx_root_fid);
    try db.discoverAndMountReachableUseGraph(&std_fids, .{
        .io = null,
        .vfs_map = &vfs_map,
        .default_durability = .high,
    });
    for (std_fids) |mounted_fid| {
        _ = try db.parseCst(mounted_fid);
        _ = try db.resolveSignatures(mounted_fid);
    }

    var all_extra_fids = try std.ArrayList(FileId).initCapacity(
        allocator,
        STD_CORE_MODULES.len + extra_modules.len,
    );
    defer all_extra_fids.deinit(allocator);
    all_extra_fids.appendSliceAssumeCapacity(&std_fids);

    var user_seed_fids = try std.ArrayList(FileId).initCapacity(allocator, 1 + extra_modules.len);
    defer user_seed_fids.deinit(allocator);

    const root_fid = try vfs_map.setOverlay("src/main.cx", main_source, .root);
    try db.setFilePackageId(root_fid, .root);
    try db.setFilePath(root_fid, "src/main.cx");
    _ = try db.setInput(root_fid, main_source, .low);
    user_seed_fids.appendAssumeCapacity(root_fid);

    for (extra_modules) |extra_mod| {
        const extra_fid = try vfs_map.setOverlay(extra_mod.path, extra_mod.source, .root);
        try db.setFilePackageId(extra_fid, .root);
        try db.setFilePath(extra_fid, extra_mod.path);
        _ = try db.setInput(extra_fid, extra_mod.source, .low);
        all_extra_fids.appendAssumeCapacity(extra_fid);
        user_seed_fids.appendAssumeCapacity(extra_fid);
    }

    try db.discoverAndMountReachableUseGraph(user_seed_fids.items, .{
        .io = null,
        .vfs_map = &vfs_map,
    });

    var diag_sink = corex.DiagnosticSink.init(allocator);
    defer diag_sink.deinit();
    var report = corex.runFourTierDiffOracleOnDb(
        allocator,
        &db,
        root_fid,
        .{
            .io = io,
            .vfs_source_map = &vfs_map,
            .extra_file_ids = all_extra_fids.items,
            .comptime_step_limit = 2_000_000_000,
            .comptime_mem_limit = 512 * 1024 * 1024,
            .diagnostic_sink = &diag_sink,
        },
    ) catch |err| {
        for (diag_sink.diagnostics.items) |diag_item| {
            std.debug.print(
                "\n[expectFourTierParityWithStdlib] fid={d} {d}..{d} {s}: {s}\n",
                .{
                    diag_item.primary_span.file_id.asInt(),
                    diag_item.primary_span.start_byte,
                    diag_item.primary_span.end_byte,
                    diag_item.code.asCodeStr(),
                    diag_item.message,
                },
            );
        }
        return err;
    };
    errdefer report.deinit(allocator);
    if (!report.is_all_matching) {
        std.debug.print("\n{s}\n", .{report.rendered_diff_table});
    }
    try std.testing.expect(report.is_all_matching);
    return report;
}

// ------------------------------------- PUBLIC API --------------------------------------

test "test_diff_oracle_four_tier_layouts_niche_sum_types_bitfields_and_result_cc" {
    var report = try expectFourTierParity(
        std.testing.allocator,
        std.testing.io,
        LAYOUT_NICHE_RESULT_SRC,
    );
    defer report.deinit(std.testing.allocator);

    try std.testing.expect(!report.outcomes[0].has_trapped);
    // `(5 + 100 + 20) + (3 + 12) + (6 + 11 + 4) + 10 + 12 + (-1) + 15 + 8 = 205`:
    try std.testing.expectEqual(@as(i64, 205), report.outcomes[0].return_scalar_i64);
}

test "test_diff_oracle_four_tier_defer_errdefer_and_autodrop_lifo_trace" {
    var report = try expectFourTierParity(
        std.testing.allocator,
        std.testing.io,
        DROP_DEFER_ERRDEFER_SRC,
    );
    defer report.deinit(std.testing.allocator);

    try std.testing.expect(!report.outcomes[0].has_trapped);
    // `ok_score = (10 + 20) + 3 = 33`; `err_score = 5` -> `38`:
    try std.testing.expectEqual(@as(i64, 38), report.outcomes[0].return_scalar_i64);
    // Call 1 (`ok`, moved `second_tok`): `consume(1020, drop 20)`, `defer(90)`, drop `first_tok(10)`;
    // Call 2 (`err`, kept `second_tok`): drop `second_tok(20)`, `errdefer(77)`, `defer(90)`, drop `first_tok(10)`:
    try std.testing.expectEqualSlices(
        i64,
        &[_]i64{ 1020, 20, 90, 10, 20, 77, 90, 10 },
        report.outcomes[0].drop_trace,
    );
}

test "test_diff_oracle_four_tier_soa_must_vectorize_and_local_closures" {
    var report = try expectFourTierParity(
        std.testing.allocator,
        std.testing.io,
        SOA_VECTORIZE_CLOSURE_SRC,
    );
    defer report.deinit(std.testing.allocator);

    try std.testing.expect(!report.outcomes[0].has_trapped);
    // `total_pos = (1 + 5 + 9 + 10) + (4 + 16) = 45`; `closure_sum = (13 + 12 + 5) = 30` -> `75`:
    try std.testing.expectEqual(@as(i64, 75), report.outcomes[0].return_scalar_i64);
}

test "test_diff_oracle_four_tier_atomics_simd_and_sys_write_streams" {
    var report = try expectFourTierParity(
        std.testing.allocator,
        std.testing.io,
        ATOMICS_SIMD_STREAMS_SRC,
    );
    defer report.deinit(std.testing.allocator);

    try std.testing.expect(!report.outcomes[0].has_trapped);
    try std.testing.expectEqualStrings("alpha-out\n", report.outcomes[0].stdout_bytes);
    try std.testing.expectEqualStrings("beta-err\n", report.outcomes[0].stderr_bytes);
    // `20 + 27 + 25 + 30 + 44 + ((5+6+7+8)*3 = 78) + 14 + 10 + 9 + 3 = 260`:
    try std.testing.expectEqual(@as(i64, 260), report.outcomes[0].return_scalar_i64);
}

test "test_diff_oracle_four_tier_sys_exit_and_deliberate_runtime_trap_parity" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] `@sys_exit(37)` exit-code + pre-exit stream/drop-trace parity:
    const sys_exit_src =
        "/# `@sys_exit` 4-Tier Parity\n" ++
        "pub fn main(): i32 {\n" ++
        "    @drop_trace(55);\n" ++
        "    _ = @sys_write(1, \"bye-37\\n\");\n" ++
        "    @sys_exit(37);\n" ++
        "}\n";
    var exit_report = try expectFourTierParity(allocator, io, sys_exit_src);
    defer exit_report.deinit(allocator);
    try std.testing.expect(!exit_report.outcomes[0].has_trapped);
    try std.testing.expectEqual(@as(i32, 37), exit_report.outcomes[0].exit_code);
    try std.testing.expectEqualStrings("bye-37\n", exit_report.outcomes[0].stdout_bytes);
    try std.testing.expectEqualSlices(i64, &[_]i64{55}, exit_report.outcomes[0].drop_trace);

    // [2] Deliberate `@panic("oracle_boom")` trap parity:
    const panic_src =
        "/# `@panic` 4-Tier Trap Parity\n" ++
        "pub fn main(): i32 {\n" ++
        "    @drop_trace(404);\n" ++
        "    @panic(\"oracle_boom\");\n" ++
        "}\n";
    var panic_report = try expectFourTierParity(allocator, io, panic_src);
    defer panic_report.deinit(allocator);
    try std.testing.expect(panic_report.outcomes[0].has_trapped);
    try std.testing.expectEqual(@as(i32, 101), panic_report.outcomes[0].exit_code);
    try std.testing.expectEqualStrings("panic: oracle_boom\n", panic_report.outcomes[0].stderr_bytes);
    try std.testing.expectEqualSlices(i64, &[_]i64{404}, panic_report.outcomes[0].drop_trace);

    // [3] Deliberate checked signed integer overflow trap parity:
    const overflow_src =
        "/# Checked Overflow 4-Tier Trap Parity\n" ++
        "@inline(never)\n" ++
        "pub fn hidden_delta(): i32 {\n" ++
        "    return 1;\n" ++
        "}\n" ++
        "\n" ++
        "pub fn main(): i32 {\n" ++
        "    let max_val: i32 = 2_147_483_647;\n" ++
        "    return max_val + hidden_delta();\n" ++
        "}\n";
    var ovf_report = try expectFourTierParity(allocator, io, overflow_src);
    defer ovf_report.deinit(allocator);
    try std.testing.expect(ovf_report.outcomes[0].has_trapped);
    try std.testing.expectEqual(@as(i32, 101), ovf_report.outcomes[0].exit_code);

    // [4] Monochrome box-drawing diff renderer verification on synthetic mismatch:
    const synthetic_tiers = [4]OracleTierOutcome{
        .{ .return_scalar_i64 = 10, .exit_code = 10 },
        .{ .return_scalar_i64 = 10, .exit_code = 10 },
        .{ .return_scalar_i64 = 99, .exit_code = 99 },
        .{ .return_scalar_i64 = 10, .exit_code = 10 },
    };
    const diff_res = try diff_oracle.compareOutcomesAndRenderTable(allocator, &synthetic_tiers);
    defer if (diff_res.rendered_table.len > 0) allocator.free(diff_res.rendered_table);
    try std.testing.expect(!diff_res.is_all_matching);
    try std.testing.expect(std.mem.indexOf(u8, diff_res.rendered_table, "╭") != null);
    try std.testing.expect(std.mem.indexOf(u8, diff_res.rendered_table, "✗") != null);
}

test "test_cli_end_to_end_build_emit_c_emit_llvm_fuzz_run_test_diff_backends_and_e0006" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const cli_src_path = ".zig-cache/phase7_cli_e2e_app.cx";
    const cli_exe_path = try std.fmt.allocPrint(
        allocator,
        ".zig-cache/phase7_cli_e2e_app{s}",
        .{TargetSpec.host().executableExtension()},
    );
    defer allocator.free(cli_exe_path);
    const cli_c_path = ".zig-cache/phase7_cli_e2e_app.c";
    const cli_ll_path = ".zig-cache/phase7_cli_e2e_app.ll";
    const cli_fuzz_path = try std.fmt.allocPrint(
        allocator,
        ".zig-cache/phase7_cli_e2e_fuzz{s}",
        .{TargetSpec.host().executableExtension()},
    );
    defer allocator.free(cli_fuzz_path);

    const cli_app_source =
        "/# Phase 7 CLI End-to-End Integration Program\n" ++
        "pub fn compute_tag(step: i32): i32 {\n" ++
        "    if step > 2 {\n" ++
        "        return step * 4;\n" ++
        "    }\n" ++
        "    return step + 1;\n" ++
        "}\n" ++
        "\n" ++
        "pub fn main(): i32 {\n" ++
        "    _ = @sys_write(1, \"cli-run-ok\\n\");\n" ++
        "    return compute_tag(5) - 20;\n" ++
        "}\n";

    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = cli_src_path, .data = cli_app_source });
    defer std.Io.Dir.cwd().deleteFile(io, cli_src_path) catch {};
    defer std.Io.Dir.cwd().deleteFile(io, cli_exe_path) catch {};
    defer std.Io.Dir.cwd().deleteFile(io, cli_c_path) catch {};
    defer std.Io.Dir.cwd().deleteFile(io, cli_ll_path) catch {};
    defer std.Io.Dir.cwd().deleteFile(io, cli_fuzz_path) catch {};

    var stdout_buf: [8192]u8 = undefined;
    const stderr_buf = try allocator.alloc(u8, 256 * 1024);
    defer allocator.free(stderr_buf);

    // [1] `corex build <src> -o <exe>`:
    {
        var out_w = std.Io.Writer.fixed(&stdout_buf);
        var err_w = std.Io.Writer.fixed(stderr_buf);
        const code = try router.runCli(
            allocator,
            io,
            null,
            &.{ "--color=never", "build", cli_src_path, "-o", cli_exe_path },
            &out_w,
            &err_w,
        );
        if (code != 0) {
            std.debug.print("cli e2e build stderr:\n{s}\n", .{err_w.buffered()});
        }
        try std.testing.expectEqual(@as(u8, 0), code);
        try std.testing.expect(std.mem.indexOf(u8, out_w.buffered(), "✓ build") != null);
    }

    // [2] `corex build --ofmt=c --emit-c <src> -o <c_file>`:
    {
        var out_w = std.Io.Writer.fixed(&stdout_buf);
        var err_w = std.Io.Writer.fixed(stderr_buf);
        const code = try router.runCli(
            allocator,
            io,
            null,
            &.{ "--color=never", "build", "--ofmt=c", "--emit-c", cli_src_path, "-o", cli_c_path },
            &out_w,
            &err_w,
        );
        try std.testing.expectEqual(@as(u8, 0), code);
        const emitted_c = try std.Io.Dir.cwd().readFileAlloc(
            io,
            cli_c_path,
            allocator,
            .limited(2 * 1024 * 1024),
        );
        defer allocator.free(emitted_c);
        try std.testing.expect(std.mem.indexOf(u8, emitted_c, "int main(void)") != null);
    }

    // [3] `corex build --emit-llvm <src> -o <ll_file>`:
    {
        var out_w = std.Io.Writer.fixed(&stdout_buf);
        var err_w = std.Io.Writer.fixed(stderr_buf);
        const code = try router.runCli(
            allocator,
            io,
            null,
            &.{ "--color=never", "build", "--emit-llvm", cli_src_path, "-o", cli_ll_path },
            &out_w,
            &err_w,
        );
        try std.testing.expectEqual(@as(u8, 0), code);
        const emitted_ll = try std.Io.Dir.cwd().readFileAlloc(
            io,
            cli_ll_path,
            allocator,
            .limited(2 * 1024 * 1024),
        );
        defer allocator.free(emitted_ll);
        try std.testing.expect(std.mem.indexOf(u8, emitted_ll, "define i32 @main(") != null);
    }

    // [4] `corex build --fuzz <src> -o <fuzz_exe>` + `COREX_FUZZ_STATS=1`:
    {
        var out_w = std.Io.Writer.fixed(&stdout_buf);
        var err_w = std.Io.Writer.fixed(stderr_buf);
        const code = try router.runCli(
            allocator,
            io,
            null,
            &.{ "--color=never", "build", "--fuzz", cli_src_path, "-o", cli_fuzz_path },
            &out_w,
            &err_w,
        );
        try std.testing.expectEqual(@as(u8, 0), code);

        var env_map = std.process.Environ.Map.init(allocator);
        defer env_map.deinit();
        try env_map.put("COREX_FUZZ_STATS", "1");

        const fuzz_run = try std.process.run(allocator, io, .{
            .argv = &.{cli_fuzz_path},
            .environ_map = &env_map,
        });
        defer allocator.free(fuzz_run.stdout);
        defer allocator.free(fuzz_run.stderr);
        try std.testing.expect(std.mem.indexOf(u8, fuzz_run.stderr, "SANCOV_EDGES:") != null);
    }

    // [5] `corex run <src> -- arg_alpha arg_beta`:
    {
        var out_w = std.Io.Writer.fixed(&stdout_buf);
        var err_w = std.Io.Writer.fixed(stderr_buf);
        const code = try router.runCli(
            allocator,
            io,
            null,
            &.{ "--color=never", "run", cli_src_path, "--", "arg_alpha", "arg_beta" },
            &out_w,
            &err_w,
        );
        try std.testing.expectEqual(@as(u8, 0), code);
        try std.testing.expectEqualStrings("cli-run-ok\n", out_w.buffered());
    }

    // [6] `corex test --diff-backends <src>`:
    {
        var out_w = std.Io.Writer.fixed(&stdout_buf);
        var err_w = std.Io.Writer.fixed(stderr_buf);
        const code = try router.runCli(
            allocator,
            io,
            null,
            &.{ "--color=never", "test", "--diff-backends", cli_src_path },
            &out_w,
            &err_w,
        );
        if (code != 0) {
            std.debug.print("test --diff-backends stderr:\n{s}\n", .{err_w.buffered()});
        }
        try std.testing.expectEqual(@as(u8, 0), code);
        try std.testing.expect(std.mem.indexOf(u8, out_w.buffered(), "✓ test") != null);
    }

    // [7] Invalid `--target=sparc64-solaris` emits `E0006` + catalog parity on `E0007`/`E0008`:
    {
        try std.testing.expectEqualStrings(
            "E0006",
            DiagnosticCode.e0006_invalid_target_triple.asCodeStr(),
        );
        try std.testing.expectEqualStrings(
            "E0007",
            DiagnosticCode.e0007_codegen_backend_failure.asCodeStr(),
        );
        try std.testing.expectEqualStrings(
            "E0008",
            DiagnosticCode.e0008_linker_invocation_failed.asCodeStr(),
        );
        var out_w = std.Io.Writer.fixed(&stdout_buf);
        var err_w = std.Io.Writer.fixed(stderr_buf);
        const code = try router.runCli(
            allocator,
            io,
            null,
            &.{ "--color=never", "build", "--target=sparc64-solaris", cli_src_path },
            &out_w,
            &err_w,
        );
        try std.testing.expectEqual(@as(u8, 1), code);
        try std.testing.expect(std.mem.indexOf(u8, err_w.buffered(), "E0006") != null);
    }
}

test "test_regression_refined_niche_option_packed_align_and_aggregate_insert" {
    const src =
        \\@derive(Copy, Clone, Equatable)
        \\pub enum SmallPos: u32 {
        \\    One = 1,
        \\    Ten = 10,
        \\}
        \\@derive(Copy, Clone, Equatable)
        \\pub enum MidPos: u32 {
        \\    Five = 5,
        \\    Ten = 10,
        \\}
        \\
        \\@repr(C, packed: true)
        \\pub struct UnalignedFrame {
        \\    pub prefix: u8,
        \\    pub payload: u64,
        \\    pub tail: u32,
        \\}
        \\
        \\pub fn classify_small_opt(maybe_small: SmallPos?): i32 {
        \\    return match maybe_small {
        \\        .Some(val_s) => (val_s as u32) as% i32,
        \\        .None => -3,
        \\    };
        \\}
        \\
        \\pub fn classify_mid_opt(maybe_mid: MidPos?): i32 {
        \\    return match maybe_mid {
        \\        .Some(val_m) => (val_m as u32) as% i32,
        \\        .None => -7,
        \\    };
        \\}
        \\
        \\pub fn replace_packed_payload(base_frame: UnalignedFrame, next_payload: u64): UnalignedFrame {
        \\    var updated: UnalignedFrame = base_frame;
        \\    updated.payload = next_payload;
        \\    return updated;
        \\}
        \\
        \\pub fn bump_packed_slot(frame_ref: &mut UnalignedFrame, delta: u64) {
        \\    frame_ref.*.payload += delta;
        \\}
        \\
        \\pub fn main(): i32 {
        \\    let s_one: SmallPos = .One;
        \\    let s_ten: SmallPos = .Ten;
        \\    let m_five: MidPos = .Five;
        \\    let m_ten: MidPos = .Ten;
        \\    let opt_s1: SmallPos? = .Some(s_one);
        \\    let opt_s10: SmallPos? = .Some(s_ten);
        \\    let opt_snone: SmallPos? = .None;
        \\    let opt_m5: MidPos? = .Some(m_five);
        \\    let opt_mnone: MidPos? = .None;
        \\    let eq_bonus = if opt_s1 != opt_snone and opt_m5 != opt_mnone => 4 else 0;
        \\
        \\    var frame = UnalignedFrame { prefix: 3, payload: 100, tail: 9 };
        \\    frame = replace_packed_payload(frame, 200);
        \\    bump_packed_slot(&mut frame, 15);
        \\
        \\    let niche_sum: i32 = classify_small_opt(opt_s1) + classify_small_opt(opt_s10) +
        \\        classify_small_opt(opt_snone) + classify_mid_opt(opt_m5) +
        \\        classify_mid_opt(.Some(m_ten)) + classify_mid_opt(opt_mnone);
        \\    return niche_sum + eq_bonus + (frame.prefix as i32) + (frame.payload as% i32) + (frame.tail as% i32);
        \\}
    ;

    var report = try expectFourTierParity(std.testing.allocator, std.testing.io, src);
    defer report.deinit(std.testing.allocator);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    // `niche_sum = 1 + 10 - 3 + 5 + 10 - 7 = 16`; `eq_bonus = 4`; `frame = 3 + 215 + 9 = 227` -> `247`:
    try std.testing.expectEqual(@as(i64, 247), report.outcomes[0].return_scalar_i64);
}

test "test_regression_must_vectorize_scalar_reduction_and_shared_mvs_aliasing" {
    const src =
        \\pub fn sum_slice_vectorized(lanes: &[i32]): i32 {
        \\    var acc: i32 = 0;
        \\    var idx: usize = 0;
        \\    @must_vectorize
        \\    while idx < lanes.len() {
        \\        acc = acc + lanes[idx];
        \\        idx += 1;
        \\    }
        \\    return acc;
        \\}
        \\
        \\pub fn add_aliased_shared_refs(lhs_ref: &i32, rhs_ref: &i32, dst_acc: &mut i32) {
        \\    dst_acc.* = dst_acc.* + lhs_ref.* + rhs_ref.*;
        \\}
        \\
        \\pub fn main(): i32 {
        \\    let data_arr: [i32; 8] = [2, 4, 6, 8, 1, 3, 5, 7];
        \\    var total: i32 = sum_slice_vectorized(&data_arr);
        \\    let shared_cell: i32 = 11;
        \\    add_aliased_shared_refs(&shared_cell, &shared_cell, &mut total);
        \\    return total;
        \\}
    ;

    var report = try expectFourTierParity(std.testing.allocator, std.testing.io, src);
    defer report.deinit(std.testing.allocator);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    // `sum = 36`; `+ 11 + 11 = 58`:
    try std.testing.expectEqual(@as(i64, 58), report.outcomes[0].return_scalar_i64);
}

test "test_regression_slice_array_coercion_const_str_ref_derive_debug_and_composite_eq" {
    const src =
        \\@derive(Debug)
        \\pub struct StatusBadge {
        \\    pub code: i32,
        \\}
        \\
        \\pub const BANNER_TEXT: str = "corex-rodata";
        \\
        \\pub fn read_borrowed_slice(bytes_ref: &[u8]): i32 {
        \\    return (bytes_ref.len() as% i32) + (bytes_ref[0] as i32) + (bytes_ref[3] as i32);
        \\}
        \\
        \\pub fn read_borrowed_str(text_ref: &str): i32 {
        \\    return text_ref.*.len() as% i32;
        \\}
        \\
        \\pub fn inspect_badge_debug_len(val: i32): i32 {
        \\    let badge = StatusBadge { code: val };
        \\    let dbg_str: str = badge.debug();
        \\    return if dbg_str.len() > 0 { 5 } else { 0 };
        \\}
        \\
        \\pub fn main(): i32 {
        \\    let raw_quad: [u8; 4] = [10, 20, 30, 40];
        \\    let coerced_score: i32 = read_borrowed_slice(&raw_quad);
        \\    let banner_len: i32 = read_borrowed_str(&BANNER_TEXT) + read_borrowed_str(&"ok");
        \\    let dbg_ok: i32 = inspect_badge_debug_len(7);
        \\    let opt_pair_a: [i32; 2]? = .Some([1, 2]);
        \\    let opt_pair_b: [i32; 2]? = .Some([1, 2]);
        \\    let opt_pair_c: [i32; 2]? = .Some([1, 3]);
        \\    let eq_score: i32 = if opt_pair_a == opt_pair_b and opt_pair_a != opt_pair_c { 17 } else { 0 };
        \\    return coerced_score + banner_len + dbg_ok + eq_score;
        \\}
    ;

    var report = try expectFourTierParity(std.testing.allocator, std.testing.io, src);
    defer report.deinit(std.testing.allocator);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    // `coerced_score = 4 + 10 + 40 = 54`; `banner_len = 12 + 2 = 14`; `dbg_ok = 5`; `eq_score = 17` -> `90`:
    try std.testing.expectEqual(@as(i64, 90), report.outcomes[0].return_scalar_i64);
}

test "test_regression_128bit_float_casts_bitfields_c_union_and_closure_pass_modes" {
    const src =
        \\pub bit_field WideBits: u128 {
        \\    pub lo_word: u64,
        \\    pub hi_tag: u32,
        \\    pub top_rest: u32,
        \\}
        \\
        \\@repr(C)
        \\pub union WordBytes {
        \\    pub as_f32: f32,
        \\    pub as_u32: u32,
        \\}
        \\
        \\pub struct BigTriple {
        \\    pub first: i64,
        \\    pub second: i64,
        \\    pub third: i64,
        \\}
        \\
        \\pub fn main(): i32 {
        \\    let wide_neg: i128 = -8_000_000_000;
        \\    let as_f64: f64 = wide_neg as% f64;
        \\    let back_i128: i128 = as_f64 as| i128;
        \\    let interp_s: str = comptime f"v={-8_000_000_000_i128}";
        \\    let cast_ok: i32 = if back_i128 == wide_neg and interp_s == "v=-8000000000" { 13 } else { 0 };
        \\
        \\    var wbf = WideBits { lo_word: 9, hi_tag: 42, top_rest: 3 };
        \\    wbf.hi_tag = 55;
        \\    let bf_score: i32 = (wbf.lo_word as% i32) + (wbf.hi_tag as% i32) + (wbf.top_rest as% i32);
        \\
        \\    let u_one = WordBytes { as_f32: 1.0 };
        \\    let raw_ieee: u32 = unsafe { u_one.as_u32 };
        \\    let union_ok: i32 = if raw_ieee == 0x3F80_0000 { 19 } else { 0 };
        \\
        \\    let scale_bias: i64 = 4;
        \\    let bias_ref: &i64 = &scale_bias;
        \\    @local let sum_big = |triple_in: BigTriple|: i64 =>
        \\        triple_in.first + triple_in.second + triple_in.third + bias_ref.*;
        \\    let closure_val: i32 = sum_big(BigTriple { first: 5, second: 6, third: 7 }) as% i32;
        \\    return cast_ok + bf_score + union_ok + closure_val;
        \\}
    ;

    var report = try expectFourTierParity(std.testing.allocator, std.testing.io, src);
    defer report.deinit(std.testing.allocator);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    // `cast_ok = 13`; `bf_score = 9 + 55 + 3 = 67`; `union_ok = 19`; `closure_val = 22` -> `121`:
    try std.testing.expectEqual(@as(i64, 121), report.outcomes[0].return_scalar_i64);
}

test "test_phase75_four_tier_parity_se01_to_se08_and_unreachable_dollar_traps" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] Full 4-tier parity across `SE-01`–`SE-08` (`ConditionScope` pre-`else` `@drop_trace`, `orelse`,
    // `$` indexing/slicing, nested `$` scopes, `bind_sub_pat` + `slice_pat`, named args, `with context`):
    const phase75_showcase_src =
        \\pub struct DropItem {
        \\    pub marker: i64,
        \\}
        \\impl DropItem {
        \\    pub fn drop(&mut self) {
        \\        @drop_trace(self.marker);
        \\    }
        \\}
        \\
        \\pub fn maybe_drop_item(is_some: bool, marker: i64): DropItem? {
        \\    if is_some {
        \\        return .Some(DropItem { marker: marker });
        \\    }
        \\    return .None;
        \\}
        \\
        \\pub fn scale_and_offset(val_in: i32, factor: i32 = 2, delta: i32 = 3): i32 {
        \\    return val_in * factor + delta;
        \\}
        \\
        \\pub fn read_cancel_bonus(): i32 {
        \\    let fp = context.cancel_token.flag_ptr;
        \\    if fp.is_null() { return 0; }
        \\    return unsafe { fp.* as% i32 };
        \\}
        \\
        \\pub fn match_slice_and_at(items: &[i32], opt_num: i32?): i32 {
        \\    let slice_part: i32 = match items {
        \\        [] => 0,
        \\        [single_v] => single_v,
        \\        [first_v, ..mid_sub, last_v] => first_v + (mid_sub.len() as% i32) * 10 + last_v,
        \\    };
        \\    let at_part: i32 = match opt_num {
        \\        whole_opt := .Some(inner_v) => if whole_opt is .Some(dup_v) { inner_v + dup_v } else { 0 },
        \\        .None => 0,
        \\    };
        \\    return slice_part + at_part;
        \\}
        \\
        \\pub fn main(): i32 {
        \\    let cond_score: i32 = if maybe_drop_item(true, 11) is .Some(item_a) and
        \\        (item_b := DropItem { marker: 22 }).marker > 50
        \\    {
        \\        (item_a.marker as% i32) + (item_b.marker as% i32)
        \\    } else if (fallback_n := 6) > 4 {
        \\        @drop_trace(99);
        \\        fallback_n
        \\    } else {
        \\        0
        \\    };
        \\
        \\    var loop_sum: i32 = 0;
        \\    var step_opt: i32? = .Some(3);
        \\    while step_opt is .Some(cur_step) and (next_step := cur_step - 1) >= 0 {
        \\        loop_sum = loop_sum + cur_step;
        \\        step_opt = if next_step > 0 { .Some(next_step) } else { .None };
        \\    }
        \\
        \\    let none_opt: i32? = .None;
        \\    let some_opt: i32? = .Some(5);
        \\    let orelse_score: i32 = (none_opt orelse 7) + (some_opt orelse 99);
        \\
        \\    let outer_nums: [i32; 6] = [2, 4, 6, 8, 10, 12];
        \\    let inner_idx: [usize; 3] = [5, 3, 1];
        \\    let nested_view: &[i32] = outer_nums[inner_idx[$ - 1]..$ - 1];
        \\    let incl_view: &[i32] = outer_nums[0..=2];
        \\    let mid_str: str = "corex"[1..$ - 1];
        \\    let slice_score: i32 = nested_view[$ - 1] + incl_view[$ - 1] + (mid_str.len() as% i32);
        \\
        \\    let pat_score: i32 = match_slice_and_at(nested_view, .Some(4));
        \\    let pipe_score: i32 = scale_and_offset(5, delta: 4, factor: 3);
        \\
        \\    let outer_flag: u64 = 15;
        \\    let inner_flag: u64 = 20;
        \\    let outer_tok = CancelToken { flag_ptr: &raw outer_flag };
        \\    let inner_tok = CancelToken { flag_ptr: &raw inner_flag };
        \\    let outer_ctx: i32 = with context.cancel_token = outer_tok {
        \\        let inner_ctx: i32 = with context.cancel_token = inner_tok {
        \\            read_cancel_bonus()
        \\        };
        \\        inner_ctx + read_cancel_bonus()
        \\    };
        \\    let ctx_score: i32 = outer_ctx + read_cancel_bonus();
        \\
        \\    return cond_score + loop_sum + orelse_score + slice_score + pat_score + pipe_score + ctx_score;
        \\}
    ;

    var ok_report = try expectFourTierParity(allocator, io, phase75_showcase_src);
    defer ok_report.deinit(allocator);
    try std.testing.expect(!ok_report.outcomes[0].has_trapped);
    // Pre-`else` drop trace; `item_b` (`22`), `item_a` (`11`), then `else if` `@drop_trace(99)`:
    try std.testing.expectEqualSlices(i64, &[_]i64{ 22, 11, 99 }, ok_report.outcomes[0].drop_trace);
    // `cond_score = 6`, `loop_sum = 6`, `orelse_score = 12`, `slice_score = 19`, `pat_score = 42`,
    // `pipe_score = 19`, and `ctx_score = 35`, yielding `6 + 6 + 12 + 19 + 42 + 19 + 35 = 139`:
    try std.testing.expectEqual(@as(i64, 139), ok_report.outcomes[0].return_scalar_i64);

    // [2] Deliberate runtime `unreachable` (`MirTrapReason.unreachable_reached`) traps uniformly (`exit 101`):
    const unreach_trap_src =
        \\pub fn pick_branch(code: i32): i32 {
        \\    if code == 0 {
        \\        return 10;
        \\    }
        \\    unreachable;
        \\}
        \\pub fn main(): i32 {
        \\    return pick_branch(1);
        \\}
    ;
    var unreach_report = try expectFourTierParity(allocator, io, unreach_trap_src);
    defer unreach_report.deinit(allocator);
    try std.testing.expect(unreach_report.outcomes[0].has_trapped);
    try std.testing.expectEqual(@as(i32, 101), unreach_report.outcomes[0].exit_code);

    // [3] Runtime `$ - back_step` underflow traps even in `--release` across all 4 tiers (`SE-04`, `exit 101`):
    const dollar_trap_src =
        \\pub fn pick_from_end(items: &[i32], back_step: usize): i32 {
        \\    return items[$ - back_step];
        \\}
        \\pub fn main(): i32 {
        \\    let nums: [i32; 3] = [10, 20, 30];
        \\    return pick_from_end(&nums, 5);
        \\}
    ;
    var dollar_report = try expectFourTierParity(allocator, io, dollar_trap_src);
    defer dollar_report.deinit(allocator);
    try std.testing.expect(dollar_report.outcomes[0].has_trapped);
    try std.testing.expectEqual(@as(i32, 101), dollar_report.outcomes[0].exit_code);
}

test "test_regression_four_tier_linear_complement_partial_variant_and_cond_drops" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const complement_drops_src =
        \\@linear
        \\pub struct LinearToken {
        \\    pub id: i32,
        \\}
        \\
        \\pub fn consume_linear(tok: own LinearToken): i32 {
        \\    let LinearToken { id } = tok;
        \\    return id;
        \\}
        \\
        \\pub struct DropGuard {
        \\    pub tag: i64,
        \\}
        \\
        \\impl DropGuard {
        \\    pub fn drop(&mut self) {
        \\        @drop_trace(self.tag);
        \\    }
        \\}
        \\
        \\pub enum Outcome {
        \\    Ok(LinearToken),
        \\    Msg(DropGuard),
        \\    Code(usize),
        \\}
        \\
        \\pub enum OpenRes {
        \\    Ok(LinearToken),
        \\    IoErr(DropGuard),
        \\    PathErr(DropGuard),
        \\}
        \\
        \\pub enum GuardPair {
        \\    Both(DropGuard, DropGuard),
        \\    Empty,
        \\}
        \\
        \\pub fn handle_outcome_code(): i32 {
        \\    let out_val: Outcome = .Code(3735928559);
        \\    if out_val is .Ok(lin_tok) {
        \\        return consume_linear(own lin_tok);
        \\    }
        \\    return 10;
        \\}
        \\
        \\pub fn handle_outcome_msg(): i32 {
        \\    let out_val: Outcome = .Msg(DropGuard { tag: 77 });
        \\    if out_val is .Ok(lin_tok) {
        \\        return consume_linear(own lin_tok);
        \\    }
        \\    return 20;
        \\}
        \\
        \\pub fn handle_open_path_err(): i32 {
        \\    let open_val: OpenRes = .PathErr(DropGuard { tag: 88 });
        \\    if open_val is .Ok(lin_tok) {
        \\        return consume_linear(own lin_tok);
        \\    }
        \\    return 30;
        \\}
        \\
        \\pub fn handle_partial_pair(): i32 {
        \\    let pair_val: GuardPair = .Both(DropGuard { tag: 11 }, DropGuard { tag: 22 });
        \\    if pair_val is .Both(first_guard, _) {
        \\        @drop_trace(100);
        \\        return first_guard.tag as% i32;
        \\    }
        \\    return 0;
        \\}
        \\
        \\pub fn make_opt_guard(is_some: bool, tag: i64): DropGuard? {
        \\    if is_some {
        \\        return .Some(DropGuard { tag: tag });
        \\    }
        \\    return .None;
        \\}
        \\
        \\pub fn handle_cond_else_drop(): i32 {
        \\    if not (make_opt_guard(true, 5) is not .None) {
        \\        @drop_trace(300);
        \\        return 1;
        \\    } else {
        \\        @drop_trace(400);
        \\        return 40;
        \\    }
        \\}
        \\
        \\pub fn main(): i32 {
        \\    let code_part: i32 = handle_outcome_code();
        \\    let msg_part: i32 = handle_outcome_msg();
        \\    let open_part: i32 = handle_open_path_err();
        \\    let pair_part: i32 = handle_partial_pair();
        \\    let cond_part: i32 = handle_cond_else_drop();
        \\    return code_part + msg_part + open_part + pair_part + cond_part;
        \\}
    ;

    var report = try expectFourTierParity(allocator, io, complement_drops_src);
    defer report.deinit(allocator);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    // `.Code(0xDEADBEEF)` emits zero drop trace; `.Msg(77)` -> `77`; `.PathErr(88)` -> `88`;
    // `.Both(11, 22)` partial move -> `100, 22, 11`; `hir_if` condition scope -> `5` before `400`:
    try std.testing.expectEqualSlices(
        i64,
        &[_]i64{ 77, 88, 100, 22, 11, 5, 400 },
        report.outcomes[0].drop_trace,
    );
    try std.testing.expectEqual(@as(i64, 111), report.outcomes[0].return_scalar_i64);
}

test "test_regression_four_tier_context_arena_closure_drop_and_dependent_defaults" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ctx_defaults_src =
        \\pub struct Arena {
        \\    pub bump_tag: usize,
        \\}
        \\
        \\impl Arena {
        \\    pub fn release(&mut self) {}
        \\}
        \\
        \\pub struct CtxDropProbe {
        \\    pub marker: i64,
        \\}
        \\
        \\impl CtxDropProbe {
        \\    pub fn drop(&mut self) {
        \\        let fp = context.cancel_token.flag_ptr;
        \\        let bonus: i64 = if fp.is_null() => 0_i64 else unsafe { fp.* as% i64 };
        \\        @drop_trace(self.marker + bonus);
        \\    }
        \\}
        \\
        \\pub const MAX_RETRIES: i32 = 4;
        \\
        \\pub fn make_window(lo: i32, mid: i32 = lo + 5, hi: i32 = mid * 2): i32 {
        \\    return hi - lo;
        \\}
        \\
        \\pub fn match_const_pat(retries: i32): i32 {
        \\    if retries is MAX_RETRIES {
        \\        return 7;
        \\    }
        \\    return 0;
        \\}
        \\
        \\pub fn run_arena_context(): i32 {
        \\    let initial_alloc = context.allocator;
        \\    _ = initial_alloc._handle;
        \\    var local_arena = Arena { bump_tag: 99 };
        \\    defer local_arena.release();
        \\    with context.allocator = &mut local_arena {
        \\        let active_alloc = context.allocator;
        \\        return if active_alloc._handle != 0 { 9 } else { 0 };
        \\    }
        \\}
        \\
        \\pub fn run_closure_and_drop_in_with(): i32 {
        \\    let read_cancel = @local |bonus: i32|: i32 {
        \\        let fp = context.cancel_token.flag_ptr;
        \\        let cur: i32 = if fp.is_null() => 0 else unsafe { fp.* as% i32 };
        \\        return cur + bonus;
        \\    };
        \\    let active_flag: u64 = 33;
        \\    let active_tok = CancelToken { flag_ptr: &raw active_flag };
        \\    let inner_res: i32 = with context.cancel_token = active_tok {
        \\        let inner_probe = CtxDropProbe { marker: 100 };
        \\        _ = inner_probe.marker;
        \\        read_cancel(7)
        \\    };
        \\    let outer_probe = CtxDropProbe { marker: 200 };
        \\    _ = outer_probe.marker;
        \\    let snap_ctx = context;
        \\    return inner_res + read_cancel(0) + (snap_ctx.rng_seed as% i32);
        \\}
        \\
        \\pub fn main(): i32 {
        \\    let win_pos: i32 = make_window(3);
        \\    let win_named: i32 = make_window(mid: 10, lo: 4);
        \\    let pat_part: i32 = match_const_pat(4);
        \\    let arena_part: i32 = run_arena_context();
        \\    let ctx_part: i32 = run_closure_and_drop_in_with();
        \\    return win_pos + win_named + pat_part + arena_part + ctx_part;
        \\}
    ;

    var report = try expectFourTierParity(allocator, io, ctx_defaults_src);
    defer report.deinit(allocator);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    // `inner_probe` drops inside `with context.cancel_token = 33` (`133`); `outer_probe` drops after restore (`200`):
    try std.testing.expectEqualSlices(i64, &[_]i64{ 133, 200 }, report.outcomes[0].drop_trace);
    // `win_pos = 13`; `win_named = 16`; `pat_part = 7`; `arena_part = 9`; `ctx_part = 40` -> `85`:
    try std.testing.expectEqual(@as(i64, 85), report.outcomes[0].return_scalar_i64);
}

test "test_regression_four_tier_primitive_float_ne_and_alias_endian_helpers" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const endian_src =
        \\pub type Word = u32;
        \\@derive(Copy, Clone, Equatable)
        \\@repr(transparent)
        \\pub struct NetPort(pub u16);
        \\
        \\pub fn main(): i32 {
        \\    let ne_word: u32 = 0x1234_5678;
        \\    let ne_round: u32 = u32.from_ne_bytes(ne_word.to_ne_bytes());
        \\    let ne_ok: i32 = if ne_round == ne_word { 11 } else { 0 };
        \\
        \\    let f32_five: f32 = f32.from_le_bytes([0x00, 0x00, 0xA0, 0x40]);
        \\    let f32_three: f32 = f32.from_be_bytes([0x40, 0x40, 0x00, 0x00]);
        \\    let f32_ne: f32 = f32.from_ne_bytes(f32_five.to_ne_bytes());
        \\    let f32_be_hi: u8 = f32_three.to_be_bytes()[0];
        \\    let f32_le_hi: u8 = f32_five.to_le_bytes()[3];
        \\    let f32_score: i32 = (f32_ne as| i32) + (f32_three as| i32) +
        \\        (if f32_be_hi == 0x40 and f32_le_hi == 0x40 { 7 } else { 0 });
        \\
        \\    let f64_nine: f64 = f64.from_le_bytes([0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x22, 0x40]);
        \\    let f64_seven: f64 = f64.from_be_bytes([0x40, 0x1C, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]);
        \\    let f64_ne: f64 = f64.from_ne_bytes(f64_nine.to_ne_bytes());
        \\    let f64_be_sec: u8 = f64_seven.to_be_bytes()[1];
        \\    let f64_score: i32 = (f64_ne as| i32) + (f64_seven as| i32) +
        \\        (if f64_be_sec == 0x1C { 13 } else { 0 });
        \\
        \\    let alias_max_ok: i32 = if Word.MAX == 0xFFFF_FFFF { 5 } else { 0 };
        \\    let alias_word: Word = Word.from_le_bytes([19, 0, 0, 0]);
        \\    let http_port = NetPort(u16.from_be_bytes([0x00, 0x50]));
        \\    let port_lo: i32 = http_port.0.to_be_bytes()[1] as i32;
        \\    let lit_bytes_ok: i32 = if (258).to_le_bytes()[1] == 1 and (2.0).to_be_bytes()[0] == 0x40 { 3 } else { 0 };
        \\
        \\    return ne_ok + f32_score + f64_score + alias_max_ok + (alias_word as% i32) + port_lo + lit_bytes_ok;
        \\}
    ;

    var report = try expectFourTierParity(allocator, io, endian_src);
    defer report.deinit(allocator);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    // `ne_ok = 11`; `f32_score = 5 + 3 + 7 = 15`; `f64_score = 9 + 7 + 13 = 29`;
    // `alias_max_ok = 5`; `alias_word = 19`; `port_lo = 80`; `lit_bytes_ok = 3` -> `162`:
    try std.testing.expectEqual(@as(i64, 162), report.outcomes[0].return_scalar_i64);
}

test "test_phase76_four_tier_parity_dr22_strings_fmt_update_swap_subscript_loc_builder_and_fsm" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const dr22_showcase_src =
        \\pub struct DropBox {
        \\    pub id: i64,
        \\}
        \\impl DropBox {
        \\    pub fn drop(&mut self) {
        \\        @drop_trace(self.id);
        \\    }
        \\}
        \\
        \\pub struct ConfigCopy {
        \\    pub width: i32,
        \\    pub height: i32,
        \\    pub scale: i32,
        \\}
        \\
        \\pub struct PacketOwned {
        \\    pub code: i32,
        \\    pub guard_keep: DropBox,
        \\    pub guard_replace: DropBox,
        \\}
        \\
        \\pub struct Ring4 {
        \\    pub slots: [i32; 4],
        \\}
        \\impl Ring4 {
        \\    pub subscript(idx: usize): i32 {
        \\        & {
        \\            yield &self.slots[idx % 4];
        \\        }
        \\        &mut {
        \\            yield &mut self.slots[idx % 4];
        \\        }
        \\    }
        \\}
        \\
        \\pub struct RowBuilder {
        \\    pub total: i32,
        \\    pub count: i32,
        \\}
        \\@builder_item
        \\pub fn item(bld: &mut RowBuilder, weight: i32) {
        \\    bld.total = bld.total + weight;
        \\    bld.count = bld.count + 1;
        \\}
        \\
        \\pub fn build_rows(seed: i32, body: @builder |&mut RowBuilder|): i32 {
        \\    var bld = RowBuilder { total: seed, count: 0 };
        \\    body(&mut bld);
        \\    return bld.total + bld.count * 10;
        \\}
        \\
        \\pub fn swap_pair(left: &mut i32, right: &mut i32) {
        \\    (left.*, right.*) = (right.*, left.*);
        \\}
        \\
        \\pub fn caller_probe(loc: SourceLoc = @caller_location()): i32 {
        \\    return (if loc.line > 50 { 9 } else { 0 }) + (loc.fn_name.len() as% i32);
        \\}
        \\
        \\pub enum LexState {
        \\    Start,
        \\    Scan(i32),
        \\    Emit(i32),
        \\}
        \\
        \\pub fn run_fsm(steps: i32): i32 {
        \\    var acc: i32 = 0;
        \\    return ^fsm match LexState.Start {
        \\        .Start => {
        \\            continue ^fsm LexState.Scan(steps);
        \\        },
        \\        .Scan(rem) => {
        \\            if rem > 0 {
        \\                acc = acc + rem;
        \\                continue ^fsm LexState.Scan(rem - 1);
        \\            }
        \\            continue ^fsm LexState.Emit(acc);
        \\        },
        \\        .Emit(final_sum) => final_sum + 3,
        \\    };
        \\}
        \\
        \\pub fn main(): i32 {
        \\    let banner: str = comptime f"
        \\        hdr={7_i32}
        \\        ok
        \\        ";
        \\    _ = @sys_write(1, banner);
        \\
        \\    let magic_bytes: &[u8; 4] = b"CX\x2a!";
        \\    let byte_nl: u8 = b'\n';
        \\    let bytes_score: i32 = (magic_bytes.*[2] as i32) + (byte_nl as i32);
        \\
        \\    let fmt_line: str = comptime f"\n{{{0x2a_u32:08x}|hex_val={0x2a_u32}}}\n";
        \\    _ = @sys_write(1, fmt_line);
        \\    let fmt_score: i32 = fmt_line.len() as% i32;
        \\
        \\    let base_cfg = ConfigCopy { width: 10, height: 20, scale: 3 };
        \\    let next_cfg = ConfigCopy { width: 15, ..base_cfg };
        \\    let cfg_score: i32 = next_cfg.width + next_cfg.height + next_cfg.scale + base_cfg.width;
        \\
        \\    var pkt_score: i32 = 0;
        \\    {
        \\        let pkt_1 = PacketOwned {
        \\            code: 1,
        \\            guard_keep: DropBox { id: 101 },
        \\            guard_replace: DropBox { id: 202 },
        \\        };
        \\        let pkt_2 = PacketOwned {
        \\            code: 6,
        \\            guard_replace: DropBox { id: 303 },
        \\            ..own pkt_1
        \\        };
        \\        pkt_score = pkt_2.code + (pkt_2.guard_keep.id as% i32) - 100;
        \\    }
        \\
        \\    var first_v: i32 = 12;
        \\    var second_v: i32 = 35;
        \\    swap_pair(&mut first_v, &mut second_v);
        \\    let swap_score: i32 = first_v - second_v;
        \\
        \\    var ring = Ring4 { slots: [2, 4, 6, 8] };
        \\    let prev_ring_slot: i32 = ring[1];
        \\    ring[5] = prev_ring_slot + 10;
        \\    let sub_score: i32 = ring[1] + ring[3];
        \\
        \\    let loc_score: i32 = caller_probe();
        \\    let builder_score: i32 = build_rows(5) {
        \\        item(7);
        \\        item(8);
        \\    };
        \\    let fsm_score: i32 = run_fsm(4);
        \\
        \\    return (banner.len() as% i32) + bytes_score + fmt_score + cfg_score + pkt_score +
        \\        swap_score + sub_score + loc_score + builder_score + fsm_score - 200;
        \\}
    ;

    var report = try expectFourTierParity(allocator, io, dr22_showcase_src);
    defer report.deinit(allocator);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    try std.testing.expectEqualStrings(
        "hdr=7\nok\n{0000002a|hex_val=42}\n",
        report.outcomes[0].stdout_bytes,
    );
    try std.testing.expectEqual(@as(usize, 3), report.outcomes[0].drop_trace.len);
    // `8 + 52 + 23 + 48 + 7 + 23 + 22 + 13 + 40 + 13 - 200 = 49`:
    try std.testing.expectEqual(@as(i64, 49), report.outcomes[0].return_scalar_i64);

    // Verify 4-tier parity for `[u8; 6]`-backed `bit_field`, `[i32; 3]` `~x`, single-eval rvalue `..make_cfg()`,
    // partial-move + `..base` spread, generic `type` alias defaults, and `/` vs. `*` `@overload` zones:
    const byte_bf_and_spread_src =
        \\pub bit_field MacAddr: [u8; 6] {
        \\    pub oui: u32[24],
        \\    pub nibble: u8[4],
        \\    pub nic: u32[20],
        \\}
        \\
        \\pub struct CopyTriple {
        \\    pub width: i32,
        \\    pub height: i32,
        \\    pub scale: i32,
        \\}
        \\
        \\pub struct GuardId {
        \\    pub id: i32,
        \\}
        \\
        \\impl GuardId {
        \\    pub fn drop(&mut self) {
        \\        @drop_trace(self.id as i64);
        \\    }
        \\}
        \\
        \\pub struct MixedPkt {
        \\    pub code: i32,
        \\    pub guard: GuardId,
        \\}
        \\
        \\pub type Pair[A, B = A] = (A, B);
        \\
        \\@overload
        \\pub fn zone_pick(val: i32, /): i32 {
        \\    return val + 2;
        \\}
        \\
        \\@overload
        \\pub fn zone_pick(*, val: i32): i32 {
        \\    return val + 10;
        \\}
        \\
        \\pub fn make_triple(calls: &mut i32): CopyTriple {
        \\    calls.* += 1;
        \\    return CopyTriple { width: 1, height: 7, scale: 3 };
        \\}
        \\
        \\pub fn main(): i32 {
        \\    var mac = MacAddr { oui: 0x010203_u32, nibble: 0x0a_u8, nic: 0xbcdef_u32 };
        \\    mac.nibble = 0x05_u8;
        \\    let inv_mac = ~mac;
        \\    let raw_inv: [u8; 6] = inv_mac as [u8; 6];
        \\    let bf_score: i32 = (mac.oui == 0x010203_u32) as i32 +
        \\        (mac.nibble as i32) +
        \\        ((mac.nic & 0x0f_u32) as% i32) +
        \\        ((raw_inv[0] == 0xfc_u8) as i32);
        \\
        \\    let arr3: [i32; 3] = [1, -2, 3];
        \\    let inv_arr3 = ~arr3;
        \\    let arr_score: i32 = inv_arr3[0] + inv_arr3[1] + inv_arr3[2];
        \\
        \\    var eval_calls: i32 = 0;
        \\    let rval_spread = CopyTriple { width: 9, ..make_triple(&mut eval_calls) };
        \\    let spread_score: i32 = rval_spread.width + rval_spread.height + rval_spread.scale + (eval_calls * 10);
        \\
        \\    var pkt_score: i32 = 0;
        \\    {
        \\        let p1 = MixedPkt { code: 11, guard: GuardId { id: 77 } };
        \\        let p2 = MixedPkt { guard: own p1.guard, ..p1 };
        \\        pkt_score = p2.code + p2.guard.id - 70;
        \\    }
        \\
        \\    let dup_pair: Pair[i32] = (4, 6);
        \\    let zone_score: i32 = dup_pair.0 + dup_pair.1 + zone_pick(3) + zone_pick(val: 4);
        \\    return bf_score + arr_score + spread_score + pkt_score + zone_score;
        \\}
    ;
    var bf_report = try expectFourTierParity(allocator, io, byte_bf_and_spread_src);
    defer bf_report.deinit(allocator);
    try std.testing.expect(!bf_report.outcomes[0].has_trapped);
    try std.testing.expectEqual(@as(usize, 1), bf_report.outcomes[0].drop_trace.len);
    // `bf_score = 1 + 5 + 15 + 1 = 22`; `arr_score = -2 + 1 + -4 = -5`; `spread_score = 9 + 7 + 3 + 10 = 29`;
    // `pkt_score = 11 + 77 - 70 = 18`; `zone_score = 4 + 6 + 5 + 14 = 29` -> `22 - 5 + 29 + 18 + 29 = 93`:
    try std.testing.expectEqual(@as(i64, 93), bf_report.outcomes[0].return_scalar_i64);
}

test "test_dr24_four_tier_parity_repr_inline_fmt_strings_and_inline_if" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const dr24_oracle_src =
        \\/# Phase 11.1b (`DR-24`) 4-Tier Differential Parity Showcase
        \\pub trait Drop {
        \\    fn drop(&mut self);
        \\}
        \\
        \\pub struct TraceGuard {
        \\    pub id: i64,
        \\}
        \\
        \\impl Drop for TraceGuard {
        \\    pub fn drop(&mut self) {
        \\        @drop_trace(self.id);
        \\    }
        \\}
        \\
        \\/| Single-field transparent wrapper preserving non-null reference niche and scalar ABI.
        \\@repr(transparent)
        \\pub struct RefWrap {
        \\    pub inner_ref: &i32,
        \\    pub unit_tag: (),
        \\}
        \\
        \\/| Packed-cap-2 + 16-byte aligned + zero-padded wire header (`size = 16`, `align = 16`).
        \\@repr(C, packed: 2, align: 16, zero_pad: true)
        \\pub struct WireHdr16 {
        \\    pub head: u8,
        \\    pub seq: u32,
        \\    pub flags: u16,
        \\}
        \\
        \\@inline(always)
        \\pub fn fast_add(lhs_val: i32, rhs_val: i32): i32 {
        \\    return lhs_val + rhs_val;
        \\}
        \\
        \\@inline(never)
        \\pub fn eval_inline_if(seed: i32, maybe_wrap: RefWrap?): i32 {
        \\    let _guard = TraceGuard { id: 401 };
        \\    return if (scaled := seed * 3) > 6 and maybe_wrap is .Some(wrap_val) => fast_add(scaled, wrap_val.inner_ref.*) else -1;
        \\}
        \\
        \\pub fn main(): i32 {
        \\    let target_num: i32 = 11;
        \\    let some_wrap: RefWrap? = .Some(RefWrap { inner_ref: &target_num, unit_tag: () });
        \\    let none_wrap: RefWrap? = .None;
        \\    let hit_score = eval_inline_if(4, some_wrap);
        \\    let miss_score = eval_inline_if(1, none_wrap);
        \\
        \\    let hdr = WireHdr16 { head: 5, seq: 0x0102_0304, flags: 9 };
        \\    let raw_b: &[u8] = hdr.as_bytes();
        \\    var pad_or: u8 = raw_b[1];
        \\    var idx: usize = 8;
        \\    while idx < 16 {
        \\        pad_or = pad_or | raw_b[idx];
        \\        idx += 1;
        \\    }
        \\    if pad_or != 0 or @size_of[RefWrap?]() != @size_of[&i32]() or @size_of[WireHdr16]() != 16 {
        \\        @trap();
        \\    }
        \\
        \\    let plain_json: str = "{\"ok\":true}";
        \\    let fmt_line: str = comptime f"hdr={5_u8}:{9_u16}\n";
        \\    let fmt_guarded: str = comptime f#"q="{11_i32}"\n"#;
        \\    let multi_plain: str = "
        \\        alpha {lit}
        \\        beta
        \\        ";
        \\    _ = @sys_write(1, plain_json);
        \\    _ = @sys_write(1, "\n");
        \\    _ = @sys_write(1, fmt_line);
        \\    _ = @sys_write(1, fmt_guarded);
        \\    _ = @sys_write(1, multi_plain);
        \\    _ = @sys_write(1, "\n");
        \\
        \\    let tier_label = if hit_score > 20 => 10 else if hit_score > 10 => 5 else 0;
        \\    return hit_score + miss_score + tier_label + (hdr.head as i32) + (multi_plain.len() as% i32);
        \\}
    ;

    var report = try expectFourTierParity(allocator, io, dr24_oracle_src);
    defer report.deinit(allocator);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    try std.testing.expectEqualStrings(
        "{\"ok\":true}\nhdr=5:9\nq=\"11\"\nalpha {lit}\nbeta\n",
        report.outcomes[0].stdout_bytes,
    );
    try std.testing.expectEqualSlices(i64, &[_]i64{ 401, 401 }, report.outcomes[0].drop_trace);
    // `hit_score = 23`, `miss_score = -1`, `tier_label = 10`, `hdr.head = 5`, `multi_plain.len() = 16` -> `53`:
    try std.testing.expectEqual(@as(i64, 53), report.outcomes[0].return_scalar_i64);
}

test "test_diff_oracle_phase114b_four_tier_modal_casts_dyn_rodata_reflection_slices_and_sw035" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    var report = try expectFourTierParityWithStdlib(allocator, io, PHASE114B_ORACLE_SRC, &.{});
    defer report.deinit(allocator);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    // `502` (`OwnPtr[dyn …].free()`), `501` (`w1` scope exit), then `SW-035` reverse-LIFO `602`, `601` before `699`:
    try std.testing.expectEqualSlices(
        i64,
        &[_]i64{ 502, 501, 602, 601, 699 },
        report.outcomes[0].drop_trace,
    );
    // `11 + 13 + 17 + 19 + 36 + 16 + 26 + 40 + 35 + 8 - 200 = 21`:
    try std.testing.expectEqual(@as(i64, 21), report.outcomes[0].return_scalar_i64);
}

test "test_diff_oracle_phase114b_generic_reified_type_variant_fields_and_attr_monomorphization" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const generic_enum_reflect_src =
        \\@attribute_schema
        \\pub struct WireAttr {
        \\    pub weight: i32 = 1,
        \\    pub alias: str? = .None,
        \\}
        \\
        \\@derive(Copy, Equatable)
        \\pub enum Packet[P: Copy] {
        \\    Idle,
        \\    Single(P),
        \\    Pair(i32, i32),
        \\    Named {
        \\        @WireAttr(weight: 10, alias: "hdr")
        \\        pub head: i32,
        \\        pub tail: P = @default_init[P](),
        \\    },
        \\}
        \\
        \\trait ScoreLeaf {
        \\    fn leaf_score(&self): i32;
        \\    fn synth_leaf(seed: i32): Self;
        \\}
        \\
        \\impl ScoreLeaf for i32 {
        \\    fn leaf_score(&self): i32 => self.*;
        \\    fn synth_leaf(seed: i32): i32 => seed + 1;
        \\}
        \\
        \\impl ScoreLeaf for i64 {
        \\    fn leaf_score(&self): i32 => self.* as% i32;
        \\    fn synth_leaf(seed: i32): i64 => (seed as i64) * 2;
        \\}
        \\
        \\fn score_any[V: ScoreLeaf](val: &V): i32 {
        \\    return val.leaf_score();
        \\}
        \\
        \\fn make_any[V: ScoreLeaf](seed: i32): V {
        \\    return ScoreLeaf.synth_leaf(seed);
        \\}
        \\
        \\fn reflect_score_enum[E](val: &E): i32 {
        \\    let active_tag: u32 = @variant_tag(val);
        \\    var total: i32 = 0;
        \\    comptime for var_info in @type_info[E]().as_enum().variants {
        \\        if active_tag == var_info.index {
        \\            comptime if var_info.fields.len() == 0 {
        \\                total += 5;
        \\            } else {
        \\                comptime for field_info in var_info.fields {
        \\                    type FieldTy = @Type(field_info.ty_id);
        \\                    const MULT: i32 = comptime match field_info.get_attr[WireAttr]() {
        \\                        .Some(attr) => attr.weight,
        \\                        .None => 1,
        \\                    };
        \\                    const HAS_DEF_BONUS: i32 = comptime if field_info.has_default => 3 else 0;
        \\                    if @variant_field[var_info.index, field_info.index](val) is .Some(f_ref) {
        \\                        total += score_any[FieldTy](f_ref) * MULT + HAS_DEF_BONUS;
        \\                    }
        \\                }
        \\            }
        \\        }
        \\    }
        \\    return total;
        \\}
        \\
        \\fn reflect_build_enum[E: Copy](target_ord: u32, seed: i32): E? {
        \\    comptime for var_info in @type_info[E]().as_enum().variants {
        \\        if target_ord == var_info.index {
        \\            comptime if var_info.fields.len() == 0 {
        \\                return .Some(@variant_init[E, var_info.index]());
        \\            } else if var_info.fields.len() == 1 {
        \\                let f0 = make_any[@Type(var_info.fields[0].ty_id)](seed);
        \\                return .Some(@variant_init[E, var_info.index](own f0));
        \\            } else if var_info.fields.len() == 2 {
        \\                type F0 = @Type(var_info.fields[0].ty_id);
        \\                type F1 = @Type(var_info.fields[1].ty_id);
        \\                let tup: (F0, F1) = (make_any[F0](seed), make_any[F1](seed + 10));
        \\                return .Some(@variant_init[E, var_info.index](own tup));
        \\            }
        \\        }
        \\    }
        \\    return .None;
        \\}
        \\
        \\pub fn main(): i32 {
        \\    let p0 = reflect_build_enum[Packet[i64]](0, 0) orelse return -1;
        \\    let p1 = reflect_build_enum[Packet[i64]](1, 6) orelse return -2;
        \\    let p2 = reflect_build_enum[Packet[i64]](2, 3) orelse return -3;
        \\    let p3 = reflect_build_enum[Packet[i64]](3, 4) orelse return -4;
        \\    return reflect_score_enum(&p0) +
        \\        reflect_score_enum(&p1) +
        \\        reflect_score_enum(&p2) +
        \\        reflect_score_enum(&p3);
        \\}
    ;

    var report = try expectFourTierParity(allocator, io, generic_enum_reflect_src);
    defer report.deinit(allocator);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    // p0 (`Idle`): 5
    // p1 (`Single(12_i64)`): 12
    // p2 (`Pair(4, 14)`): 4 + 14 = 18
    // p3 (`Named { head: 5, tail: 28_i64 }`): (5 * 10 + 0) + (28 * 1 + 3) = 81
    // Total = 5 + 12 + 18 + 81 = 116:
    try std.testing.expectEqual(@as(i64, 116), report.outcomes[0].return_scalar_i64);
}

test "test_cli_phase114b_test_diff_backends_driver" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const cli_src = PHASE114B_ORACLE_SRC ++
        "\ntest \"phase114b_cli_diff_backends_showcase\" {\n" ++
        "    if main() != 21 {\n" ++
        "        @trap();\n" ++
        "    }\n" ++
        "}\n";
    const tmp_cx_path = ".zig-cache/phase114b_diff_backends_case.cx";
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = tmp_cx_path, .data = cli_src });
    defer std.Io.Dir.cwd().deleteFile(io, tmp_cx_path) catch {};

    var stdout_buf: [8192]u8 = undefined;
    const stderr_buf = try allocator.alloc(u8, 256 * 1024);
    defer allocator.free(stderr_buf);
    var out_w = std.Io.Writer.fixed(&stdout_buf);
    var err_w = std.Io.Writer.fixed(stderr_buf);
    const cli_code = try router.runCli(
        allocator,
        io,
        null,
        &.{ "--color=never", "test", "--diff-backends", tmp_cx_path },
        &out_w,
        &err_w,
    );
    if (cli_code != 0) {
        std.debug.print(
            "phase114b test --diff-backends stdout:\n{s}\nstderr:\n{s}\n",
            .{ out_w.buffered(), err_w.buffered() },
        );
    }
    try std.testing.expectEqual(@as(u8, 0), cli_code);
}

test "test_diff_oracle_phase114b_generic_subscript_while_in_comptime_for_and_default_generics" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const regression_src =
        \\use cx/meta.EnumInfo;
        \\
        \\pub struct DefaultTag { pub id: i32 }
        \\pub struct Table[K, V, H = DefaultTag] {
        \\    pub key: K,
        \\    pub val: V,
        \\    pub tag_v: i32,
        \\}
        \\impl[K, V] Table[K, V, DefaultTag] {
        \\    pub fn empty(key_in: own K, val_in: own V): Table[K, V] => Table[K, V, DefaultTag] {
        \\        key: own key_in,
        \\        val: own val_in,
        \\        tag_v: 1,
        \\    };
        \\}
        \\impl[K, V, H] Table[K, V, H] {
        \\    pub fn seeded(key_in: own K, val_in: own V, tag_v: i32): Table[K, V, H] => Table[K, V, H] {
        \\        key: own key_in,
        \\        val: own val_in,
        \\        tag_v,
        \\    };
        \\    pub fn view_val(&self): &V => &self.val;
        \\    pub subscript(idx: usize, /): V {
        \\        & {
        \\            let borrowed: &V = self.view_val();
        \\            if idx > 0_usize {
        \\                @trap();
        \\            }
        \\            yield borrowed.*;
        \\        }
        \\    }
        \\}
        \\
        \\pub enum ExtEvent {
        \\    Idle,
        \\    Triple(i32, i32, i32),
        \\}
        \\
        \\fn make_ten[X](): X => @default_init[X]();
        \\
        \\fn probe_enum_while[E](target_ord: u32): i32 {
        \\    const EN: EnumInfo = @type_info[E]().as_enum();
        \\    var total: i32 = 0;
        \\    comptime for vinfo in EN.variants {
        \\        const IS_UNIT: bool = vinfo.kind == .Unit;
        \\        if IS_UNIT {
        \\            total += 5;
        \\        } else {
        \\            comptime for fld in vinfo.fields {
        \\                var slot_opt: @Type(fld.ty_id)? = .None;
        \\                var iter_n: usize = 0;
        \\                while iter_n < 1_usize {
        \\                    slot_opt = .Some(make_ten[@Type(fld.ty_id)]());
        \\                    iter_n += 1_usize;
        \\                }
        \\                if slot_opt is .Some(_) and vinfo.index == target_ord {
        \\                    total += 10;
        \\                }
        \\            }
        \\        }
        \\    }
        \\    return total;
        \\}
        \\
        \\fn choose_table[K, V, H](use_seeded: bool, key_in: own K, val_in: own V): Table[K, V, H] {
        \\    return if use_seeded => Table[K, V, H].seeded(own key_in, own val_in, 7)
        \\        else Table[K, V, H].seeded(own key_in, own val_in, 3);
        \\}
        \\
        \\pub fn main(): i32 {
        \\    let tbl_a = Table[i32, i32].empty(10, 42);
        \\    let tbl_b = choose_table[i32, i32, DefaultTag](true, 10, 50);
        \\    let chosen = if tbl_b.tag_v == 7 => tbl_a else tbl_b;
        \\    let ev = ExtEvent.Triple(1, 2, 3);
        \\    let ev_sum = match ev {
        \\        .Idle => 0,
        \\        .Triple(first_v, second_v, third_v) => first_v + second_v + third_v,
        \\    };
        \\    return chosen[0] + ev_sum + probe_enum_while[ExtEvent](1);
        \\}
    ;

    var report = try expectFourTierParity(allocator, io, regression_src);
    defer report.deinit(allocator);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    // `chosen[0]` (42) + `ev_sum` (6) + `probe_enum_while` (5 + 3 * 10 = 35) == 83:
    try std.testing.expectEqual(@as(i64, 83), report.outcomes[0].return_scalar_i64);
}

test "test_diff_oracle_phase114b_red_team_ownptr_dyn_autodrop_cross_mod_bitfields_enum_default_and_fmt_walrus" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const svc_mod_src =
        \\/# Cross-Module Dynamic Trait with `[Self: Copy]` Method & User `OwnPtr` Struct
        \\pub struct OwnPtr {
        \\    pub badge: i32,
        \\}
        \\
        \\impl OwnPtr {
        \\    pub fn read_badge(&self): i32 => self.badge;
        \\}
        \\
        \\pub trait Service {
        \\    fn step(&mut self, delta: i32): i32;
        \\    fn copy_tag[Self: Copy](&self): i32 => 999;
        \\    fn current(&self): i32;
        \\}
    ;

    const red_team_main_src =
        \\/# Phase 11.4b Red-Team 4-Tier Soundness Regression Suite
        \\use cx/mem.{OwnPtr, disable_alloc_telemetry, enable_alloc_telemetry, snapshot_alloc_telemetry};
        \\use cx/str.format_into;
        \\use ./svc.OwnPtr as UserOwnPtr;
        \\use ./svc.Service;
        \\
        \\pub struct TraceLeaf {
        \\    pub id: i64,
        \\}
        \\impl AutoDrop for TraceLeaf {
        \\    pub fn drop(&mut self) {
        \\        @drop_trace(self.id);
        \\    }
        \\}
        \\
        \\pub trait Worker {
        \\    fn compute(&self): i32;
        \\}
        \\
        \\pub struct AutoOnlyWorker {
        \\    pub label: String,
        \\    pub bytes: Vec[u8],
        \\    pub leaf: TraceLeaf,
        \\}
        \\impl Worker for AutoOnlyWorker {
        \\    pub fn compute(&self): i32 {
        \\        return (self.label.len() as% i32) + (self.bytes.len() as% i32);
        \\    }
        \\}
        \\
        \\pub struct CustomAndAutoWorker {
        \\    pub label: String,
        \\    pub bytes: Vec[u8],
        \\    pub first_leaf: TraceLeaf,
        \\    pub second_leaf: TraceLeaf,
        \\}
        \\impl AutoDrop for CustomAndAutoWorker {
        \\    pub fn drop(&mut self) {
        \\        @drop_trace(810);
        \\    }
        \\}
        \\impl Worker for CustomAndAutoWorker {
        \\    pub fn compute(&self): i32 {
        \\        return (self.label.len() as% i32) + (self.bytes[0] as i32);
        \\    }
        \\}
        \\
        \\pub struct LiveService {
        \\    pub total: i32,
        \\    pub guard: TraceLeaf,
        \\}
        \\impl Service for LiveService {
        \\    pub fn step(&mut self, delta: i32): i32 {
        \\        self.total += delta;
        \\        return self.total;
        \\    }
        \\    pub fn current(&self): i32 => self.total;
        \\}
        \\
        \\pub bit_field Wide127: u128 {
        \\    pub payload: u128[127],
        \\    pub top_flag: bool,
        \\}
        \\
        \\pub bit_field PaddedWire4: [u8; 4] {
        \\    pub lo: u8,
        \\    _: 8 = 0xAA,
        \\    pub hi: u8,
        \\    _: 8 = 0x55,
        \\}
        \\
        \\pub const CONST_WIRE4: PaddedWire4 = PaddedWire4 { lo: 0x12_u8, hi: 0x34_u8 };
        \\
        \\pub enum TupleZeroEnum {
        \\    First(i32, bool),
        \\    Second,
        \\}
        \\
        \\pub enum StructZeroEnum {
        \\    Active {
        \\        pub count: i32,
        \\        pub magic: i32 = 19,
        \\    },
        \\    Idle,
        \\}
        \\
        \\pub fn make_default_val[T](): T => @default_init[T]();
        \\
        \\@inline(never)
        \\pub fn run_worker_free_suite(): i32 {
        \\    var vec_a = Vec[u8].with_capacity(8_usize);
        \\    vec_a.push(3_u8);
        \\    vec_a.push(5_u8);
        \\    let auto_own = OwnPtr[AutoOnlyWorker].new(AutoOnlyWorker {
        \\        label: String.from_str("heap_allocated_auto_worker_0123456789"),
        \\        bytes: own vec_a,
        \\        leaf: TraceLeaf { id: 801 },
        \\    });
        \\    let dyn_auto: OwnPtr[dyn Worker] = own auto_own;
        \\    let score_a: i32 = dyn_auto.compute();
        \\    dyn_auto.free();
        \\
        \\    var vec_b = Vec[u8].with_capacity(8_usize);
        \\    vec_b.push(9_u8);
        \\    let custom_own = OwnPtr[CustomAndAutoWorker].new(CustomAndAutoWorker {
        \\        label: String.from_str("heap_allocated_custom_worker_01234567"),
        \\        bytes: own vec_b,
        \\        first_leaf: TraceLeaf { id: 811 },
        \\        second_leaf: TraceLeaf { id: 812 },
        \\    });
        \\    let dyn_custom: OwnPtr[dyn Worker] = own custom_own;
        \\    let score_b: i32 = dyn_custom.compute();
        \\    dyn_custom.free();
        \\    return score_a + score_b;
        \\}
        \\
        \\@inline(never)
        \\pub fn make_heap_string(suffix: str): String {
        \\    var out = String.from_str("heap_walrus_fmt_payload_");
        \\    out.push_str(suffix);
        \\    return out;
        \\}
        \\
        \\@inline(never)
        \\pub fn render_fmt_len(buf: &mut [u8], args: FmtArgs): i32 {
        \\    @drop_trace(950);
        \\    return match format_into(buf, args) {
        \\        .Ok(written_str) => written_str.len() as% i32,
        \\        .Err(_) => -1,
        \\    };
        \\}
        \\
        \\pub fn main(): i32 {
        \\    enable_alloc_telemetry();
        \\
        \\    // [1] `OwnPtr[dyn Worker].free()` with `AutoDrop` fields and custom `fn drop` + `AutoDrop`:
        \\    let worker_score: i32 = run_worker_free_suite();
        \\
        \\    // [2] Cross-module `Service` (`[Self: Copy]` opted-out method) + user-defined `OwnPtr`:
        \\    let user_ptr = UserOwnPtr { badge: 4 };
        \\    var svc_score: i32 = user_ptr.read_badge();
        \\    {
        \\        var live_svc = LiveService {
        \\            total: 10,
        \\            guard: TraceLeaf { id: 820 },
        \\        };
        \\        let svc_mut: &mut dyn Service = &mut live_svc;
        \\        let after_step: i32 = svc_mut.step(6);
        \\        let svc_ref: &dyn Service = &live_svc;
        \\        svc_score += after_step + svc_ref.current();
        \\    }
        \\
        \\    // [3] `u128[127]` `bit_field` read/write & `[u8; 4]` `_: 8 = 0xAA` wire template:
        \\    let target_127: u128 = (1_u128 << 126) | 25_u128;
        \\    var wide_bf = Wide127 { payload: target_127, top_flag: true };
        \\    let wide_ok: bool = wide_bf.payload == target_127 and wide_bf.top_flag;
        \\    wide_bf.payload = (1_u128 << 126) | 9_u128;
        \\    let wide_score: i32 = if wide_ok and (wide_bf.payload & 0xFF_u128) == 9_u128 => 17 else 0;
        \\
        \\    let rt_wire = PaddedWire4 { lo: 0x12_u8, hi: 0x34_u8 };
        \\    let rt_bytes = rt_wire as [u8; 4];
        \\    let ct_bytes = CONST_WIRE4 as [u8; 4];
        \\    let wire_score: i32 = if rt_bytes[0] == 0x12_u8 and
        \\        rt_bytes[1] == 0xAA_u8 and
        \\        rt_bytes[2] == 0x34_u8 and
        \\        rt_bytes[3] == 0x55_u8 and
        \\        ct_bytes == rt_bytes
        \\    {
        \\        23
        \\    } else {
        \\        0
        \\    };
        \\    let bf_score: i32 = wide_score + wire_score;
        \\
        \\    // [4] `@default_init` on `enum` types whose variant `0` carries tuple or struct payloads:
        \\    let def_tup: TupleZeroEnum = make_default_val[TupleZeroEnum]();
        \\    let tup_enum_score: i32 = match def_tup {
        \\        .First(num_val, flag_val) => if num_val == 0 and not flag_val => 11 else 0,
        \\        .Second => 0,
        \\    };
        \\    let def_st: StructZeroEnum = @default_init[StructZeroEnum]();
        \\    let st_enum_score: i32 = match def_st {
        \\        .Active { count, magic } => if count == 0 => magic else 0,
        \\        .Idle => 0,
        \\    };
        \\    let enum_default_score: i32 = tup_enum_score + st_enum_score;
        \\
        \\    // [5] `SW-035` `FmtArgs` `f"{prefix} {(msg := make_heap_string(…))}"` lifetime & cleanup:
        \\    let prefix = "hdr";
        \\    var fmt_score = 0_i32;
        \\    {
        \\        let built_str = String.fmt(f"{prefix} {(msg_a := make_heap_string("alpha"))}:{msg_a.len()}");
        \\        var stack_buf = [0_u8; 128];
        \\        let custom_len: i32 = render_fmt_len(
        \\            (&mut stack_buf)[0..128],
        \\            f"{prefix} {(msg_b := make_heap_string("beta"))}:{msg_b.len()}",
        \\        );
        \\        var saved_len = 0_i32;
        \\        {
        \\            let saved_args: FmtArgs = f"{prefix} {(msg_c := make_heap_string("gamma"))}:{msg_c.len()}";
        \\            saved_len = render_fmt_len((&mut stack_buf)[0..128], saved_args);
        \\        }
        \\        fmt_score = (built_str.len() as% i32) + custom_len + saved_len;
        \\    }
        \\
        \\    let stats = snapshot_alloc_telemetry();
        \\    disable_alloc_telemetry();
        \\    if stats.cumulative_allocs < 10_u64 or
        \\        stats.live_system_blocks != 0_u64 or
        \\        stats.live_arena_slabs != 0_u64 or
        \\        stats.live_bytes != 0_u64
        \\    {
        \\        @trap();
        \\    }
        \\
        \\    return worker_score + svc_score + bf_score + enum_default_score + fmt_score - 200;
        \\}
    ;

    var report = try expectFourTierParityWithStdlib(
        allocator,
        io,
        red_team_main_src,
        &[_]ExtraVirtualModule{.{ .path = "src/svc.cx", .source = svc_mod_src }},
    );
    defer report.deinit(allocator);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    // `801` (`AutoOnlyWorker.leaf`), `810` (`CustomAndAutoWorker.drop`), `812` + `811` (reverse fields),
    // `820` (`LiveService.guard`), and `950`, `950` (`render_fmt_len` calls):
    try std.testing.expectEqualSlices(
        i64,
        &[_]i64{ 801, 810, 812, 811, 820, 950, 950 },
        report.outcomes[0].drop_trace,
    );
    // `85 + 36 + 40 + 30 + 107 - 200 = 98`:
    try std.testing.expectEqual(@as(i64, 98), report.outcomes[0].return_scalar_i64);
}

test "test_diff_oracle_phase114b_slice_get_range_and_get_range_mut_four_tier_regression" {
    const allocator = std.testing.allocator;
    const get_range_src =
        \\@no_alloc @no_panic
        \\pub fn main(): i32 {
        \\    var buf: [u8; 6] = [b'C', b'X', 10, 20, 30, 40];
        \\    {
        \\        let mut_view: &mut [u8] = (&mut buf)[0..6];
        \\        if mut_view.get_range_mut(2, 5) is .Some(sub_mut) {
        \\            if sub_mut.get_mut(0) is .Some(b0) { b0.* +%= 5_u8; }
        \\            if sub_mut.get_mut(2) is .Some(b2) { b2.* +%= 7_u8; }
        \\        }
        \\    }
        \\    let ro_view: &[u8] = buf[0..6];
        \\    let head_ok: bool = if ro_view.get_range(0, 2) is .Some(head) => head == b"CX" else false;
        \\    let mid_sum: i32 = if ro_view.get_range(2, 5) is .Some(mid) {
        \\        let m0 = (mid.get_copy(0) orelse 0_u8) as i32;
        \\        let m1 = (mid.get_copy(1) orelse 0_u8) as i32;
        \\        let m2 = (mid.get_copy(2) orelse 0_u8) as i32;
        \\        (mid.len() as% i32) *% 10 +% m0 +% m1 +% m2
        \\    } else {
        \\        0
        \\    };
        \\    let empty_end_ok: bool = if ro_view.get_range(6, 6) is .Some(empty_tail) =>
        \\        empty_tail.is_empty()
        \\    else false;
        \\    let inverted_none: bool = ro_view.get_range(4, 2) is .None;
        \\    let oob_none: bool = ro_view.get_range(2, 7) is .None;
        \\    let max_none: bool = ro_view.get_range(usize.MAX, usize.MAX) is .None;
        \\    let arr_direct_ok: bool = if buf.get_range(0, 2) is .Some(arr_sub) =>
        \\        arr_sub == b"CX"
        \\    else false;
        \\    if head_ok and empty_end_ok and inverted_none and oob_none and max_none and arr_direct_ok {
        \\        return mid_sum;
        \\    }
        \\    return -1;
        \\}
    ;

    var report = try corex.runFourTierDiffOracle(allocator, get_range_src, .{ .io = std.testing.io });
    defer report.deinit(allocator);
    try std.testing.expect(report.is_all_matching);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    // `mid = [15, 20, 37]` -> `3 * 10 + 15 + 20 + 37 = 102`:
    try std.testing.expectEqual(@as(i64, 102), report.outcomes[0].return_scalar_i64);
}

test "test_diff_oracle_phase114b_audit_ptr_eq_dyn_fmt_packed_replace_and_unsuffixed_modal_casts" {
    const allocator = std.testing.allocator;
    const audit_src =
        \\trait ScoreView {
        \\    fn read_score(&self): i32;
        \\}
        \\
        \\struct UnitTagA;
        \\struct UnitTagB;
        \\
        \\impl ScoreView for UnitTagA {
        \\    fn read_score(&self): i32 => 10;
        \\}
        \\
        \\impl ScoreView for UnitTagB {
        \\    fn read_score(&self): i32 => 20;
        \\}
        \\
        \\@repr(C, packed: true)
        \\struct PackedSlot {
        \\    head_word: u32,
        \\    maybe_num: u8?,
        \\}
        \\
        \\pub fn main(): i32 {
        \\    // [1] `@ptr_eq` fat-slice length & empty-slice identity parity (`CG-01`):
        \\    let bytes: [u8; 4] = [1, 2, 3, 4];
        \\    let slice_short: &[u8] = bytes[0..1];
        \\    let slice_long: &[u8] = bytes[0..2];
        \\    let empty_a: &[u8] = bytes[0..0];
        \\    let empty_b: &[u8] = bytes[2..2];
        \\    if @ptr_eq(slice_short, slice_long) { return -10; }
        \\    if not @ptr_eq(empty_a, empty_b) { return -11; }
        \\
        \\    // [2] `&dyn Trait` vtable `@ptr_eq` & `f"{d:p}"` C99/LLVM parity (`CG-01`, `CG-02`):
        \\    let tag_a = UnitTagA;
        \\    let tag_b = UnitTagB;
        \\    let dyn_a1: &dyn ScoreView = &tag_a;
        \\    let dyn_a2: &dyn ScoreView = &tag_a;
        \\    let dyn_b: &dyn ScoreView = &tag_b;
        \\    if not @ptr_eq(dyn_a1, dyn_a2) { return -12; }
        \\    if @ptr_eq(dyn_a1, dyn_b) { return -13; }
        \\    let dyn_ptr_args: FmtArgs = f"{dyn_a1:p}";
        \\    _ = dyn_ptr_args;
        \\
        \\    // [3] `@repr(C, packed: true)` field `take()` / `replace()` without unaligned C99 UB (`CG-05`):
        \\    var packed_val = PackedSlot { head_word: 7_u32, maybe_num: .Some(33_u8) };
        \\    let prev_taken = packed_val.maybe_num.take() orelse 0_u8;
        \\    let prev_none = packed_val.maybe_num.replace(44_u8);
        \\    let final_taken = packed_val.maybe_num.take() orelse 0_u8;
        \\    if prev_none is .Some(_) { return -15; }
        \\
        \\    // [4] Unsuffixed >32-bit literals in `as|` / `as?` & lossless non-int `as?` (`IR-01`, `F-03`):
        \\    let sat_wide: u32 = 3_000_000_000 as| u32;
        \\    let chk_over: u32? = 5_000_000_000 as? u32;
        \\    if sat_wide != 3_000_000_000_u32 or chk_over is .Some(_) { return -16; }
        \\
        \\    return (prev_taken as i32) + (final_taken as i32) + dyn_a1.read_score() + dyn_b.read_score();
        \\}
    ;

    var diag_sink = corex.DiagnosticSink.init(allocator);
    defer diag_sink.deinit();
    var report = corex.runFourTierDiffOracle(
        allocator,
        audit_src,
        .{ .io = std.testing.io, .diagnostic_sink = &diag_sink },
    ) catch |err| {
        for (diag_sink.asSlice()) |diag_item| {
            std.debug.print(
                "[diff_oracle_audit] [{s}] {s}\n",
                .{ diag_item.code.asCodeStr(), diag_item.message },
            );
        }
        return err;
    };
    defer report.deinit(allocator);
    try std.testing.expect(report.is_all_matching);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    // `33 + 44 + 10 + 20 = 107`:
    try std.testing.expectEqual(@as(i64, 107), report.outcomes[0].return_scalar_i64);
}
