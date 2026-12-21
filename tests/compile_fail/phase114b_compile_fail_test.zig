//! Phase 11.4b (`DR-31` & `DR-26`) Negative Compile-Fail Verification Suite
//!
//! Exercises every `Phase 11.4b` compiler error diagnostic (`E0255`–`E0259`, `E0444`–`E0455`,
//! and `E0523`) across parser, symbol-resolution, type-checking, and `comptime` reflection
//! rejection boundaries, paired with adjacent positive `.cx` controls asserting `0` errors
//! and `0` warnings.

const std = @import("std");
const corex = @import("corex");

const CompilerDb = corex.CompilerDb;
const DiagnosticCode = corex.DiagnosticCode;
const DiagnosticRenderer = corex.DiagnosticRenderer;
const FileId = corex.FileId;
const PackageId = corex.PackageId;
const Severity = corex.Severity;
const StringInterner = corex.StringInterner;
const StyleConfig = corex.StyleConfig;
const TargetSpec = corex.TargetSpec;
const VfsSourceMap = corex.VfsSourceMap;

// ---------------------------------------- TYPES ----------------------------------------

/// Paired negative (`compile_fail`) and positive (`0`-diagnostic) `.cx` fixture specification.
const CompileFailCase = struct {
    /// Human-readable case label printed on test failure.
    case_name: []const u8,
    /// Exact `DiagnosticCode` error tag expected on `negative_src`.
    expected_code: DiagnosticCode,
    /// Invalid `.cx` source expected to fail compilation with `expected_code` (`Severity.err`).
    negative_src: []const u8,
    /// Optional adjacent valid `.cx` source expected to pass with `0` errors and `0` warnings.
    positive_src: ?[]const u8 = null,
};

// --------------------------------------- CONSTS ----------------------------------------

/// Minimal `.std_core` `stdlib/cx/lib.cx` barrel mounted when a test imports `cx/mem`.
const CX_LIB_STUB_SRC = "pub use ./mem;\n";

/// Minimal `.std_core` `stdlib/cx/mem.cx` defining `@linear` `OwnPtr[T]` for `ADR-31A` / `ADR-31B` checks.
const CX_MEM_STUB_SRC =
    \\@repr(C)
    \\@linear
    \\pub struct OwnPtr[T] {
    \\    ptr: *mut T,
    \\}
    \\
    \\impl[T] OwnPtr[T] {
    \\    pub fn into_inner(own self): T {
    \\        let OwnPtr { ptr } = self;
    \\        return unsafe { @ptr_read(ptr) };
    \\    }
    \\
    \\    pub fn free(own self) {
    \\        let OwnPtr { ptr } = self;
    \\        _ = ptr;
    \\    }
    \\}
    ++ "\n";

/// Exhaustive table covering `E0255`–`E0259`, `E0444`–`E0455`, `E0401`, `E0502`, and `E0523` (`46` cases).
const PHASE114B_COMPILE_FAIL_CASES = [_]CompileFailCase{
    // [1] E0255: spaced `as %` / `as |` / `as ?` and unparenthesized `x as? T?`:
    .{
        .case_name = "E0255_spaced_modal_cast_operator",
        .expected_code = .e0255_invalid_modal_cast_syntax,
        .negative_src =
        \\pub fn bad_cast(val: u32): u8 {
        \\    return val as % u8;
        \\}
        ++ "\n",
        .positive_src =
        \\pub fn ok_cast(val: u32): u8 {
        \\    return val as% u8;
        \\}
        ++ "\n",
    },
    .{
        .case_name = "E0255_unparenthesized_as_opt_into_optional_target",
        .expected_code = .e0255_invalid_modal_cast_syntax,
        .negative_src =
        \\pub fn bad_opt_cast(val: u32): u16?? {
        \\    return val as? u16?;
        \\}
        ++ "\n",
    },
    // [2] E0256: retired `+` bound separator, declaration `where`, and `Type is Pattern`:
    .{
        .case_name = "E0256_retired_plus_bound_separator",
        .expected_code = .e0256_retired_bound_or_where_syntax,
        .negative_src =
        \\pub fn is_equal_bounded[T: Copy + Equatable](lhs: T, rhs: T): bool {
        \\    return lhs == rhs;
        \\}
        ++ "\n",
        .positive_src =
        \\pub fn is_equal_bounded[T: Copy & Equatable](lhs: T, rhs: T): bool {
        \\    return lhs == rhs;
        \\}
        ++ "\n",
    },
    .{
        .case_name = "E0256_retired_refinement_type_is_pattern",
        .expected_code = .e0256_retired_bound_or_where_syntax,
        .negative_src = "pub type Port = u16 is 1..=65535;\n",
    },
    // [3] E0257: retired `#soa` and `bit_field` `| W` width syntax:
    .{
        .case_name = "E0257_retired_bit_field_pipe_width",
        .expected_code = .e0257_retired_soa_syntax,
        .negative_src =
        \\pub bit_field LegacyFlags: u8 {
        \\    pub ready: bool | 1,
        \\    pub code: u8 | 7,
        \\}
        ++ "\n",
        .positive_src =
        \\pub bit_field ModernFlags: u8 {
        \\    pub ready: bool,
        \\    pub code: u8[7],
        \\}
        ++ "\n",
    },
    // [4] E0258: retired `type Name = distinct Base;`:
    .{
        .case_name = "E0258_retired_distinct_type_decl",
        .expected_code = .e0258_retired_distinct_or_tilde_syntax,
        .negative_src = "pub type UserId = distinct u64;\n",
        .positive_src =
        \\@repr(transparent)
        \\pub struct UserId(pub u64);
        ++ "\n",
    },
    // [5] E0259: retired `subscript` `let`/`inout` and `extern` `static`:
    .{
        .case_name = "E0259_retired_extern_static_decl",
        .expected_code = .e0259_retired_subscript_or_extern_static,
        .negative_src =
        \\extern "C" {
        \\    static ERRNO_VAL: i32;
        \\}
        ++ "\n",
        .positive_src =
        \\extern "C" {
        \\    @trusted
        \\    let CONST_MAGIC: i32;
        \\    var ERRNO_VAL: i32;
        \\}
        ++ "\n",
    },
    .{
        .case_name = "E0259_retired_subscript_let_accessor",
        .expected_code = .e0259_retired_subscript_or_extern_static,
        .negative_src =
        \\pub struct Ring {
        \\    pub items: [i32; 4],
        \\}
        \\
        \\impl Ring {
        \\    pub subscript(idx: usize): i32 {
        \\        let {
        \\            yield self.items[idx % 4];
        \\        }
        \\    }
        \\}
        ++ "\n",
    },
    // [6] E0444: `@Type(…)` forbidden in declaration item signatures (`ADR-26C`):
    .{
        .case_name = "E0444_reified_type_in_fn_signature",
        .expected_code = .e0444_reified_type_in_item_signature,
        .negative_src =
        \\pub fn bad_sig(): @Type(@type_info[u32]().id) {
        \\    return 0;
        \\}
        ++ "\n",
        .positive_src =
        \\pub fn ok_body(): u32 {
        \\    let val: @Type(@type_info[u32]().id) = 7;
        \\    return val;
        \\}
        ++ "\n",
    },
    // [7] E0445: runtime `f"…"` cannot coerce to `str` (`ADR-26D`):
    .{
        .case_name = "E0445_runtime_fmt_string_to_str",
        .expected_code = .e0445_runtime_fmt_string_to_str,
        .negative_src =
        \\pub fn bad_runtime_str(port: u16): str {
        \\    let text: str = f"port={port}";
        \\    return text;
        \\}
        ++ "\n",
        .positive_src =
        \\pub comptime fn ok_ct_str(comptime port: u16): str {
        \\    return f"port={port}";
        \\}
        ++ "\n",
    },
    // [8] E0446: invalid move/mutable binding when matching `&Enum` (`ADR-26E`):
    .{
        .case_name = "E0446_move_non_copy_payload_from_shared_enum_ref",
        .expected_code = .e0446_invalid_match_ref_enum_binding,
        .negative_src =
        \\pub struct OwnedBuf {
        \\    pub len_val: usize,
        \\}
        \\
        \\impl Drop for OwnedBuf {
        \\    fn drop(&mut self) {
        \\        self.len_val = 0;
        \\    }
        \\}
        \\
        \\pub enum Entry {
        \\    Full(OwnedBuf),
        \\    Empty,
        \\}
        \\
        \\pub fn bad_move_from_ref(item: &Entry): usize {
        \\    return match item {
        \\        .Full(buf) => buf.len_val,
        \\        .Empty => 0,
        \\    };
        \\}
        ++ "\n",
        .positive_src =
        \\pub struct OwnedBuf {
        \\    pub len_val: usize,
        \\}
        \\
        \\impl Drop for OwnedBuf {
        \\    fn drop(&mut self) {
        \\        self.len_val = 0;
        \\    }
        \\}
        \\
        \\pub enum Entry {
        \\    Full(OwnedBuf),
        \\    Empty,
        \\}
        \\
        \\pub fn ok_borrow_from_ref(item: &Entry): usize {
        \\    return match item {
        \\        .Full(&buf) => buf.len_val,
        \\        .Empty => 0,
        \\    };
        \\}
        ++ "\n",
    },
    // [9] E0447: `errdefer` in infallible function (`ADR-26E`):
    .{
        .case_name = "E0447_errdefer_in_infallible_fn",
        .expected_code = .e0447_errdefer_in_infallible_fn,
        .negative_src =
        \\pub fn bad_infallible(seed: i32): i32 {
        \\    var acc = seed;
        \\    errdefer {
        \\        acc = 0;
        \\    }
        \\    return acc + 1;
        \\}
        ++ "\n",
        .positive_src =
        \\fn step(seed: i32): i32!i32 {
        \\    if seed < 0 {
        \\        return .Err(-1);
        \\    }
        \\    return .Ok(seed);
        \\}
        \\
        \\pub fn ok_fallible(seed: i32): i32!i32 {
        \\    var acc = seed;
        \\    errdefer {
        \\        acc = 0;
        \\    }
        \\    let clean = step(acc)?;
        \\    return .Ok(clean + 1);
        \\}
        ++ "\n",
    },
    // [10] E0448: invalid `MemoryOrder` on `@atomic_*` (`ADR-26F`):
    .{
        .case_name = "E0448_release_order_on_atomic_load",
        .expected_code = .e0448_invalid_memory_order,
        .negative_src =
        \\pub fn bad_order(ptr: *u32): u32 {
        \\    return unsafe { @atomic_load(ptr, .Release) };
        \\}
        ++ "\n",
        .positive_src =
        \\pub fn ok_order(ptr: *u32): u32 {
        \\    return unsafe { @atomic_load(ptr, .Acquire) };
        \\}
        ++ "\n",
    },
    // [11] E0449: `.null` contextual constructor used on non-raw-pointer (`ADR-26F`):
    .{
        .case_name = "E0449_contextual_null_on_optional_int",
        .expected_code = .e0449_invalid_contextual_null,
        .negative_src =
        \\pub fn bad_opt_null(): u32? {
        \\    let maybe: u32? = .null;
        \\    return maybe;
        \\}
        ++ "\n",
        .positive_src =
        \\pub fn ok_raw_null(): *u8 {
        \\    let ptr: *u8 = .null;
        \\    return ptr;
        \\}
        ++ "\n",
    },
    // [12] E0450: invalid vector shape on `@simd_store_unaligned` (`ADR-26F`):
    .{
        .case_name = "E0450_non_power_of_two_simd_unaligned_store",
        .expected_code = .e0450_invalid_simd_unaligned_store,
        .negative_src =
        \\pub fn bad_simd_store(dst: *mut u8, bad_vec: [u8; 3]) {
        \\    unsafe {
        \\        @simd_store_unaligned(dst, bad_vec);
        \\    }
        \\}
        ++ "\n",
        .positive_src =
        \\pub fn ok_simd_store(dst: *mut u8, vec16: [u8; 16]) {
        \\    unsafe {
        \\        @simd_store_unaligned(dst, vec16);
        \\    }
        \\}
        ++ "\n",
    },
    // [13] E0451: lossy narrowing `as` and float-to-int `as%` (`ADR-31A`):
    .{
        .case_name = "E0451_lossy_narrowing_with_plain_as",
        .expected_code = .e0451_invalid_modal_cast,
        .negative_src =
        \\pub fn bad_narrow(wide: u64): u16 {
        \\    return wide as u16;
        \\}
        ++ "\n",
        .positive_src =
        \\pub fn ok_modal(wide: u64): u16 {
        \\    return wide as| u16;
        \\}
        ++ "\n",
    },
    .{
        .case_name = "E0451_float_to_int_with_modular_as_percent",
        .expected_code = .e0451_invalid_modal_cast,
        .negative_src =
        \\pub fn bad_float_mod(val: f64): i32 {
        \\    return val as% i32;
        \\}
        ++ "\n",
    },
    // [14] E0452: pointer `as` cast and mismatched `@bit_cast` byte width (`ADR-31A`):
    .{
        .case_name = "E0452_pointer_to_usize_via_as",
        .expected_code = .e0452_invalid_ptr_or_bit_cast,
        .negative_src =
        \\pub fn bad_ptr_cast(ptr: *u8): usize {
        \\    return ptr as usize;
        \\}
        ++ "\n",
        .positive_src =
        \\pub fn ok_ptr_addr(ptr: *u8): usize {
        \\    return ptr.addr();
        \\}
        ++ "\n",
    },
    .{
        .case_name = "E0452_mismatched_bit_cast_size",
        .expected_code = .e0452_invalid_ptr_or_bit_cast,
        .negative_src =
        \\pub fn bad_bitcast(val: u32): u64 {
        \\    return @bit_cast[u64](val);
        \\}
        ++ "\n",
    },
    // [15] E0453: 1-bit signed `i8[1]` and overflowing `_: W = K` padding (`ADR-31C`):
    .{
        .case_name = "E0453_one_bit_signed_subwidth_in_bit_field",
        .expected_code = .e0453_invalid_bit_field_spec,
        .negative_src =
        \\pub bit_field BadSignedBit: u8 {
        \\    pub flag: i8[1],
        \\    _: 7 = 0,
        \\}
        ++ "\n",
        .positive_src =
        \\pub bit_field OkSignedBits: u8 {
        \\    pub delta: i8[2],
        \\    _: 6 = 0,
        \\}
        ++ "\n",
    },
    .{
        .case_name = "E0453_padding_constant_overflow_in_bit_field",
        .expected_code = .e0453_invalid_bit_field_spec,
        .negative_src =
        \\pub bit_field BadPad: u8 {
        \\    pub flag: bool,
        \\    _: 2 = 7,
        \\    _: 5 = 0,
        \\}
        ++ "\n",
    },
    // [16] E0454: retired `any Group` and bare by-value `dyn Trait` (`ADR-31B`):
    .{
        .case_name = "E0454_retired_any_type_group_parameter",
        .expected_code = .e0454_invalid_dyn_existential,
        .negative_src =
        \\pub fn bad_any_group(lhs: any Number, rhs: any Number): i64 {
        \\    return (lhs as| i64) + (rhs as| i64);
        \\}
        ++ "\n",
        .positive_src =
        \\pub fn ok_bounded_generics[A: Number, B: Number](lhs: A, rhs: B): i64 {
        \\    return (lhs as| i64) + (rhs as| i64);
        \\}
        ++ "\n",
    },
    .{
        .case_name = "E0454_bare_unindirected_dyn_trait_param",
        .expected_code = .e0454_invalid_dyn_existential,
        .negative_src =
        \\pub trait Draw {
        \\    fn draw(&self): i32;
        \\}
        \\
        \\pub fn bad_bare_dyn(item: dyn Draw): i32 {
        \\    return item.draw();
        \\}
        ++ "\n",
    },
    // [17] E0455: `&`/`&mut` borrow of `extern var` and safe read of untrusted `extern let` (`ADR-31D`):
    .{
        .case_name = "E0455_reference_borrow_of_extern_var",
        .expected_code = .e0455_invalid_extern_global_access,
        .negative_src =
        \\extern "C" {
        \\    var GLOBAL_COUNTER: i32;
        \\}
        \\
        \\pub fn bad_mut_ref(): &i32 {
        \\    return unsafe { &GLOBAL_COUNTER };
        \\}
        ++ "\n",
        .positive_src =
        \\extern "C" {
        \\    var GLOBAL_COUNTER: i32;
        \\}
        \\
        \\pub fn ok_raw_addr(): *mut i32 {
        \\    return &raw mut GLOBAL_COUNTER;
        \\}
        ++ "\n",
    },
    .{
        .case_name = "E0455_safe_read_of_untrusted_extern_let",
        .expected_code = .e0455_invalid_extern_global_access,
        .negative_src =
        \\extern "C" {
        \\    let UNTRUSTED_CONST: i32;
        \\}
        \\
        \\pub fn bad_safe_read(): i32 {
        \\    return UNTRUSTED_CONST;
        \\}
        ++ "\n",
    },
    // [18] E0523: `@variant_tag` on non-enum and `@Type` on non-reifiable `opaque` (`ADR-26C`):
    .{
        .case_name = "E0523_variant_tag_on_non_enum",
        .expected_code = .e0523_invalid_comptime_reflection,
        .negative_src =
        \\pub fn bad_refl(val: u32): u32 {
        \\    return @variant_tag(val);
        \\}
        ++ "\n",
        .positive_src =
        \\pub enum Mode {
        \\    Fast,
        \\    Safe,
        \\}
        \\
        \\pub fn ok_refl(mode: Mode): u32 {
        \\    return @variant_tag(mode);
        \\}
        ++ "\n",
    },
    .{
        .case_name = "E0523_reify_non_value_opaque_type",
        .expected_code = .e0523_invalid_comptime_reflection,
        .negative_src =
        \\pub fn bad_reify_opaque(): i32 {
        \\    let _val: @Type(@type_info[opaque]().id) = 0;
        \\    return 0;
        \\}
        ++ "\n",
    },
    // [19] RT-Bug 1: polymorphic generic modal casts (`as`, `as%`, `MetaTypeId`, raw pointers):
    .{
        .case_name = "RT_Bug1_E0451_generic_lossless_as_narrowing_u64_to_u8",
        .expected_code = .e0451_invalid_modal_cast,
        .negative_src =
        \\pub fn cast_as[S, D](val: S): D => val as D;
        \\
        \\pub fn bad_narrow_inst(wide: u64): u8 => cast_as[u64, u8](wide);
        ++ "\n",
        .positive_src =
        \\pub fn cast_as[S, D](val: S): D => val as D;
        \\
        \\pub fn ok_widen_inst(narrow: u8): u64 => cast_as[u8, u64](narrow);
        ++ "\n",
    },
    .{
        .case_name = "RT_Bug1_E0451_generic_as_percent_cwe195_i8_to_u32",
        .expected_code = .e0451_invalid_modal_cast,
        .negative_src =
        \\pub fn cast_wrap[S, D](val: S): D => val as% D;
        \\
        \\pub fn bad_cwe195_inst(signed_byte: i8): u32 => cast_wrap[i8, u32](signed_byte);
        ++ "\n",
        .positive_src =
        \\pub fn cast_wrap[S, D](val: S): D => val as% D;
        \\
        \\pub fn ok_trunc_inst(wide: u32): u8 => cast_wrap[u32, u8](wide);
        ++ "\n",
    },
    .{
        .case_name = "RT_Bug1_E0452_generic_as_forging_meta_type_id",
        .expected_code = .e0452_invalid_ptr_or_bit_cast,
        .negative_src =
        \\use cx/meta.MetaTypeId;
        \\
        \\pub fn cast_as[S, D](val: S): D => val as D;
        \\
        \\pub fn bad_meta_forge(raw: u32): MetaTypeId => cast_as[u32, MetaTypeId](raw);
        ++ "\n",
    },
    .{
        .case_name = "RT_Bug1_E0452_generic_as_const_ptr_to_mut_ptr",
        .expected_code = .e0452_invalid_ptr_or_bit_cast,
        .negative_src =
        \\pub fn cast_as[S, D](val: S): D => val as D;
        \\
        \\pub fn bad_ptr_mut(ptr: *u8): *mut u8 => cast_as[*u8, *mut u8](ptr);
        ++ "\n",
        .positive_src =
        \\pub fn cast_as[S, D](val: S): D => val as D;
        \\
        \\pub fn ok_ref_to_const_ptr(slot: &[u8; 32]): *[u8; 32] => cast_as[&[u8; 32], *[u8; 32]](slot);
        ++ "\n",
    },
    // [20] RT-Bug 2: `@bit_cast` aggregate `MetaTypeId`, `unsafe` generic `Copy` tier, and transitive propagation:
    .{
        .case_name = "RT_Bug2_E0523_bit_cast_into_tuple_containing_meta_type_id",
        .expected_code = .e0523_invalid_comptime_reflection,
        .negative_src =
        \\use cx/meta.MetaTypeId;
        \\
        \\pub fn bad_tuple_forge(raw: u32): (MetaTypeId,) {
        \\    return unsafe { @bit_cast[(MetaTypeId,)](raw) };
        \\}
        ++ "\n",
    },
    .{
        .case_name = "RT_Bug2_E0452_unsafe_generic_bit_cast_linear_own_ptr",
        .expected_code = .e0452_invalid_ptr_or_bit_cast,
        .negative_src =
        \\use cx/mem.OwnPtr;
        \\
        \\pub fn transmute_to_usize[S](val: own S): usize {
        \\    return unsafe { @bit_cast[usize](val) };
        \\}
        \\
        \\pub fn bad_leak_linear(boxed: own OwnPtr[u64]): usize {
        \\    return transmute_to_usize[OwnPtr[u64]](own boxed);
        \\}
        ++ "\n",
        .positive_src =
        \\pub fn transmute_to_u32[S](val: S): u32 {
        \\    return unsafe { @bit_cast[u32](val) };
        \\}
        \\
        \\pub fn ok_copy_transmute(bits: f32): u32 => transmute_to_u32[f32](bits);
        ++ "\n",
    },
    .{
        .case_name = "RT_Bug2_E0452_transitive_generic_bit_cast_size_mismatch",
        .expected_code = .e0452_invalid_ptr_or_bit_cast,
        .negative_src =
        \\pub fn inner_cast[T: IntoBytes](val: T): u32 => @bit_cast[u32](val);
        \\
        \\pub fn outer_cast[U: IntoBytes](val: U): u32 => inner_cast[U](val);
        \\
        \\pub fn bad_outer_call(wide: u64): u32 => outer_cast[u64](wide);
        ++ "\n",
        .positive_src =
        \\pub fn inner_cast[T: IntoBytes](val: T): u32 => @bit_cast[u32](val);
        \\
        \\pub fn outer_cast[U: IntoBytes](val: U): u32 => inner_cast[U](val);
        \\
        \\pub fn ok_outer_call(word: u32): u32 => outer_cast[u32](word);
        ++ "\n",
    },
    // [21] RT-Bug 3: `Int as BitField` reserved wire template, literal overflow, and signedness mismatch:
    .{
        .case_name = "RT_Bug3_E0451_int_as_bit_field_with_nonzero_wire_template",
        .expected_code = .e0451_invalid_modal_cast,
        .negative_src =
        \\pub bit_field ProtoHdr: u8 {
        \\    pub flags: u8[4],
        \\    _: 4 = 0b1010,
        \\}
        \\
        \\pub fn bad_raw_hdr(): ProtoHdr => 0_u8 as ProtoHdr;
        ++ "\n",
        .positive_src =
        \\pub bit_field PlainHdr: u8 {
        \\    pub lo: u8[4],
        \\    pub hi: u8[4],
        \\}
        \\
        \\pub fn ok_roundtrip(raw: u8): u8 {
        \\    let hdr = raw as PlainHdr;
        \\    return hdr as u8;
        \\}
        ++ "\n",
    },
    .{
        .case_name = "RT_Bug3_E0502_overflowing_untyped_literal_as_bit_field",
        .expected_code = .e0502_integer_constant_overflow,
        .negative_src =
        \\pub bit_field PlainHdr: u8 {
        \\    pub lo: u8[4],
        \\    pub hi: u8[4],
        \\}
        \\
        \\pub fn bad_overflow_hdr(): PlainHdr => 999999 as PlainHdr;
        ++ "\n",
    },
    .{
        .case_name = "RT_Bug3_E0451_signed_int_as_unsigned_backed_bit_field",
        .expected_code = .e0451_invalid_modal_cast,
        .negative_src =
        \\pub bit_field PlainHdr: u8 {
        \\    pub lo: u8[4],
        \\    pub hi: u8[4],
        \\}
        \\
        \\pub fn bad_signed_hdr(): PlainHdr => -1_i8 as PlainHdr;
        ++ "\n",
    },
    // [22] RT-Bug 4a & RT-Bug 6: `OwnPtr[dyn …].into_inner`, `Option[dyn …]`, user `OwnPtr`, and object safety:
    .{
        .case_name = "RT_Bug4a_E0454_own_ptr_dyn_into_inner_unsized_move",
        .expected_code = .e0454_invalid_dyn_existential,
        .negative_src =
        \\use cx/mem.OwnPtr;
        \\
        \\pub trait Render {
        \\    fn render(&self): u32;
        \\}
        \\
        \\pub fn bad_unbox(boxed: own OwnPtr[dyn Render]): u32 {
        \\    let val = boxed.into_inner();
        \\    return val.render();
        \\}
        ++ "\n",
        .positive_src =
        \\use cx/mem.OwnPtr;
        \\
        \\pub trait Render {
        \\    fn render(&self): u32;
        \\}
        \\
        \\pub fn ok_dispatch_and_free(boxed: own OwnPtr[dyn Render]): u32 {
        \\    let out = boxed.render();
        \\    boxed.free();
        \\    return out;
        \\}
        ++ "\n",
    },
    .{
        .case_name = "RT_Bug6_E0454_option_generic_with_bare_dyn_arg",
        .expected_code = .e0454_invalid_dyn_existential,
        .negative_src =
        \\pub trait Render {
        \\    fn render(&self): u32;
        \\}
        \\
        \\pub fn bad_opt_dyn(item: Option[dyn Render]): u32 {
        \\    _ = item;
        \\    return 0;
        \\}
        ++ "\n",
        .positive_src =
        \\pub trait Render {
        \\    fn render(&self): u32;
        \\}
        \\
        \\pub fn ok_opt_ref_dyn(item: (&dyn Render)?): u32 {
        \\    return match item {
        \\        .Some(handle) => handle.render(),
        \\        .None => 0,
        \\    };
        \\}
        ++ "\n",
    },
    .{
        .case_name = "RT_Bug6_E0454_user_defined_own_ptr_struct_with_dyn",
        .expected_code = .e0454_invalid_dyn_existential,
        .negative_src =
        \\pub trait Render {
        \\    fn render(&self): u32;
        \\}
        \\
        \\pub struct OwnPtr[T] {
        \\    pub inner: T,
        \\}
        \\
        \\pub fn bad_spoofed_own_ptr(spoof: &OwnPtr[dyn Render]): u32 {
        \\    _ = spoof;
        \\    return 0;
        \\}
        ++ "\n",
    },
    .{
        .case_name = "RT_Bug6_E0454_dyn_trait_with_subscript_member",
        .expected_code = .e0454_invalid_dyn_existential,
        .negative_src =
        \\pub trait IndexedView {
        \\    subscript(idx: usize): u32;
        \\}
        \\
        \\pub fn bad_dyn_subscript(view: &dyn IndexedView): u32 {
        \\    _ = view;
        \\    return 0;
        \\}
        ++ "\n",
    },
    .{
        .case_name = "RT_Bug6_E0454_dyn_trait_with_unpinned_associated_type",
        .expected_code = .e0454_invalid_dyn_existential,
        .negative_src =
        \\pub trait StreamSource {
        \\    type Item;
        \\    fn poll_count(&self): usize;
        \\}
        \\
        \\pub fn bad_dyn_assoc(stream: &dyn StreamSource): usize => stream.poll_count();
        ++ "\n",
    },
    // [23] RT-Bug 10a: `.slice_pat` `[h, ..&mid, t]` safe subslice borrow on `extern var` (`E0455`):
    .{
        .case_name = "RT_Bug10a_E0455_slice_rest_ref_borrow_of_extern_var",
        .expected_code = .e0455_invalid_extern_global_access,
        .negative_src =
        \\extern "C" {
        \\    var EXT_ARR: [u8; 4];
        \\}
        \\
        \\pub fn bad_slice_pat_borrow(): usize {
        \\    return unsafe {
        \\        match EXT_ARR {
        \\            [head, ..&mid, tail] => (head as usize) + mid.len() + (tail as usize),
        \\        }
        \\    };
        \\}
        ++ "\n",
        .positive_src =
        \\extern "C" {
        \\    var EXT_ARR: [u8; 4];
        \\}
        \\
        \\pub fn ok_slice_pat_copy(): u8 {
        \\    return unsafe {
        \\        match EXT_ARR {
        \\            [head, .., tail] => head +% tail,
        \\        }
        \\    };
        \\}
        ++ "\n",
    },
    // [24] RT-Bug 8a & RT-Bug 11a: `@default_init[T]()` generic instantiation, `HoldRef`, & `[u8; 20]` wire template:
    .{
        .case_name = "RT_Bug11a_E0401_generic_default_init_instantiated_with_ref",
        .expected_code = .e0401_type_mismatch,
        .negative_src =
        \\pub fn forge_default[T](): T => @default_init[T]();
        \\
        \\pub fn bad_null_ref(): &u32 => forge_default[&u32]();
        ++ "\n",
        .positive_src =
        \\pub enum BorrowOrIdle {
        \\    Borrow(&u32),
        \\    Idle,
        \\}
        \\
        \\pub fn make_if_struct[T](fallback: T): T {
        \\    comptime if @type_info[T]().kind is .Struct(_) {
        \\        return @default_init[T]();
        \\    }
        \\    return fallback;
        \\}
        \\
        \\pub fn ok_pruned_reflective_branch(): BorrowOrIdle => make_if_struct[BorrowOrIdle](.Idle);
        ++ "\n",
    },
    .{
        .case_name = "RT_Bug11a_E0401_default_init_struct_holding_ref",
        .expected_code = .e0401_type_mismatch,
        .negative_src =
        \\pub struct HoldRef {
        \\    pub slot_ref: &u32,
        \\}
        \\
        \\pub fn bad_struct_default(): HoldRef => @default_init[HoldRef]();
        ++ "\n",
        .positive_src =
        \\pub struct HoldOptRef {
        \\    pub slot_ref: (&u32)?,
        \\}
        \\
        \\pub fn ok_opt_ref_default(): HoldOptRef => @default_init[HoldOptRef]();
        ++ "\n",
    },
    .{
        .case_name = "RT_Bug11a_E0401_default_init_enum_holding_ref_in_variant_zero",
        .expected_code = .e0401_type_mismatch,
        .negative_src =
        \\pub enum HoldRef {
        \\    First(&u32),
        \\    Second,
        \\}
        \\
        \\pub fn bad_enum_default(): HoldRef => @default_init[HoldRef]();
        ++ "\n",
        .positive_src =
        \\pub enum SafeDefaultEnum {
        \\    Empty,
        \\    Borrow(&u32),
        \\}
        \\
        \\pub fn ok_unit_variant_zero(): SafeDefaultEnum => @default_init[SafeDefaultEnum]();
        ++ "\n",
    },
    .{
        .case_name = "RT_Bug8a_E0401_default_init_wide_byte_array_bit_field_nonzero_template",
        .expected_code = .e0401_type_mismatch,
        .negative_src =
        \\pub bit_field WideHeader: [u8; 20] {
        \\    pub w0: u64,
        \\    pub w1: u64,
        \\    pub flags: u32[24],
        \\    _: 8 = 0xAA,
        \\}
        \\
        \\pub fn bad_wide_zero_init(): WideHeader => @default_init[WideHeader]();
        ++ "\n",
    },
    // [25] RT-Bug 13: `@variant_extract` out-of-bounds ordinal on generic nominal `enum` (`E0523`):
    .{
        .case_name = "RT_Bug13_E0523_variant_extract_oob_on_generic_nominal_enum",
        .expected_code = .e0523_invalid_comptime_reflection,
        .negative_src =
        \\pub enum Tagged[T] {
        \\    Val(T),
        \\    Empty,
        \\}
        \\
        \\pub fn bad_extract[T](val: own Tagged[T]): T!Tagged[T] {
        \\    return @variant_extract[99](own val);
        \\}
        ++ "\n",
        .positive_src =
        \\pub enum Tagged[T] {
        \\    Val(T),
        \\    Empty,
        \\}
        \\
        \\pub fn ok_extract[T](val: own Tagged[T]): T!Tagged[T] {
        \\    return @variant_extract[0](own val);
        \\}
        ++ "\n",
    },
    // [26] Red-Team Round 2 `Residual-1` & `Residual-2`: unfolded polymorphic `comptime if` & `@repr(packed) enum` `@variant_field`:
    .{
        .case_name = "RT2_Residual1_E0451_unfolded_comptime_if_narrowing_modal_cast",
        .expected_code = .e0451_invalid_modal_cast,
        .negative_src =
        \\pub fn bypass_as[T](val: T): u8 {
        \\    comptime if @size_of[T]() >= 1 {
        \\        return val as u8;
        \\    }
        \\    return 0;
        \\}
        \\
        \\pub fn trigger_bypass(): u8 => bypass_as[u64](1000_u64);
        ++ "\n",
        .positive_src =
        \\pub fn safe_comptime_widen[T](val: T): u64 {
        \\    comptime if @size_of[T]() == 1 {
        \\        return val as u64;
        \\    }
        \\    return 0_u64;
        \\}
        \\
        \\pub fn ok_comptime_widen(): u64 => safe_comptime_widen[u8](42_u8);
        ++ "\n",
    },
    .{
        .case_name = "RT2_Residual1_E0452_unfolded_comptime_if_safe_bit_cast_into_bool",
        .expected_code = .e0452_invalid_ptr_or_bit_cast,
        .negative_src =
        \\pub fn bypass_bit_cast[S: IntoBytes, D](src: S): D {
        \\    comptime if @size_of[S]() == @size_of[D]() {
        \\        return @bit_cast[D](src);
        \\    } else {
        \\        unreachable;
        \\    }
        \\}
        \\
        \\pub fn trigger_forged_bool(): bool => bypass_bit_cast[u8, bool](2_u8);
        ++ "\n",
        .positive_src =
        \\pub fn ok_comptime_bit_cast[S: IntoBytes, D: FromBytes](src: S): D {
        \\    comptime if @size_of[S]() == @size_of[D]() {
        \\        return @bit_cast[D](src);
        \\    } else {
        \\        unreachable;
        \\    }
        \\}
        \\
        \\pub fn ok_u32_to_i32(): i32 => ok_comptime_bit_cast[u32, i32](7_u32);
        ++ "\n",
    },
    .{
        .case_name = "RT2_Residual1_E0523_unfolded_comptime_if_bit_cast_into_meta_type_id",
        .expected_code = .e0523_invalid_comptime_reflection,
        .negative_src =
        \\use cx/meta.MetaTypeId;
        \\
        \\pub fn forge_in_comptime_if[S, D](src: S): D {
        \\    comptime if @size_of[S]() == @size_of[D]() {
        \\        return unsafe { @bit_cast[D](src) };
        \\    } else {
        \\        unreachable;
        \\    }
        \\}
        \\
        \\pub fn trigger_forged_meta(): MetaTypeId => forge_in_comptime_if[u32, MetaTypeId](1_u32);
        ++ "\n",
    },
    .{
        .case_name = "RT2_Residual2_E0441_generic_packed_enum_variant_field_misaligned_borrow",
        .expected_code = .e0441_unaligned_packed_field_borrow,
        .negative_src =
        \\@repr(C, packed: true)
        \\pub enum PackedOpt[T] {
        \\    Val(T),
        \\    None,
        \\}
        \\
        \\pub fn borrow_packed[T](opt_ref: &PackedOpt[T]): (&T)? => @variant_field[0, 0](opt_ref);
        \\
        \\pub fn trigger_misaligned_ref(): u32 {
        \\    let packed_opt = PackedOpt[u32].Val(0x1122_3344_u32);
        \\    if borrow_packed[u32](&packed_opt) is .Some(unaligned_ref) {
        \\        return unaligned_ref.*;
        \\    }
        \\    return 0_u32;
        \\}
        ++ "\n",
        .positive_src =
        \\@repr(C)
        \\pub enum AlignedOpt[T] {
        \\    Val(T),
        \\    None,
        \\}
        \\
        \\pub fn borrow_aligned[T](opt_ref: &AlignedOpt[T]): (&T)? => @variant_field[0, 0](opt_ref);
        \\
        \\pub fn ok_aligned_word_ref(): u32 {
        \\    let aligned_opt = AlignedOpt[u32].Val(0x1122_3344_u32);
        \\    if borrow_aligned[u32](&aligned_opt) is .Some(word_ref) {
        \\        return word_ref.*;
        \\    }
        \\    return 0_u32;
        \\}
        ++ "\n",
    },
    .{
        .case_name = "Audit_E0401_default_init_on_non_null_pointer_field_niche",
        .expected_code = .e0401_type_mismatch,
        .negative_src =
        \\pub struct NonNullBox {
        \\    @non_null
        \\    pub ptr: *u8,
        \\}
        \\
        \\pub fn forge_none_niche(): NonNullBox? => .Some(@default_init[NonNullBox]());
        ++ "\n",
        .positive_src =
        \\pub struct NonNullBox {
        \\    @non_null
        \\    pub ptr: *u8,
        \\}
        \\
        \\pub fn is_stack_non_null(): bool {
        \\    let stack_byte = 7_u8;
        \\    let opt_box: NonNullBox? = .Some(NonNullBox { ptr: &raw stack_byte });
        \\    return opt_box is .Some(_);
        \\}
        ++ "\n",
    },
    .{
        .case_name = "Audit_E0401_literal_null_into_non_null_pointer_field",
        .expected_code = .e0401_type_mismatch,
        .negative_src =
        \\pub struct NonNullBox {
        \\    @non_null
        \\    pub ptr: *u8,
        \\}
        \\
        \\pub fn store_null_into_niche(): NonNullBox => unsafe { NonNullBox { ptr: .null } };
        ++ "\n",
    },
    .{
        .case_name = "Audit_E0311_unvalidated_raw_ptr_into_non_null_field_requires_unsafe",
        .expected_code = .e0311_unchecked_nullable_ffi_ptr,
        .negative_src =
        \\pub struct NonNullBox {
        \\    @non_null
        \\    pub ptr: *u8,
        \\}
        \\
        \\pub fn wrap_unvalidated_raw(maybe_null: *u8): NonNullBox => NonNullBox { ptr: maybe_null };
        ++ "\n",
        .positive_src =
        \\pub struct NonNullBox {
        \\    @non_null
        \\    pub ptr: *u8,
        \\}
        \\
        \\pub unsafe fn wrap_validated_raw(non_zero_ptr: *u8): NonNullBox => NonNullBox { ptr: non_zero_ptr };
        ++ "\n",
    },
};

// -------------------------------------- INTERNALS --------------------------------------

/// Initializes an isolated single-file `CompilerDb` + `VfsSourceMap` harness for `source`.
fn initCompileFailDb(
    allocator: std.mem.Allocator,
    source: []const u8,
    virtual_path: []const u8,
    out_interner: *StringInterner,
    out_vfs: *VfsSourceMap,
    out_db: *CompilerDb,
) !FileId {
    out_interner.* = try StringInterner.init(allocator);
    errdefer out_interner.deinit();
    out_vfs.* = VfsSourceMap.init(allocator, out_interner);
    errdefer out_vfs.deinit(std.testing.io);
    out_db.* = try CompilerDb.init(allocator);
    errdefer out_db.deinit();

    out_db.setTargetSpec(TargetSpec.X86_64_LINUX_GNU);
    if (std.mem.indexOf(u8, source, "cx/mem") != null) {
        const cx_lib_fid = try out_vfs.setOverlay("stdlib/cx/lib.cx", CX_LIB_STUB_SRC, .std_core);
        const cx_mem_fid = try out_vfs.setOverlay("stdlib/cx/mem.cx", CX_MEM_STUB_SRC, .std_core);
        try out_db.setFilePackageId(cx_lib_fid, .std_core);
        try out_db.setFilePath(cx_lib_fid, "stdlib/cx/lib.cx");
        _ = try out_db.setInput(cx_lib_fid, CX_LIB_STUB_SRC, .high);
        try out_db.setFilePackageId(cx_mem_fid, .std_core);
        try out_db.setFilePath(cx_mem_fid, "stdlib/cx/mem.cx");
        _ = try out_db.setInput(cx_mem_fid, CX_MEM_STUB_SRC, .high);
        try out_db.registerRootModule("cx", cx_lib_fid);
        try out_db.discoverAndMountReachableUseGraph(&.{ cx_lib_fid, cx_mem_fid }, .{
            .vfs_map = out_vfs,
            .default_durability = .high,
        });
    }
    const fid = try out_vfs.setOverlay(virtual_path, source, .root);
    try out_db.setFilePackageId(fid, .root);
    try out_db.setFilePath(fid, virtual_path);
    _ = try out_db.setInput(fid, source, .low);
    if (std.mem.indexOf(u8, source, "cx/mem") != null) {
        try out_db.discoverAndMountReachableUseGraph(&.{fid}, .{
            .vfs_map = out_vfs,
            .default_durability = .high,
        });
    }
    try out_db.setPackageLintSemanticSettings(.root, .{}, null);
    try out_db.setPackageLintFilterConfig(.root, "D:/ws", .{}, null);
    return fid;
}

// ------------------------------------- PUBLIC API --------------------------------------

test "test_phase114b_compile_fail_e0255_to_e0259_e0444_to_e0455_and_e0523" {
    const allocator = std.testing.allocator;

    for (PHASE114B_COMPILE_FAIL_CASES) |spec| {
        try std.testing.expectEqual(Severity.err, spec.expected_code.defaultSeverity());

        // [1] Negative `compile_fail` assertion (`Severity.err`, `[E0xxx]` header):
        {
            var neg_interner: StringInterner = undefined;
            var neg_vfs: VfsSourceMap = undefined;
            var neg_db: CompilerDb = undefined;
            const neg_fid = try initCompileFailDb(
                allocator,
                spec.negative_src,
                "D:/ws/src/phase114b_neg.cx",
                &neg_interner,
                &neg_vfs,
                &neg_db,
            );
            defer {
                neg_db.deinit();
                neg_vfs.deinit(std.testing.io);
                neg_interner.deinit();
            }

            const neg_sink = try neg_db.projectFileDiagnostics(neg_fid);
            try std.testing.expect(neg_sink.error_count >= 1);

            var hit_expected = false;
            for (neg_sink.asSlice()) |diag_item| {
                if (diag_item.code == spec.expected_code) {
                    try std.testing.expectEqual(Severity.err, diag_item.severity);
                    var out_alloc = std.Io.Writer.Allocating.init(allocator);
                    defer out_alloc.deinit();
                    try DiagnosticRenderer.init(
                        &neg_vfs,
                        &neg_db.interner,
                        StyleConfig.MONOCHROME,
                    ).renderDiagnostic(&out_alloc.writer, diag_item);

                    const expected_hdr = try std.fmt.allocPrint(
                        allocator,
                        "error[{s}]:",
                        .{spec.expected_code.asCodeStr()},
                    );
                    defer allocator.free(expected_hdr);
                    try std.testing.expect(std.mem.indexOf(u8, out_alloc.written(), expected_hdr) != null);
                    hit_expected = true;
                }
            }
            if (!hit_expected) {
                std.debug.print(
                    "Missing expected compile_fail `{s}` in case `{s}`\n",
                    .{ spec.expected_code.asCodeStr(), spec.case_name },
                );
            }
            try std.testing.expect(hit_expected);
        }

        // [2] Optional adjacent positive control (`0` errors and `0` warnings):
        if (spec.positive_src) |pos_text| {
            var pos_interner: StringInterner = undefined;
            var pos_vfs: VfsSourceMap = undefined;
            var pos_db: CompilerDb = undefined;
            const pos_fid = try initCompileFailDb(
                allocator,
                pos_text,
                "D:/ws/src/phase114b_pos.cx",
                &pos_interner,
                &pos_vfs,
                &pos_db,
            );
            defer {
                pos_db.deinit();
                pos_vfs.deinit(std.testing.io);
                pos_interner.deinit();
            }

            const pos_sink = try pos_db.projectFileDiagnostics(pos_fid);
            if (pos_sink.countDiagnostics() != 0) {
                for (pos_sink.asSlice()) |unexpected_diag| {
                    std.debug.print(
                        "Unexpected positive diagnostic in `{s}`: [{s}] {s}\n",
                        .{ spec.case_name, unexpected_diag.code.asCodeStr(), unexpected_diag.message },
                    );
                }
            }
            try std.testing.expectEqual(@as(u32, 0), pos_sink.error_count);
            try std.testing.expectEqual(@as(usize, 0), pos_sink.countDiagnostics());
        }
    }
}

test "test_phase114b_rt_bug9_cross_module_and_pkg_tuple_struct_bit_cast_encapsulation" {
    const allocator = std.testing.allocator;

    // [1] Cross-module private tuple-struct field (`pub struct SecretId(u32);`) rejects safe `@bit_cast` (`E0452`),
    // both directly and through a generic `FromBytes` helper, while same-module and `pub`-field casts succeed:
    {
        var interner = try StringInterner.init(allocator);
        defer interner.deinit();
        var vfs = VfsSourceMap.init(allocator, &interner);
        defer vfs.deinit(std.testing.io);
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setTargetSpec(TargetSpec.X86_64_LINUX_GNU);

        const ids_src =
            \\@derive(Copy)
            \\@repr(transparent)
            \\pub struct SecretId(u32);
            \\
            \\@derive(Copy)
            \\@repr(transparent)
            \\pub struct PublicId(pub u32);
            \\
            \\pub fn forge_from_u32[D: FromBytes](raw: u32): D => @bit_cast[D](raw);
            \\
            \\pub fn ok_same_module_secret(raw: u32): SecretId => @bit_cast[SecretId](raw);
            ++ "\n";
        const bad_caller_src =
            \\use ./ids.SecretId;
            \\
            \\pub fn bad_cross_mod_forge(raw: u32): SecretId => @bit_cast[SecretId](raw);
            ++ "\n";
        const bad_generic_caller_src =
            \\use ./ids.{SecretId, forge_from_u32};
            \\
            \\pub fn bad_cross_mod_generic_forge(raw: u32): SecretId => forge_from_u32[SecretId](raw);
            ++ "\n";
        const ok_caller_src =
            \\use ./ids.PublicId;
            \\
            \\pub fn ok_cross_mod_public(raw: u32): PublicId => @bit_cast[PublicId](raw);
            ++ "\n";

        const ids_fid = try vfs.setOverlay("D:/ws/src/ids.cx", ids_src, .root);
        const bad_fid = try vfs.setOverlay("D:/ws/src/bad_caller.cx", bad_caller_src, .root);
        const bad_gen_fid = try vfs.setOverlay("D:/ws/src/bad_gen_caller.cx", bad_generic_caller_src, .root);
        const ok_fid = try vfs.setOverlay("D:/ws/src/ok_caller.cx", ok_caller_src, .root);

        for ([_]struct { fid: FileId, path: []const u8, src: []const u8 }{
            .{ .fid = ids_fid, .path = "D:/ws/src/ids.cx", .src = ids_src },
            .{ .fid = bad_fid, .path = "D:/ws/src/bad_caller.cx", .src = bad_caller_src },
            .{ .fid = bad_gen_fid, .path = "D:/ws/src/bad_gen_caller.cx", .src = bad_generic_caller_src },
            .{ .fid = ok_fid, .path = "D:/ws/src/ok_caller.cx", .src = ok_caller_src },
        }) |entry| {
            try db.setFilePackageId(entry.fid, .root);
            try db.setFilePath(entry.fid, entry.path);
            _ = try db.setInput(entry.fid, entry.src, .low);
        }
        try db.setPackageLintSemanticSettings(.root, .{}, null);
        try db.setPackageLintFilterConfig(.root, "D:/ws", .{}, null);
        try db.discoverAndMountReachableUseGraph(&.{ ids_fid, bad_fid, bad_gen_fid, ok_fid }, .{
            .vfs_map = &vfs,
            .default_durability = .low,
        });

        const ids_sink = try db.projectFileDiagnostics(ids_fid);
        try std.testing.expectEqual(@as(u32, 0), ids_sink.error_count);
        try std.testing.expectEqual(@as(usize, 0), ids_sink.countDiagnostics());

        const ok_sink = try db.projectFileDiagnostics(ok_fid);
        try std.testing.expectEqual(@as(u32, 0), ok_sink.error_count);
        try std.testing.expectEqual(@as(usize, 0), ok_sink.countDiagnostics());

        for ([_]FileId{ bad_fid, bad_gen_fid }) |neg_fid| {
            const neg_sink = try db.projectFileDiagnostics(neg_fid);
            try std.testing.expect(neg_sink.error_count >= 1);
            var hit_e0452 = false;
            for (neg_sink.asSlice()) |diag_item| {
                if (diag_item.code == .e0452_invalid_ptr_or_bit_cast) {
                    hit_e0452 = true;
                    break;
                }
            }
            try std.testing.expect(hit_e0452);
        }
    }

    // [2] Cross-package `pub(pkg)` tuple-struct field (`pub struct WatchId(pub(pkg) u32);`) rejects safe `@bit_cast` (`E0452`)
    // from `PackageId.root` while permitting safe `@bit_cast` within the defining dependency package (`PackageId(2)`):
    {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setTargetSpec(TargetSpec.X86_64_LINUX_GNU);

        const dep_pkg = PackageId.fromInt(2);
        const dep_fid = FileId.fromInt(910);
        const root_bad_fid = FileId.fromInt(911);

        const dep_src =
            \\@derive(Copy)
            \\@repr(transparent)
            \\pub struct WatchId(pub(pkg) u32);
            \\
            \\pub fn ok_in_pkg_watch(raw: u32): WatchId => @bit_cast[WatchId](raw);
            ++ "\n";
        const root_bad_src =
            \\use watch_dep.WatchId;
            \\
            \\pub fn bad_cross_pkg_watch(raw: u32): WatchId => @bit_cast[WatchId](raw);
            ++ "\n";

        try db.setFilePackageId(dep_fid, dep_pkg);
        try db.setFilePath(dep_fid, "D:/ws/vendor/watch_dep/lib.cx");
        _ = try db.setInput(dep_fid, dep_src, .low);
        try db.registerRootModule("watch_dep", dep_fid);
        try db.registerPackageRootFile(dep_pkg, dep_fid);
        const dep_sym = try db.interner.intern("watch_dep");
        try db.symbol_table.package_metas.put(allocator, dep_pkg, .{
            .pkg_id = dep_pkg,
            .canonical_name_sym = dep_sym,
            .canonical_name = "watch_dep",
            .version_text = "0.1.0",
            .root_file_id = dep_fid,
        });

        try db.setFilePackageId(root_bad_fid, .root);
        try db.setFilePath(root_bad_fid, "D:/ws/src/main.cx");
        _ = try db.setInput(root_bad_fid, root_bad_src, .low);
        try db.registerPackageRootFile(.root, root_bad_fid);
        try db.setPackageLintSemanticSettings(.root, .{}, null);
        try db.setPackageLintFilterConfig(.root, "D:/ws", .{}, null);

        const dep_sink = try db.projectFileDiagnostics(dep_fid);
        try std.testing.expectEqual(@as(u32, 0), dep_sink.error_count);

        const root_sink = try db.projectFileDiagnostics(root_bad_fid);
        try std.testing.expect(root_sink.error_count >= 1);
        var hit_e0452 = false;
        for (root_sink.asSlice()) |diag_item| {
            if (diag_item.code == .e0452_invalid_ptr_or_bit_cast) {
                hit_e0452 = true;
                break;
            }
        }
        try std.testing.expect(hit_e0452);
    }
}
