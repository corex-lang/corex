//! Module & Lexical Scope Name Resolution, Visibility Hygiene & Overload Grouping
//!
//! Implements Phase 4 and Phase 7.6 (`PLAN.md` §2.1, `DR-02` Deliverable 2, `DR-03` §3, `DR-04`,
//! and `DR-22` `ADR-22D`/`ADR-22E`) lexical and module-level symbol resolution for CoreX:
//! - `ScopeArena` (`ScopeId`) with bounded lexical depth (`MAX_SCOPE_DEPTH = 512`) and parent chains,
//! - Disjoint `Namespace` (`type_ns`, `value_ns`, `const_ns`) $O(1)$ hash-table lookup,
//! - Module item collection (`mod`, `use`, `subscript`, `test`, `bench`, `bit_field`, `enum`),
//! - 4-tier visibility (`private` < `pub(super)` < `pub(pkg)` < `pub`, `E0409`/`E0433`) and `E0408`,
//! - Explicit `@overload` function and `subscript` set grouping (`DR-02` §1.4 & `DR-22` `SE-21`),
//! - Unused local binding and parameter warnings (`W0402`) with `_` prefix autofixes, and
//! - Stack-bounded Levenshtein + Jaro-Winkler prefix-boosted "did you mean?" typo suggestions (`E0403`).

const std = @import("std");
const builtin = @import("builtin");
const mem_foundation = @import("mem_foundation.zig");
const syntax_arenas = @import("syntax_arenas.zig");
const lexer = @import("lexer.zig");
const parser = @import("parser.zig");
const vfs_sourcemap = @import("vfs_sourcemap.zig");
const diagnostic = @import("diag/diagnostic.zig");
const query_db = @import("query_db.zig");
const codegen_abi = @import("codegen_abi.zig");
const unicode_confusables = @import("unicode_confusables.zig");
const lint_filter = @import("lint_filter.zig");
const type_system = @import("type_system.zig");
const pkg_manifest = @import("pkg_manifest.zig");

const FileId = mem_foundation.FileId;
const Span = mem_foundation.Span;
const SymbolId = mem_foundation.SymbolId;
const StringInterner = mem_foundation.StringInterner;
const TokenIndex = mem_foundation.TokenIndex;
const CstNodeIndex = mem_foundation.CstNodeIndex;
const NodeIndex = mem_foundation.NodeIndex;
const ExtraIndex = mem_foundation.ExtraIndex;
pub const ScopeId = mem_foundation.ScopeId;
pub const PackageId = vfs_sourcemap.PackageId;
const TypeId = mem_foundation.TypeId;
const DefId = query_db.DefId;
const TokenKind = syntax_arenas.TokenKind;
const CstNodeKind = syntax_arenas.CstNodeKind;
const AstTag = syntax_arenas.AstTag;
const TokenBuffer = syntax_arenas.TokenBuffer;
const LosslessCstArena = syntax_arenas.LosslessCstArena;
const AstArena = syntax_arenas.AstArena;
const DiagnosticCode = diagnostic.DiagnosticCode;
const DiagnosticSink = diagnostic.DiagnosticSink;
const LabeledSpan = diagnostic.LabeledSpan;
const SuggestedFix = diagnostic.SuggestedFix;
const TextEdit = diagnostic.TextEdit;

// ---------------------------------------- TYPES ----------------------------------------

// -------------------- Namespaces & Scopes ---------------------

/// Disjoint CoreX identifier namespaces (`DR-03` Section 3.1).
pub const Namespace = enum(u2) {
    /// `PascalCase` types, traits, constrained type groups, and type parameters (`0`).
    type_ns = 0,
    /// `snake_case` functions, local bindings, parameters, fields, and modules (`1`).
    value_ns = 1,
    /// `SCREAMING_SNAKE_CASE` compile-time constants and const generic parameters (`2`).
    const_ns = 2,

    /// Converts `self` into a single-bit `NamespaceMask`.
    pub inline fn toMask(self: Namespace) NamespaceMask {
        return switch (self) {
            .type_ns => NamespaceMask.TYPE_ONLY,
            .value_ns => NamespaceMask.VALUE_ONLY,
            .const_ns => NamespaceMask.CONST_ONLY,
        };
    }
};

/// Bitmask of `Namespace` categories used for multi-namespace lookups and imports.
pub const NamespaceMask = packed struct(u8) {
    /// `true` if `Namespace.type_ns` is included.
    is_type: bool = false,
    /// `true` if `Namespace.value_ns` is included.
    is_value: bool = false,
    /// `true` if `Namespace.const_ns` is included.
    is_const: bool = false,
    /// Reserved zero padding (`0`).
    reserved: u5 = 0,

    /// Mask matching only `Namespace.type_ns`.
    pub const TYPE_ONLY: NamespaceMask = .{ .is_type = true };
    /// Mask matching only `Namespace.value_ns`.
    pub const VALUE_ONLY: NamespaceMask = .{ .is_value = true };
    /// Mask matching only `Namespace.const_ns`.
    pub const CONST_ONLY: NamespaceMask = .{ .is_const = true };
    /// Mask matching `Namespace.value_ns` or `Namespace.const_ns` (expression position).
    pub const VALUE_OR_CONST: NamespaceMask = .{ .is_value = true, .is_const = true };
    /// Mask matching `Namespace.type_ns` or `Namespace.value_ns` (module/type path prefixes).
    pub const TYPE_OR_VALUE: NamespaceMask = .{ .is_type = true, .is_value = true };
    /// Mask matching all three namespaces (`use` aliases and typo suggestions).
    pub const ALL: NamespaceMask = .{ .is_type = true, .is_value = true, .is_const = true };

    /// Returns `true` if `self` includes `namespace`.
    pub inline fn contains(self: NamespaceMask, namespace: Namespace) bool {
        return switch (namespace) {
            .type_ns => self.is_type,
            .value_ns => self.is_value,
            .const_ns => self.is_const,
        };
    }
};

/// Classification of lexical and module scopes in `ScopeArena`.
pub const ScopeKind = enum(u8) {
    /// Root built-in prelude scope (`ScopeId` `0`).
    global_prelude = 0,
    /// File or inline `mod { … }` module scope.
    module_scope = 1,
    /// Nominal `struct`, `union`, `bit_field`, or `enum` member/variant container scope.
    nominal_type_scope = 2,
    /// `trait { … }` declaration scope.
    trait_scope = 3,
    /// `impl … { … }` declaration scope.
    impl_scope = 4,
    /// Function or subscript signature and parameter scope.
    fn_scope = 5,
    /// Lexical `{ … }` statement block scope.
    block_scope = 6,
    /// `for`, `while`, or `loop` body scope (`break` / `continue` target).
    loop_scope = 7,
    /// `match` arm pattern + guard + body scope.
    match_arm_scope = 8,
    /// `catch |err|` or `errdefer |err|` error payload capture scope.
    catch_or_errdefer_scope = 9,
    /// Positive `if`/`while` `is` and `:=` condition-binding scope (`DR-21` `SE-01`/`SE-02`).
    condition_scope = 10,
};

/// 1-byte bit-packed semantic context flags inherited down lexical scope chains.
pub const ScopeFlags = packed struct(u8) {
    /// `true` inside an `unsafe` function, block, or `impl`.
    is_unsafe_context: bool = false,
    /// `true` inside an `async` function or block.
    is_async_context: bool = false,
    /// `true` inside a `comptime` function, block, or constant initializer.
    is_comptime_context: bool = false,
    /// `true` inside a `for`, `while`, or `loop` body.
    is_inside_loop: bool = false,
    /// `true` inside a function returning `T!E` (`Result[T, E]`) or `T?`.
    is_inside_fallible_fn: bool = false,
    /// `true` inside a `subscript` `let { … }` or `inout { … }` accessor arm (`SE-21`).
    is_inside_subscript: bool = false,
    /// `true` inside a module, type, `impl`, or function itself annotated with `@deprecated`.
    is_inside_deprecated: bool = false,
    /// Reserved zero bits (`0`).
    reserved: u1 = 0,
};

/// 1-byte bit-packed lint suppression mask inherited down lexical scope chains via `@allow(…)`.
pub const AllowLintMask = packed struct(u8) {
    /// Suppresses `W0201` (`non_canonical_case`) identifier casing warnings.
    has_allow_case_w0201: bool = false,
    /// Suppresses `W0202` (`idiom` / `style` / `non_idiomatic`) construct warnings.
    has_allow_idiom_w0202: bool = false,
    /// Suppresses `W0401` (`unreachable_pattern`) redundant `match` arm warnings.
    has_allow_unreachable_w0401: bool = false,
    /// Suppresses `W0402` (`unused` / `unused_binding` / `unused_variables`) binding warnings.
    has_allow_unused_w0402: bool = false,
    /// Suppresses `W0403` (`deprecated`) deprecated symbol reference warnings.
    has_allow_deprecated_w0403: bool = false,
    /// Suppresses `W0119` (`useless_format_string`) zero-hole `f"…"` warnings (`DR-24`).
    has_allow_useless_fmt_w0119: bool = false,
    /// Suppresses `W0120` (`uninterpolated_fmt_placeholder`) plain `"…"` placeholder warnings (`DR-24`).
    has_allow_uninterp_fmt_w0120: bool = false,
    /// Suppresses `W0333` (`redundant_private_contract`) private `@inline` / effect contract warnings (`DR-24`).
    has_allow_redundant_contract_w0333: bool = false,

    comptime {
        std.debug.assert(@sizeOf(AllowLintMask) == 1);
    }

    /// Combines two `AllowLintMask` values via bitwise OR.
    pub inline fn merge(self: AllowLintMask, other: AllowLintMask) AllowLintMask {
        return @bitCast(@as(u8, @bitCast(self)) | @as(u8, @bitCast(other)));
    }

    /// Returns `true` when no lint suppression bit is set.
    pub inline fn isEmpty(self: AllowLintMask) bool {
        return @as(u8, @bitCast(self)) == 0;
    }

    /// Returns `true` when at least one lint suppression bit is set.
    pub inline fn hasAny(self: AllowLintMask) bool {
        return !self.isEmpty();
    }

    /// Returns `true` when `self` suppresses `code`.
    pub inline fn isCodeAllowed(self: AllowLintMask, code: DiagnosticCode) bool {
        return switch (code) {
            .w0119_useless_format_string => self.has_allow_useless_fmt_w0119,
            .w0120_uninterpolated_fmt_placeholder => self.has_allow_uninterp_fmt_w0120,
            .w0201_non_canonical_identifier_case => self.has_allow_case_w0201,
            .w0202_non_idiomatic_construct => self.has_allow_idiom_w0202,
            .w0333_redundant_private_contract => self.has_allow_redundant_contract_w0333,
            .w0401_unreachable_pattern_arm => self.has_allow_unreachable_w0401,
            .w0402_unused_binding => self.has_allow_unused_w0402,
            .w0403_deprecated_symbol => self.has_allow_deprecated_w0403,
            else => false,
        };
    }

    /// Maps a recognized `@allow(…)` lint code or name to its `AllowLintMask` bit (`null` when unknown or blanket).
    pub fn fromLintName(lint_name: []const u8) ?AllowLintMask {
        return ALLOW_LINT_NAME_MAP.get(lint_name);
    }
};

/// Lexical source byte range governed by a scoped `@allow(…)` attribute (`W0201`/`W0202` CST queries).
pub const AllowedSpanEntry = struct {
    /// Bounding source byte span of the annotated declaration, member, parameter, block, or statement.
    span: Span,
    /// Active `AllowLintMask` bits enabled across `span`.
    mask: AllowLintMask,
};

/// Parsed `@deprecated` and `@fix_inline` metadata stored in `SymbolTable.deprecated_symbols` (`DR-14` §2.2).
pub const DeprecatedMeta = struct {
    /// Optional SemVer string from `since: "…"` (`.empty` when omitted).
    since_sym: SymbolId = .empty,
    /// Optional human-readable deprecation reason from `"…"` or `reason: "…"` (`.empty` when omitted).
    reason_sym: SymbolId = .empty,
    /// Optional replacement template from `upgrade: "…"` or `@fix_inline("…")` (`.empty` when omitted).
    upgrade_sym: SymbolId = .empty,
    /// Source byte span of the `@deprecated` or `@fix_inline` attribute node.
    attr_span: Span = Span.ZERO,
    /// `true` when `@deprecated` is present (`false` when only `@fix_inline` is present).
    is_deprecated: bool = true,
};

/// Lexical or module scope record stored in `ScopeArena`.
pub const ScopeRecord = struct {
    /// Category of this scope.
    kind: ScopeKind,
    /// Inherited context flags (`unsafe`, `async`, `comptime`, loop, fallible, subscript, deprecated).
    flags: ScopeFlags = .{},
    /// Inherited scoped `@allow(…)` lint suppression mask.
    allow_mask: AllowLintMask = .{},
    /// Enclosing parent `ScopeId` (`.none` for `.global_prelude`).
    parent: ScopeId = .none,
    /// Nearest enclosing `.module_scope` `ScopeId` for $O(1)$ visibility checks.
    enclosing_module: ScopeId = .none,
    /// Immediate parent `.module_scope` `ScopeId` across both inline `mod { … }` and external `mod foo;`.
    parent_module: ScopeId = .none,
    /// Owning compilation package (`PackageId`) for `pub(pkg)` visibility enforcement (`ADR-22E`).
    pkg_id: PackageId = .root,
    /// Owning top-level `DefId` (`.NONE` for prelude/file root).
    owner_def_id: DefId = .NONE,
    /// Direct owning symbol (`SymbolIndex`) for `.module_scope` (inline), `.nominal_type_scope`, `.trait_scope`, or `.fn_scope`.
    owner_symbol: SymbolIndex = .none,
    /// Source file handle where this scope resides.
    file_id: FileId = .none,
    /// Nesting depth from `.global_prelude` (`0..MAX_SCOPE_DEPTH`).
    depth: u16 = 0,
};

/// Strongly typed 32-bit index into `SymbolTable.symbols`.
pub const SymbolIndex = enum(u32) {
    /// Sentinel representing an unresolved or absent symbol (`0xFFFF_FFFF`).
    none = std.math.maxInt(u32),
    _,

    /// Wraps a raw 32-bit unsigned integer into a `SymbolIndex`.
    pub inline fn fromInt(raw_value: u32) SymbolIndex {
        return @fromBackingInt(@intCast(raw_value));
    }

    /// Extracts the underlying 32-bit unsigned integer of `self`.
    pub inline fn asInt(self: SymbolIndex) u32 {
        return @backingInt(self);
    }

    /// Returns `true` if `self` is `.none`.
    pub inline fn isNone(self: SymbolIndex) bool {
        return self == .none;
    }
};

/// Four-tier ordered visibility level of a declaration (`ADR-22E`: `private` < `pub(super)` < `pub(pkg)` < `pub`).
pub const Visibility = enum(u2) {
    /// Visible only within the defining module and its descendant submodules (`0`).
    private = 0,
    /// Visible within the immediate parent module and all of its descendant scopes (`pub(super)`, `1`).
    pub_super = 1,
    /// Visible anywhere inside the defining `PackageId` (`pub(pkg)`, `2`); excluded from `.cxi` exports.
    pub_pkg = 2,
    /// Exported publicly across packages and included in `.cxi` interface digests (`pub`, `3`).
    public = 3,

    /// Returns `true` only for unrestricted external `pub` (`Visibility.public`).
    pub inline fn isPublicOutsidePkg(self: Visibility) bool {
        return self == .public;
    }

    /// Returns `true` if `self` carries any `pub` modifier (`pub(super)`, `pub(pkg)`, or `pub`).
    pub inline fn isAnyPub(self: Visibility) bool {
        return self != .private;
    }

    /// Returns the canonical CoreX syntax spelling for `self`.
    pub inline fn asKeywordSlice(self: Visibility) []const u8 {
        return switch (self) {
            .private => "private",
            .pub_super => "pub(super)",
            .pub_pkg => "pub(pkg)",
            .public => "pub",
        };
    }

    /// Evaluates whether an item declared in `(def_mod_scope, def_pkg_id)` is accessible from `(caller_scope, caller_pkg_id)`.
    pub fn isVisibleFrom(
        self: Visibility,
        def_mod_scope: ScopeId,
        def_pkg_id: PackageId,
        caller_scope: ScopeId,
        caller_pkg_id: PackageId,
        scope_arena: *const ScopeArena,
    ) bool {
        return switch (self) {
            .public => true,
            .pub_pkg => {
                if (def_pkg_id == caller_pkg_id) return true;
                return def_mod_scope.isNone() or scope_arena.isWithinModule(caller_scope, def_mod_scope);
            },
            .pub_super => {
                if (def_pkg_id != caller_pkg_id) return false;
                if (def_mod_scope.isNone()) return true;
                const parent_mod = scope_arena.findImmediateParentModule(def_mod_scope);
                const boundary_mod = if (!parent_mod.isNone()) parent_mod else def_mod_scope;
                return scope_arena.isWithinModule(caller_scope, boundary_mod);
            },
            .private => {
                if (def_pkg_id != caller_pkg_id) return false;
                return def_mod_scope.isNone() or scope_arena.isWithinModule(caller_scope, def_mod_scope);
            },
        };
    }
};

/// Semantic classification of a resolved symbol in `SymbolTable`.
pub const SymbolKind = enum(u8) {
    /// Inline or external `mod` declaration (`0`).
    module_sym = 0,
    /// Imported `use` alias or binding (`1`).
    use_alias_sym = 1,
    /// `struct` nominal type declaration (`2`).
    struct_sym = 2,
    /// `enum` nominal type declaration (`3`).
    enum_sym = 3,
    /// `union` nominal type declaration (`4`).
    union_sym = 4,
    /// `bit_field` packed integer type declaration (`5`).
    bit_field_sym = 5,
    /// `trait` interface declaration (`6`).
    trait_sym = 6,
    /// Transparent `type Alias = Target;` declaration (`7`).
    type_alias_sym = 7,
    /// User-defined or built-in Constrained Type Group (`type G = A | ~B;`) (`8`).
    type_group_sym = 8,
    /// Nominal `type New = distinct Base;` declaration (`9`).
    distinct_type_sym = 9,
    /// Range or pattern refinement `type R = Base is low..=high;` declaration (`10`).
    refined_type_sym = 10,
    /// Generic type parameter (`[T: Bound]`) (`11`).
    type_param_sym = 11,
    /// Standalone function, method, or subscript declaration (`12`).
    fn_sym = 12,
    /// Explicit `@overload` function or `subscript` group entry (`DR-02` §1.4 & `SE-21`) (`13`).
    overload_group_sym = 13,
    /// Compile-time `const` declaration (`14`).
    const_sym = 14,
    /// Compile-time `const N: usize` generic parameter (`15`).
    const_param_sym = 15,
    /// Function, method, or closure value parameter (`16`).
    param_sym = 16,
    /// Immutable local `let` binding (`17`).
    local_let_sym = 17,
    /// Mutable local `var` binding (`18`).
    local_var_sym = 18,
    /// Variant inside an `enum` declaration (`19`).
    enum_variant_sym = 19,
    /// Field inside a `struct`, `union`, or `bit_field` declaration (`20`).
    field_sym = 20,
    /// Foreign linker `extern static [mut]` variable declaration (`21`).
    extern_static_sym = 21,
};

/// 2-byte bit-packed mask of compiler-synthesized `@derive(…)` traits (`DR-05` §2.3, `STD-01` §1 & `STD-04` §4).
pub const DeriveMask = packed struct(u16) {
    /// `@derive(Equatable)` (`fn eq(&self, other: &Self) -> bool`).
    has_equatable: bool = false,
    /// `@derive(Hash)` (`fn hash[H: Hasher](&self, state: &mut H, /)` or `fn hash(&self) -> u64`).
    has_hash: bool = false,
    /// `@derive(Debug)` (`fn fmt_debug(&self, out: &mut FmtWriter, spec: FmtSpec) -> unit!FmtError` or `debug`).
    has_debug: bool = false,
    /// `@derive(Clone)` (`fn clone(&self) -> Self`).
    has_clone: bool = false,
    /// `@derive(From)` single-field enum variant error/payload upcasting synthesis (`SE-10B`).
    has_from: bool = false,
    /// `@derive(Copy)` bitwise copy marker synthesis.
    has_copy: bool = false,
    /// `@derive(Comparable)` (`fn cmp(&self, other: &Self) -> Ordering`).
    has_comparable: bool = false,
    /// `@derive(Default)` (`fn default() -> Self`).
    has_default: bool = false,
    /// `@derive(Serialize)` (`fn serialize(&self, ser: &mut Serializer, /) -> unit!SerdeError`, `STD-04`).
    has_serialize: bool = false,
    /// `@derive(Deserialize)` (`fn deserialize(de: &mut Deserializer, /) -> Self!SerdeError`, `STD-04`).
    has_deserialize: bool = false,
    /// `@derive(Arbitrary)` (`fn arbitrary(cursor: &mut ChoiceCursor, /) -> Self!ArbitraryError`, `STD-04`).
    has_arbitrary: bool = false,
    /// Reserved spare bits (`0`).
    _reserved: u5 = 0,

    comptime {
        std.debug.assert(@sizeOf(DeriveMask) == 2);
    }

    /// Returns `true` if at least one built-in `@derive` trait is requested.
    pub inline fn hasAny(self: DeriveMask) bool {
        return (@as(u16, @bitCast(self)) != 0);
    }
};

/// 2-byte bit-packed Phase 7.6 & Phase 8 declaration attributes and item kind discriminators (`DR-22`, `DR-08`).
pub const DeclExtraFlags = packed struct(u16) {
    /// `true` if annotated with `@constructor` (`SE-22` constructor delegation).
    is_constructor: bool = false,
    /// `true` if annotated with `@builder` (`SE-22` declarative builder parameter/closure).
    is_builder: bool = false,
    /// `true` if annotated with `@builder_item` (`SE-22` builder-scoped call guard, `E0436`).
    is_builder_item: bool = false,
    /// `true` if an explicit integer argument was written in `@repr(u8..u128 / i8..i128)` (`ADR-22D`).
    has_repr_int: bool = false,
    /// `true` if declared via `subscript(…) -> T { … }` (`SE-21`).
    is_subscript: bool = false,
    /// `true` if declared via `test "…" { … }` (`SE-16`).
    is_test: bool = false,
    /// `true` if declared via `bench "…" (b: &var Bencher) { … }` (`SE-16`).
    is_bench: bool = false,
    /// `true` if the parameter list ends with C FFI variadic `...` (`ADR-22F`).
    is_variadic: bool = false,
    /// `true` if annotated with `@not_send` (`DR-08` cross-thread `!Send` marker).
    is_not_send: bool = false,
    /// `true` if annotated with `@not_sync` (`DR-08` shared-reference `!Sync` marker).
    is_not_sync: bool = false,
    /// `true` if annotated with `@thread_local` (`DR-08` / `DR-10` thread-local storage marker).
    is_thread_local: bool = false,
    /// `true` if annotated with `@trusted` (`DR-10` §2.3 safe FFI contract).
    is_trusted_ffi: bool = false,
    /// `true` if annotated with `@deprecated` (`DR-14` §2.2 API deprecation marker).
    is_deprecated: bool = false,
    /// `true` if annotated with `@noinline` or `@cold` (`STD-01` cold slow-path outline directive).
    is_noinline: bool = false,
    /// `true` if struct field is annotated with `@non_null` (`STD-01` pointer niche guarantee).
    is_non_null: bool = false,
    /// `true` if nominal struct is annotated with `@repr(transparent)` (`ADR-24C`).
    is_repr_transparent: bool = false,

    comptime {
        std.debug.assert(@sizeOf(DeclExtraFlags) == 2);
    }
};

/// Explicit `@inline` / `@inline(always)` / `@inline(never)` directive mode (`ADR-24C`).
pub const InlineAttrMode = enum(u2) {
    /// No `@inline` attribute present.
    none = 0,
    /// Bare `@inline` cross-package `.cxi` hint.
    hint = 1,
    /// `@inline(always)` forced hot-path inlining.
    always = 2,
    /// `@inline(never)` explicit outline directive.
    never = 3,
};

/// 1-byte bit-packed `@repr(…, packed: k)`, `@inline(…)`, and function-value reification flags (`DR-24`).
pub const SymbolLayoutInlineFlags = packed struct(u8) {
    /// Packed field alignment cap encoded as `log2(cap) + 1` (`0` = unpacked, `1..5` = `1|2|4|8|16`).
    packed_align_log2_plus1: u3 = 0,
    /// Parsed `@inline` mode (`none`, `hint`, `always`, `never`).
    inline_mode: InlineAttrMode = .none,
    /// `true` when a `fn_sym` is referenced as a first-class value outside direct call callee position.
    is_fn_value_reified: bool = false,
    /// `true` when `@cold` or `@noinline` appeared explicitly on this item header.
    has_cold_or_noinline_attr: bool = false,
    /// `true` when `@cold` appeared explicitly on this item header.
    is_cold_attr: bool = false,

    comptime {
        std.debug.assert(@sizeOf(SymbolLayoutInlineFlags) == 1);
    }
};

/// 1-byte bit-packed sanitizer/coverage instrumentation, field, and tuple-struct flags on `SymbolRecord` (`STD-04`, `ADR-31C`).
pub const SymbolExtraFlags = packed struct(u8) {
    /// `true` when annotated with `@no_fuzz_instrument` (`disable_sanitizer_instrumentation`).
    is_no_fuzz_instrument: bool = false,
    /// `true` when a `.field_sym` declares an inline `= DefaultExpr` initializer.
    has_field_default: bool = false,
    /// `true` when a `.field_sym` or `.enum_variant_sym` carries `@serde(…, skip: true)`.
    has_serde_skip: bool = false,
    /// `true` when a `.type_param_sym` declares an explicit `: ConstraintExpr` bound.
    has_explicit_bound: bool = false,
    /// `true` when a `.struct_sym` uses parenthesized `struct Name(…);` tuple-struct syntax (`ADR-31C`).
    is_tuple_struct: bool = false,
    /// `true` on the compiler-synthesized constructor `.fn_sym` of a tuple struct (`ADR-31C`).
    is_tuple_struct_ctor: bool = false,
    /// `true` when a trait method prototype declares `[Self: Sized]` or `[Self: Copy]` opting out of `dyn` vtables (`ADR-31B`).
    is_dyn_opted_out_self_bound: bool = false,
    /// Reserved spare bit (`0`).
    _reserved: u1 = 0,

    comptime {
        std.debug.assert(@sizeOf(SymbolExtraFlags) == 1);
    }
};

/// 1-byte bit-packed mask of valid declaration targets for an `@attribute_schema` struct (`DR-05` Section 2.2).
pub const AttrTargetMask = packed struct(u8) {
    /// Allowed on `struct` declarations (`.Struct`).
    has_struct_target: bool = false,
    /// Allowed on `enum` declarations (`.Enum`).
    has_enum_target: bool = false,
    /// Allowed on `struct`/`union`/`bit_field` fields (`.StructField` / `.Field`).
    has_field_target: bool = false,
    /// Allowed on `fn` declarations and methods (`.Fn` / `.Function`).
    has_fn_target: bool = false,
    /// Allowed on `enum` variants (`.EnumVariant` / `.Variant`).
    has_variant_target: bool = false,
    /// Allowed on function parameters (`.Param`).
    has_param_target: bool = false,
    /// Allowed on local `let` / `var` bindings (`.Local`).
    has_local_target: bool = false,
    /// Allowed on `union` declarations (`.Union`).
    has_union_target: bool = false,

    /// Unrestricted target mask used when `@attribute_schema` omits an explicit `targets` filter.
    pub const ALL: AttrTargetMask = .{
        .has_struct_target = true,
        .has_enum_target = true,
        .has_field_target = true,
        .has_fn_target = true,
        .has_variant_target = true,
        .has_param_target = true,
        .has_local_target = true,
        .has_union_target = true,
    };

    /// Returns `true` if no target bit is enabled.
    pub inline fn isEmpty(self: AttrTargetMask) bool {
        return @as(u8, @bitCast(self)) == 0;
    }
};

/// 4-byte bit-packed semantic, visibility-reachability, and lint flags attached to each `SymbolRecord`.
pub const SymbolFlags = packed struct(u32) {
    /// `true` if declared with `pub`.
    is_pub: bool = false,
    /// `true` if declared with `var` (`&var` or `var` local/parameter).
    is_mut: bool = false,
    /// `true` if referenced at least once after declaration (suppresses `W0402`).
    is_used: bool = false,
    /// `true` if annotated with `@overload` (`DR-02` Section 1.4).
    is_overload: bool = false,
    /// `true` if annotated with `@must_use` or returning `Result[T, E]` (`DR-07` Section 2.7).
    is_must_use: bool = false,
    /// `true` if annotated with `@from` for `FromError` upcasting (`DR-07` Section 2.2).
    is_from_error: bool = false,
    /// `true` if annotated with `#soa` or `@soa`.
    is_soa_annotated: bool = false,
    /// `true` if pre-populated in `.global_prelude`.
    is_builtin: bool = false,
    /// `true` if introduced via a `use` import.
    is_imported: bool = false,
    /// `true` if this type alias is a `distinct` newtype.
    is_distinct: bool = false,
    /// `true` if this type alias carries an `is` range/pattern refinement.
    is_refined: bool = false,
    /// `true` if this symbol represents a built-in or user Constrained Type Group.
    is_type_group: bool = false,
    /// `true` if this function is an `extern` or trait prototype without a body block.
    is_prototype_only: bool = false,
    /// `true` if declared with `comptime` (`comptime fn` or `comptime` parameter, `DR-05` Section 3.1).
    is_comptime: bool = false,
    /// `true` if annotated with `@attribute_schema` (`DR-05` Section 2.2).
    is_attribute_schema: bool = false,
    /// `true` if declared with `extern` or `@extern` (`DR-05` Section 3.1).
    is_extern: bool = false,
    /// `true` if mutated or `&mut`/`&out` borrowed after initialization (`W0405` pre-wire).
    is_mutated: bool = false,
    /// `true` if referenced from `parentModule(def_mod)` or its descendants outside `def_mod` (`W0406`).
    has_parent_mod_ref: bool = false,
    /// `true` if referenced from a module in `pkg_id` outside `parentModule(def_mod)` (`W0406`).
    has_pkg_wide_ref: bool = false,
    /// `true` when this `.use_alias_sym` was expanded from a `use prefix.*;` glob import (`W0404`).
    is_glob_use_alias: bool = false,
    /// `true` when this local binding originated from a struct pattern field shorthand (`Point { y }`, `W0402`).
    is_shorthand_field_pat: bool = false,
    /// Leading modifier on a shorthand `.field_pat` (`0 = none`, `1 = var`, `2 = &`, `3 = &mut`).
    shorthand_field_mod: u2 = 0,
    /// Byte distance `decl_span.start_byte - field_pat_start_byte` when `shorthand_field_mod != 0`.
    shorthand_lead_bytes: u7 = 0,
    /// `true` if annotated with `@interior_mutable` (`SW-037`).
    is_interior_mutable: bool = false,
    /// `true` if pruned by a false `@cfg(…)` predicate during module signature resolution (`SE-18`).
    is_cfg_disabled: bool = false,
};

/// 2-byte bit-packed Phase 6 contract, safety, and FFI attributes attached to `SymbolRecord` (`DR-17`, `DR-20`).
pub const DeclContractFlags = packed struct(u16) {
    /// `true` if annotated with `@no_alloc` (`DR-17` §2.2).
    is_no_alloc: bool = false,
    /// `true` if annotated with `@no_panic` (`DR-17` §2.2).
    is_no_panic: bool = false,
    /// `true` if annotated with `@no_block` (`DR-17` §2.2).
    is_no_block: bool = false,
    /// `true` if annotated with `@linear` (`DR-06` §1.2 Tier 3).
    is_linear: bool = false,
    /// `true` if annotated with `@zero_pad` (`DR-20` `D-01`).
    is_zero_pad: bool = false,
    /// `true` if annotated with `@secret` (`DR-20` `D-02`, Seam #1).
    is_secret: bool = false,
    /// `true` if annotated with `@std_cap_boundary` (`DR-17` §2.3).
    is_std_cap_boundary: bool = false,
    /// `true` if annotated with `@export`.
    is_export: bool = false,
    /// `true` if annotated with `@link_name(…)`.
    has_link_name: bool = false,
    /// `true` if annotated with `@link_section(…)`.
    has_link_section: bool = false,
    /// `true` if annotated with `@max_stack(…)` (`DR-17` §3.2).
    has_max_stack: bool = false,
    /// `true` if annotated with `@local` (`DR-06` §1.2 non-escaping borrow).
    is_local_only: bool = false,
    /// `true` if annotated with `@ifunc` (`DR-17` §4.2 Gate C indirect resolver).
    is_ifunc: bool = false,
    /// `true` if annotated with `@repr(C)` or `@repr(c)`.
    is_repr_c: bool = false,
    /// `true` if annotated with `@packed` or `@repr(packed)`.
    is_packed: bool = false,
    /// `true` if annotated with `@cache_aligned` (`DR-20` `D-10A`).
    is_cache_aligned: bool = false,

    comptime {
        std.debug.assert(@sizeOf(DeclContractFlags) == 2);
    }
};

/// Canonical 12-bit inferred capability/effect bits (`DR-17` §2.1) for `@std_cap_boundary` masks.
pub const CapabilityBits = struct {
    /// Filesystem I/O capability (`bit 0`).
    pub const FS: u16 = 1 << 0;
    /// Network socket I/O capability (`bit 1`).
    pub const NET: u16 = 1 << 1;
    /// Environment variable, `argv`, or host metadata capability (`bit 2`).
    pub const ENV: u16 = 1 << 2;
    /// Child process, signal, or OS thread spawn capability (`bit 3`).
    pub const PROCESS: u16 = 1 << 3;
    /// Foreign function interface or linker symbol capability (`bit 4`).
    pub const FFI: u16 = 1 << 4;
    /// Raw pointer dereference, pointer offset, `union`, or `asm` capability (`bit 5`).
    pub const UNSAFE_OP: u16 = 1 << 5;
    /// Dynamic heap allocation capability (`bit 6`; `@no_alloc` forbids this bit).
    pub const ALLOC: u16 = 1 << 6;
    /// Unrecoverable trap / panic capability (`bit 7`; `@no_panic` forbids this bit).
    pub const MAY_PANIC: u16 = 1 << 7;
    /// Direct host clock capability (`bit 8`).
    pub const CLOCK: u16 = 1 << 8;
    /// Direct host OS entropy / CSPRNG capability (`bit 9`).
    pub const ENTROPY: u16 = 1 << 9;
    /// Blocking synchronization or sleep capability (`bit 10`; `@no_block` forbids blocking bits).
    pub const BLOCKING_SYNC: u16 = 1 << 10;
    /// Unconstrained dynamic `fn(…)` or `dyn Trait` dispatch capability (`bit 11`).
    pub const INDIRECT_OPAQUE: u16 = 1 << 11;
    /// Alias for `ALLOC` (`1 << 6`).
    pub const HEAP_ALLOC: u16 = ALLOC;
    /// Alias for `BLOCKING_SYNC` (`1 << 10`).
    pub const IO_ASYNC: u16 = BLOCKING_SYNC;
    /// Alias for `FS` (`1 << 0`).
    pub const IO_FS: u16 = FS;
    /// Alias for `NET` (`1 << 1`).
    pub const IO_NET: u16 = NET;
    /// Alias for `PROCESS` (`1 << 3`).
    pub const THREAD_SPAWN: u16 = PROCESS;
    /// Composite mask for `FFI | UNSAFE_OP` (`0x0030`).
    pub const FFI_UNSAFE: u16 = FFI | UNSAFE_OP;
    /// Composite mask for `CLOCK | ENTROPY` (`0x0300`).
    pub const CLOCK_ENTROPY: u16 = CLOCK | ENTROPY;
    /// Canonical 8-capability supply-chain/OS mask recorded in `corex.lock` (`0x033F`).
    pub const LOCKFILE_CAP_BITS: u16 = FS | NET | ENV | PROCESS | FFI | UNSAFE_OP | CLOCK | ENTROPY;
};

/// Complete metadata record for a symbol registered in `SymbolTable`.
pub const SymbolRecord = struct {
    /// Interned identifier handle (`SymbolId`).
    name: SymbolId,
    /// Borrowed UTF-8 slice for `name` from `StringInterner`.
    name_text: []const u8,
    /// Semantic kind of this symbol.
    kind: SymbolKind,
    /// Disjoint namespace (`type_ns`, `value_ns`, `const_ns`) owning this symbol.
    namespace: Namespace,
    /// Four-tier visibility (`private`, `pub_super`, `pub_pkg`, `public`).
    visibility: Visibility,
    /// Bit-packed attribute and usage flags.
    flags: SymbolFlags = .{},
    /// Phase 7.6 `@constructor`, `@builder`, `@builder_item`, `subscript`/`test`/`bench`, and variadic flags.
    extra_flags: DeclExtraFlags = .{},
    /// Enclosing `ScopeId` where this symbol is registered.
    scope_id: ScopeId,
    /// Associated top-level `DefId` (`.NONE` for locals, nested methods, and built-ins).
    def_id: DefId = .NONE,
    /// Enclosing top-level `DefId` owning a `@derive` or `impl` member symbol (`.NONE` otherwise).
    owner_def_id: DefId = .NONE,
    /// AST node index of the declaration (`.none` for built-ins).
    ast_node: NodeIndex = .none,
    /// CST node index of the declaration (`.none` for built-ins).
    cst_node: CstNodeIndex = .none,
    /// Exact source span of the symbol's identifier token.
    decl_span: Span = .{ .file_id = .none, .start_byte = 0, .end_byte = 0 },
    /// Canonical `TypeId` assigned to this symbol (`TypeId.err_ty` until resolved).
    type_id: TypeId = .err_ty,
    /// Target `SymbolIndex` (for `use_alias_sym`) or overload set index (for `overload_group_sym`).
    target_symbol: SymbolIndex = .none,
    /// Member/child `ScopeId` owned by this symbol (for `module_sym`, `struct_sym`, `enum_sym`, `trait_sym`).
    target_scope: ScopeId = .none,
    /// Ordinal index of a field, variant, or parameter within its parent container (`0`-based).
    member_ordinal: u16 = 0,
    /// Bit width for `bit_field` members (`0` for standard fields).
    bit_width: u16 = 0,
    /// Bitmask of `comptime`-qualified value parameters (`bit i == 1` when parameter `i` is `comptime`).
    is_comptime_param_mask: u64 = 0,
    /// Parsed `@derive(Equatable, Comparable, Hash, Debug, Clone, Default, From, Copy)` bitmask on nominal items.
    derive_mask: DeriveMask = .{},
    /// Allowed declaration target bitmask when `flags.is_attribute_schema` is `true`.
    attr_target_mask: AttrTargetMask = .{},
    /// Phase 6 contract, ownership, secret, zero-pad, and FFI flags (`DR-17`, `DR-20`).
    contract_flags: DeclContractFlags = .{},
    /// Explicit stack frame budget in bytes when `contract_flags.has_max_stack` is `true` (`@max_stack(N)`).
    max_stack_bytes: u32 = 0,
    /// Capability bits explicitly emitted at an `@std_cap_boundary` (`DR-17` §2.3).
    cap_emits_mask: u16 = 0,
    /// Capability bits explicitly cleared/trusted at an `@std_cap_boundary` (`DR-17` §2.3).
    cap_clears_mask: u16 = 0,
    /// Interned section name when `contract_flags.has_link_section` is `true` (`@link_section("…")`).
    link_section_name: []const u8 = "",
    /// Interned external symbol name when `contract_flags.has_link_name` is `true` (`@link_name("…")`).
    link_name_text: []const u8 = "",
    /// Explicit discriminant width in bits on `@repr(C)` or integer-backed `enum` declarations (`0` = default).
    repr_tag_bits: u8 = 0,
    /// Explicit power-of-two alignment encoded as `log2(align) + 1` (`0` = default).
    explicit_align_log2_plus1: u8 = 0,
    /// `true` if the declaration (or an enclosing `impl`) carries at least one `@cfg(…)` attribute (`SE-18`).
    has_cfg_attr: bool = false,
    /// `true` if this method symbol was synthesized automatically by `@derive(…)`.
    is_derived: bool = false,
    /// Packed alignment cap (`packed: 1|2|4|8|16`), `@inline` mode, and `fn` value reification flags (`DR-24`).
    layout_inline_flags: SymbolLayoutInlineFlags = .{},
    /// Sanitizer/fuzzer instrumentation directives (`@no_fuzz_instrument`, `STD-04`).
    sym_extra_flags: SymbolExtraFlags = .{},
    /// LSB-first bit offset for `bit_field` `.field_sym` members accounting for `_: W = Val` padding (`ADR-31C`).
    bit_offset: u16 = 0,
    /// Optional enclosing `impl` CST node carrying `@cfg(…)` (`CstNodeIndex.none` when absent).
    enclosing_cfg_cst: CstNodeIndex = .none,

    comptime {
        std.debug.assert(@sizeOf(SymbolRecord) <= 144);
    }

    /// Returns the packed field alignment cap in bytes (`1 | 2 | 4 | 8 | 16`), or `0` when unpacked.
    pub inline fn packedCapBytes(self: *const SymbolRecord) u32 {
        if (self.layout_inline_flags.packed_align_log2_plus1 > 0) {
            return @as(u32, 1) << @intCast(self.layout_inline_flags.packed_align_log2_plus1 - 1);
        }
        return if (self.contract_flags.is_packed) 1 else 0;
    }

    /// Returns the explicit `@inline` mode (`none`, `hint`, `always`, `never`).
    pub inline fn inlineMode(self: *const SymbolRecord) InlineAttrMode {
        return self.layout_inline_flags.inline_mode;
    }

    /// Returns `true` when this function was coerced or referenced as a first-class function value.
    pub inline fn isFnValueReified(self: *const SymbolRecord) bool {
        return self.layout_inline_flags.is_fn_value_reified;
    }

    /// Returns `true` when annotated with `@repr(transparent)`.
    pub inline fn isReprTransparent(self: *const SymbolRecord) bool {
        return self.extra_flags.is_repr_transparent;
    }

    /// Returns `true` when annotated with `@cold`.
    pub inline fn isCold(self: *const SymbolRecord) bool {
        return self.layout_inline_flags.is_cold_attr;
    }
};

/// Target operating-system selector evaluated inside `@cfg(target.os == .Linux)` (`SE-18`).
pub const CfgOs = enum(u8) {
    /// Linux (`ELF64`).
    linux = 0,
    /// Apple macOS (`Mach-O`).
    macos = 1,
    /// Microsoft Windows (`PE/COFF`).
    windows = 2,
    /// WebAssembly System Interface (`WASI`).
    wasi = 3,
    /// Bare-metal freestanding target (`no_os`).
    freestanding = 4,
};

/// Target CPU architecture selector evaluated inside `@cfg(target.arch == .X86_64)` (`SE-18`).
pub const CfgArch = enum(u8) {
    /// 64-bit x86 (`AMD64` / `Intel 64`).
    x86_64 = 0,
    /// 64-bit ARM (`ARMv8-A` / Apple Silicon).
    aarch64 = 1,
    /// 32-bit WebAssembly (`wasm32`).
    wasm32 = 2,
    /// 64-bit RISC-V (`riscv64`).
    riscv64 = 3,
};

/// Target ABI environment selector evaluated inside `@cfg(target.abi == .Gnu)` (`SE-18`).
pub const CfgAbi = enum(u8) {
    /// System V / GNU C ABI (`gnu`).
    gnu = 0,
    /// Microsoft Visual C++ x64 / ARM64 ABI (`msvc`).
    msvc = 1,
    /// Static `musl` C ABI (`musl`).
    musl = 2,
    /// Apple Darwin ABI (`apple`).
    apple = 3,
    /// WebAssembly WASI Preview 1 ABI (`wasi`).
    wasi = 4,
    /// Bare-metal freestanding ABI (`none`).
    none = 5,
};

/// Target byte-order selector evaluated inside `@cfg(target.endian == .Little)` (`SE-18`).
pub const CfgEndian = enum(u8) {
    /// Little-endian byte order (`x86_64`, `aarch64`, `wasm32`).
    little = 0,
    /// Big-endian byte order.
    big = 1,
};

/// Compile-time `@cfg(expr)` target and build-mode evaluation context (`DR-22` `SE-18`).
pub const CfgEnv = struct {
    /// Active target operating system.
    os: CfgOs = defaultHostOs(),
    /// Active target CPU architecture.
    arch: CfgArch = defaultHostArch(),
    /// Active target C ABI flavor.
    abi: CfgAbi = defaultHostAbi(),
    /// Active target byte endianness.
    endian: CfgEndian = .little,
    /// Active target pointer bit width (`64` or `32`).
    ptr_width: u16 = 64,
    /// `true` in debug / development builds (`cfg.debug`).
    is_debug: bool = true,
    /// `true` when compiling `test` / `bench` blocks (`cfg.test_mode`).
    is_test_mode: bool = true,
    /// `true` in deterministic simulation mode (`cfg.sim_mode`).
    is_sim_mode: bool = false,
    /// `true` under coverage-guided fuzzing (`cfg.fuzz_mode`).
    is_fuzz_mode: bool = false,
    /// Enabled package feature names (`cfg.feature.<name>`).
    enabled_features: []const []const u8 = &.{},
    /// Optional declared package feature allowlist from `corex.toml`; undeclared names emit `E0435` when set.
    declared_features: ?[]const []const u8 = null,
    /// Optional pre-built $O(1)$ enabled feature set overriding slice-based lookup.
    enabled_feature_set: ?*const std.StringHashMapUnmanaged(void) = null,
    /// Optional pre-built $O(1)$ declared feature set overriding slice-based lookup.
    declared_feature_set: ?*const std.StringHashMapUnmanaged(void) = null,
    /// Additional enabled CPU feature strings queried by `target.cpu_has("…")`.
    enabled_cpu_features: []const []const u8 = &.{},
    /// Owning `PackageId` when bound to a multi-package `SymbolTable` (`PackageId.root` by default).
    owner_pkg_id: PackageId = .root,
    /// Optional read-only `SymbolTable` supplying per-`PackageId` declared/enabled feature sets (`E0435`).
    sym_table_features: ?*const SymbolTable = null,

    /// Returns the host `CfgOs` inferred at Stage 0 compile time.
    pub fn defaultHostOs() CfgOs {
        return switch (builtin.os.tag) {
            .linux => .linux,
            .macos => .macos,
            .windows => .windows,
            .wasi => .wasi,
            .freestanding => .freestanding,
            else => .linux,
        };
    }

    /// Returns the host `CfgArch` inferred at Stage 0 compile time.
    pub fn defaultHostArch() CfgArch {
        return switch (builtin.cpu.arch) {
            .x86_64 => .x86_64,
            .aarch64 => .aarch64,
            .wasm32 => .wasm32,
            else => .x86_64,
        };
    }

    /// Returns the default `CfgAbi` matching `defaultHostOs()`.
    pub fn defaultHostAbi() CfgAbi {
        return switch (builtin.os.tag) {
            .windows => .msvc,
            .macos => .apple,
            .wasi => .wasi,
            .freestanding => .none,
            else => .gnu,
        };
    }

    /// Constructs a `CfgEnv` synchronized with `spec` and `is_including_tests`.
    pub fn fromTargetSpec(spec: codegen_abi.TargetSpec, is_including_tests: bool) CfgEnv {
        return .{
            .os = switch (spec.os) {
                .linux => .linux,
                .macos => .macos,
                .windows => .windows,
                .wasi => .wasi,
                .freestanding => .freestanding,
            },
            .arch = switch (spec.arch) {
                .x86_64 => .x86_64,
                .aarch64 => .aarch64,
                .wasm32 => .wasm32,
            },
            .abi = switch (spec.abi) {
                .gnu => .gnu,
                .msvc => .msvc,
                .musl => .musl,
                .apple => .apple,
                .wasi => .wasi,
                .none => .none,
            },
            .endian = .little,
            .ptr_width = @as(u16, spec.ptrBytes()) * 8,
            .is_test_mode = is_including_tests,
        };
    }
};

/// Bit-packed 32-bit FFI boundary SAST contract for a single `extern` function parameter (`DR-10` §2.3).
pub const FfiParamContract = packed struct(u32) {
    /// `true` if annotated with `@slice_len(param_ident)` (`len * sizeof(T)` spatial bound).
    has_slice_len: bool = false,
    /// `true` if annotated with `@byte_len(param_ident)` (raw byte-length spatial bound).
    has_byte_len: bool = false,
    /// Zero-based ordinal of the paired integer length parameter when `has_slice_len` or `has_byte_len` is `true`.
    len_param_ordinal: u8 = 0,
    /// `true` if annotated with `@null_terminated` (`E0308` NUL-termination proof required).
    is_null_terminated: bool = false,
    /// `true` if annotated with `@consumes` (transfers linear ownership / frees pointer, `E0310` / `E0301`).
    is_consumes: bool = false,
    /// `true` if annotated with `@escapes` (forbids stack/local-region pointers, `E0306`).
    is_escapes: bool = false,
    /// `true` if annotated with `@borrowed` (non-escaping foreign borrow).
    is_borrowed: bool = false,
    /// `true` if annotated with `@out_param` (permits `&raw mut uninit` and marks initialized on return).
    is_out_param: bool = false,
    /// `true` if annotated with `@may_be_null` (permits nullable pointer arguments; formal param starts `maybe_null`).
    is_may_be_null: bool = false,
    /// `true` if annotated with `@non_null` (explicitly forbids `maybe_null` pointers, `E0311`).
    is_non_null: bool = false,
    /// Reserved zero padding (`0`).
    reserved: u15 = 0,

    comptime {
        std.debug.assert(@sizeOf(FfiParamContract) == 4);
    }
};

/// Sparse FFI linkage and SAST contract metadata stored in `SymbolTable.ffi_contracts` (`0` overhead on pure `.cx`).
pub const FfiFnContract = struct {
    /// `true` if annotated with `@trusted` (safe to call/read outside `unsafe { … }`, still emits `.ffi`).
    is_trusted: bool = false,
    /// `true` if annotated with `@thread_local` on an `extern static` variable.
    is_thread_local: bool = false,
    /// `true` if declared inside `unsafe extern { … }` or with explicit `unsafe`.
    is_unsafe_extern: bool = false,
    /// `true` if return value is annotated with `@owned_by_caller` (linear leak obligation, `E0304`).
    is_ret_owned_by_caller: bool = false,
    /// `true` if return pointer is annotated with `@may_be_null` (unchecked deref/use emits `E0311`).
    is_ret_may_be_null: bool = false,
    /// `true` if return pointer is annotated with `@non_null`.
    is_ret_non_null: bool = false,
    /// `true` if return pointer is annotated with `@null_terminated` (satisfies downstream `E0308`).
    is_ret_null_terminated: bool = false,
    /// Expected `@consumes` deallocator `SymbolIndex` resolved from `@free_with(fn_ident)` (`.none` when unconstrained).
    ret_free_with_sym: SymbolIndex = .none,
    /// Interned ABI string literal (e.g., `"C"`, `"system"`, `"C-unwind"`, `"wasm"`, `.empty` for default `"C"`).
    abi_name: SymbolId = .empty,
    /// Interned Wasm host import module name from `@wasm_import("mod", "name")` (`.empty` when absent).
    wasm_import_module: SymbolId = .empty,
    /// Interned Wasm host import symbol name from `@wasm_import("mod", "name")` (`.empty` when absent).
    wasm_import_name: SymbolId = .empty,
    /// Interned Wasm export name from `@wasm_export("name")` (`.empty` when absent).
    wasm_export_name: SymbolId = .empty,
    /// Interned native library link directive from `@link_lib("name")` (`.empty` when absent).
    link_lib_name: SymbolId = .empty,
    /// Owned per-parameter FFI contract slice indexed by fixed parameter ordinal (`&.{}` when none).
    param_contracts: []FfiParamContract = &.{},
};

/// Strongly typed callback invoked when `@c_import("header.h")` is evaluated on an uncached header path.
pub const CImportModuleLoader = *const fn (
    sym_table: *SymbolTable,
    interner: *StringInterner,
    caller_file_id: FileId,
    header_path: []const u8,
    diagnostic_sink: ?*DiagnosticSink,
) anyerror!SymbolIndex;

/// Per-parameter metadata stored on `SymbolTable` for parameter zones, defaults, and builders (`SE-07`, `SE-11`, `SE-22`).
pub const FnParamSpec = struct {
    /// Interned parameter identifier (`SymbolId.empty` for unnamed or variadic parameters).
    name: SymbolId = .empty,
    /// Borrowed UTF-8 slice for `name` from `StringInterner`.
    name_text: []const u8 = "",
    /// `true` when this parameter declares `= DefaultExpr`.
    has_default: bool = false,
    /// AST node index of `DefaultExpr` inside `decl_file_id`'s `AstArena` (`.none` when `!has_default`).
    default_ast_node: NodeIndex = .none,
    /// Owning source file `FileId` containing `default_ast_node`.
    decl_file_id: FileId = .none,
    /// Enclosing top-level `DefId` owning this function or method declaration.
    owner_def_id: DefId = .NONE,
    /// Principal `TypeId` synthesized for `default_ast_node` (`TypeId.err_ty` until checked).
    default_type_id: TypeId = .err_ty,
    /// `true` when referenced by a subsequent parameter's `default_ast_node` (`SE-07`, suppresses `W0402`).
    is_used_by_default: bool = false,
    /// `true` when declared before PEP 570 `/` positional-only separator (`SE-11`, `E0428`).
    is_positional_only: bool = false,
    /// `true` when declared after PEP 3102 `*` keyword-only separator (`SE-11`, `E0429`).
    is_keyword_only: bool = false,
    /// `true` when this entry represents a trailing C variadic `...` parameter (`ADR-22F`).
    is_variadic: bool = false,
    /// `true` when declared with `var x: T` local-rebindable value parameter mutability (`ADR-22B`).
    is_local_var: bool = false,
    /// `true` when annotated with `@builder` (`SE-22` declarative closure builder parameter).
    is_builder: bool = false,
    /// `true` when default expression is `@caller_location()` (`SE-18`).
    is_caller_location_default: bool = false,
};

/// Result of extracting CST parameter-zone, mutability, builder, and variadic metadata from an item signature.
pub const ExtractedFnParams = struct {
    /// Heap-allocated `FnParamSpec` slice owned by caller.
    specs: []FnParamSpec,
    /// `true` when the parameter list ends with C variadic `...` (`ADR-22F`).
    is_variadic: bool = false,
};

/// Pass-1 revision-invariant $O(1)$ lookup key identifying an `impl`, `@derive`, or tuple-ctor method across Early-Cutoff re-collections.
pub const ImplMethodLookupKey = struct {
    /// Enclosing `impl` block or nominal type `DefId.asInt()`.
    owner_def_raw: u32,
    /// Interned method identifier `SymbolId.asInt()`.
    name_raw: u32,
    /// Multi-target `impl T_0 | T_1` target ordinal (`0` for single-target `impl`s and `@derive` methods).
    target_ord: u16,
    /// Zero-based source declaration rank among `@overload` siblings sharing `(owner_def_raw, target_ord, name_raw)`.
    overload_rank: u16,
};

/// Per-generic-parameter metadata stored on `SymbolTable` for generic defaults (`SE-10`).
pub const GenericParamSpec = struct {
    /// Interned generic parameter identifier (`T` or `N`).
    name: SymbolId = .empty,
    /// Borrowed UTF-8 slice for `name` from `StringInterner`.
    name_text: []const u8 = "",
    /// `true` when declared with `const` (`const N: usize = 8`).
    is_const: bool = false,
    /// `true` when this generic parameter declares `= DefaultType` or `= DefaultExpr`.
    has_default: bool = false,
    /// `true` when this generic parameter declares an explicit `: ConstraintExpr` or `: Type` bound.
    has_explicit_bound: bool = false,
    /// Resolved default `TypeId` for type parameters (`TypeId.err_ty` until resolved).
    default_type_id: TypeId = .err_ty,
    /// Interned trailing type identifier of `= DefaultType` when syntactically named (`SymbolId.empty` otherwise).
    default_type_sym: SymbolId = .empty,
    /// AST node index of the default type or const expression inside `decl_file_id` (`.none` when `!has_default`).
    default_ast_node: NodeIndex = .none,
    /// Deterministic structural hash of the raw default CST tokens (`0` when `!has_default`).
    default_syntax_hash: u64 = 0,
};

/// Explicit `@overload` function or `subscript` group tracking all member `fn_sym` symbols in a scope (`DR-02`).
pub const OverloadSet = struct {
    /// Shared function identifier (`SymbolId`).
    name: SymbolId,
    /// Defining `ScopeId`.
    scope_id: ScopeId,
    /// Contiguous list of overloaded `fn_sym` `SymbolIndex` handles in declaration order.
    members: std.ArrayListUnmanaged(SymbolIndex) = .empty,

    /// Releases the member list back to `allocator`.
    pub fn deinit(self: *OverloadSet, allocator: std.mem.Allocator) void {
        self.members.deinit(allocator);
        self.* = undefined;
    }
};

/// Unresolved deferred `use` import item queued during Pass 1 for Pass 2 resolution.
pub const PendingUseImport = struct {
    /// Enclosing module `ScopeId` where `use` appeared.
    module_scope: ScopeId,
    /// Source file handle containing the `use` declaration.
    file_id: FileId,
    /// Top-level `DefId` of the `use` declaration.
    def_id: DefId,
    /// Four-tier re-export visibility (`private`, `pub(super)`, `pub(pkg)`, `pub`) on `use`.
    visibility: Visibility = .private,
    /// AST node index of the `use_decl`.
    ast_node: NodeIndex,
    /// CST node index of the `use_item`.
    cst_node: CstNodeIndex,
};

/// Result of looking up a symbol with visibility verification.
pub const LookupResult = union(enum) {
    /// Symbol was found and is accessible from the caller's scope.
    found: SymbolIndex,
    /// Symbol exists but violates module/package visibility from the caller's scope (`E0409`/`E0433`).
    private_error: SymbolIndex,
    /// No matching symbol exists in the requested namespace(s).
    not_found,
};

/// Recognized built-in declaration header attribute selector for `extractItemHeaderMetadataValidated`.
const HeaderAttrKind = enum(u8) {
    /// `@align(N)` explicit power-of-two byte alignment attribute.
    align_attr,
    /// `@allow(…)` scoped lint suppression attribute.
    allow_attr,
    /// `@attribute_schema` target-constrained schema struct attribute.
    attribute_schema,
    /// `@builder` declarative builder closure/parameter attribute (`SE-22`).
    builder,
    /// `@builder_item` builder-scoped call guard attribute (`SE-22`, `E0436`).
    builder_item,
    /// `@cache_aligned` target L1/L2 cache-line alignment attribute (`DR-20` `D-10A`).
    cache_aligned,
    /// `@cold` cold slow-path outline attribute (`STD-01`).
    cold,
    /// `@constructor` primary/secondary constructor attribute (`SE-22`).
    constructor,
    /// `@deprecated` API deprecation and migration template attribute (`DR-14` §2.2).
    deprecated,
    /// `@derive(Equatable, Comparable, Hash, Debug, Clone, Default, From, Copy)` trait synthesis attribute.
    derive,
    /// `@export` symbol export attribute.
    export_attr,
    /// `@extern` foreign symbol linkage attribute.
    extern_attr,
    /// `@fix_inline("…")` non-deprecated upgrade template attribute (`DR-14` §2.2).
    fix_inline,
    /// `@from` `FromError` upcasting constructor attribute.
    from,
    /// `@ifunc` forbidden indirect function resolver attribute (`E0327`).
    ifunc,
    /// `@inline`, `@inline(always)`, or `@inline(never)` inlining directive (`ADR-24C`).
    inline_attr,
    /// `@interior_mutable` stdlib interior-mutability cell marker (`SW-037`).
    interior_mutable,
    /// `@linear` Tier 3 must-consume ownership attribute (`DR-06`).
    linear,
    /// `@link(name: "…", section: "…")` consolidated symbol linkage attribute (`ADR-24C`).
    link,
    /// `@link_lib("…")` native library link directive attribute (`DR-10`).
    link_lib,
    /// Retired `@link_name(…)` attribute (`E0239`).
    link_name,
    /// Retired `@link_section(…)` attribute (`E0239`, `E0327` checked).
    link_section,
    /// `@local` non-escaping borrow attribute (`DR-06`).
    local,
    /// `@max_stack(N)` static stack frame byte budget attribute (`DR-17`).
    max_stack,
    /// `@must_use` unused-result warning attribute (`DR-07`).
    must_use,
    /// `@no_alloc` heap-allocation-free effect contract (`DR-17`).
    no_alloc,
    /// `@no_block` non-blocking effect contract (`DR-17`).
    no_block,
    /// `@no_fuzz_instrument` sanitizer coverage opt-out attribute (`STD-04` §3).
    no_fuzz_instrument,
    /// `@no_panic` panic-free effect contract (`DR-17`).
    no_panic,
    /// Retired `@noalloc` spelling emitting `E0225` with `@no_alloc` fix (`ADR-22D`).
    noalloc,
    /// `@noinline` explicit inlining prohibition attribute (`STD-01`).
    noinline_attr,
    /// `@not_send` negative concurrency marker (`DR-08` `!Send`).
    not_send,
    /// `@not_sync` negative concurrency marker (`DR-08` `!Sync`).
    not_sync,
    /// `@overload` explicit function overload group attribute (`DR-02`).
    overload,
    /// Retired `@packed` attribute (`E0239`).
    packed_attr,
    /// `@repr(…)` consolidated layout, alignment, packing, and zero-padding attribute (`ADR-24C`).
    repr,
    /// Retired `@repr_c` attribute (`E0239`).
    repr_c,
    /// `@secret` constant-time / wire-redacted taint attribute (`DR-20`).
    secret,
    /// `@soa` Structure-of-Arrays layout attribute.
    soa,
    /// `@std_cap_boundary(…)` stdlib capability boundary attribute (`DR-17`).
    std_cap_boundary,
    /// `@thread_local` foreign thread-local static storage attribute (`DR-10`).
    thread_local,
    /// `@trusted` safe-callable FFI contract attribute (`DR-10` §2.3).
    trusted,
    /// `@wasm_export("name")` WebAssembly module export attribute (`DR-10`).
    wasm_export,
    /// `@wasm_import("mod", "name")` WebAssembly host import attribute (`DR-10`).
    wasm_import,
    /// `@zero_pad` deterministic padding zeroing attribute (`DR-20`).
    zero_pad,
};

/// Descriptor for a built-in `cx.meta` reflection mirror type stub (`DR-05` §3.3 & `DR-21`).
const CxMetaMirrorStub = struct {
    /// Canonical `PascalCase` reflection mirror type name.
    name: []const u8,
    /// Nominal symbol kind (`.struct_sym` or `.enum_sym`).
    kind: SymbolKind,
};

/// Paired AST/CST node handles for a function-like item (`.fn_decl`, `.subscript_decl`, `.test_decl`, `.bench_decl`).
pub const FnDeclSyntaxHandle = struct {
    /// Lowered AST node index.
    ast_node: NodeIndex,
    /// Lossless CST node index.
    cst_node: CstNodeIndex,
};

/// Zero-padding 8-byte key binding `(caller_pkg, alias_sym)` in `SymbolTable.package_dep_scopes`.
pub const PkgDepKey = extern struct {
    /// Importing caller package handle.
    caller_pkg: PackageId,
    /// Explicit zero padding guaranteeing unique C-ABI byte representation (`std.AutoHashMapUnmanaged`-safe).
    _pad: u16 = 0,
    /// Interned `snake_case` dependency alias identifier.
    alias_sym: SymbolId,

    comptime {
        std.debug.assert(@sizeOf(PkgDepKey) == 8);
        std.debug.assert(std.meta.hasUniqueRepresentation(PkgDepKey));
    }
};

/// Zero-padding 8-byte key binding `(pkg_id, feature_sym)` in `SymbolTable.package_declared_features`.
pub const PkgFeatureKey = extern struct {
    /// Owning package handle.
    pkg_id: PackageId,
    /// Explicit zero padding guaranteeing unique C-ABI byte representation (`std.AutoHashMapUnmanaged`-safe).
    _pad: u16 = 0,
    /// Interned feature flag name (`SymbolId`).
    feature_sym: SymbolId,

    comptime {
        std.debug.assert(@sizeOf(PkgFeatureKey) == 8);
        std.debug.assert(std.meta.hasUniqueRepresentation(PkgFeatureKey));
    }
};

/// Per-`PackageId` identity and SemVer origin record for `E0012` diagnostics and multi-package mangling.
pub const PackageIdentityMeta = struct {
    /// Assigned `PackageId`.
    pkg_id: PackageId,
    /// Canonical `kebab-case` package name (`SymbolId`, e.g., `"corex-http"`).
    canonical_name_sym: SymbolId,
    /// Borrowed canonical package name (`"corex-http"`).
    canonical_name: []const u8,
    /// Borrowed formatted SemVer text (`"1.8.0"`, interned in `StringInterner`).
    version_text: []const u8,
    /// Default `snake_case` display alias (`"corex_http"`).
    display_alias: []const u8 = "",
    /// Root `FileId` (`src/root.cx` or `src/main.cx`) of this package.
    root_file_id: FileId = .none,
};

/// Extracted metadata for a single `@cfg`-active `use "<spec>" as <snake_alias>;` item (`DR-11` §2.1).
pub const InlineUseImport = struct {
    /// Source file containing the inline import.
    file_id: FileId,
    /// Unquoted `<url_or_registry_spec>` slice allocated in caller's allocator.
    spec_text: []const u8,
    /// Interned `<snake_alias>` `SymbolId`.
    alias_sym: SymbolId,
    /// Borrowed `<snake_alias>` slice from `interner`.
    alias_text: []const u8,
    /// Re-export visibility (`private`, `pub_super`, `pub_pkg`, `public`).
    visibility: Visibility,
    /// Byte span of the string literal token.
    spec_span: Span,
    /// Byte span of the full `use` item.
    decl_span: Span,
    /// `true` if the enclosing item carries any `@cfg(…)` attribute.
    is_cfg_conditional: bool = false,
};

/// Dormant capability scan result over `@cfg`-disabled CST subtrees in a file (`DR-17` §3.1).
pub const InactiveCfgCapScan = struct {
    /// Raw 12-bit capability mask (`CapabilityBits`) found inside any `@cfg`-disabled subtree.
    all_inactive_caps_bits: u16 = 0,
    /// Raw 12-bit capability mask (`CapabilityBits`) found inside `@cfg`-disabled `pub` items/impls/bodies.
    pub_inactive_caps_bits: u16 = 0,
    /// Raw 12-bit capability mask (`CapabilityBits`) found on `@cfg`-disabled exported/linked items.
    link_ambient_inactive_caps_bits: u16 = 0,
    /// `true` when at least one `pub` declaration or member inside this file is `@cfg`-disabled.
    has_pub_inactive_cfg_items: bool = false,
    /// Span of the first capability-bearing token inside an inactive `@cfg` branch.
    first_inactive_cap_span: Span = .{ .file_id = .none, .start_byte = 0, .end_byte = 0 },
};

// --------------------------------------- CONSTS ----------------------------------------

/// Maximum lexical scope nesting depth (`512`, matching `syntax_arenas.MAX_PARSE_DEPTH`).
pub const MAX_SCOPE_DEPTH: usize = 512;

/// Maximum identifier byte length evaluated by the stack-allocated Levenshtein matrix (`64`).
pub const MAX_EDIT_DISTANCE_LEN: usize = 64;

/// Built-in trait names pre-populated in `.global_prelude` (`DR-02`, `DR-04`, `DR-06` & `STD-01`).
pub const BUILTIN_TRAIT_NAMES = [_][]const u8{
    "AutoDrop",
    "Clone",
    "Copy",
    "Debug",
    "Default",
    "Display",
    "Drop",
    "From",
    "FromError",
    "Future",
    "Hash",
    "Hasher",
    "Iterator",
    "Scoped",
    "Send",
    "Sync",
};

/// Canonical table of 10 value-based reflection & string-builder stubs in `cx.meta` (`ADR-26C`).
const CX_META_MIRROR_STUBS = [10]CxMetaMirrorStub{
    .{ .name = "ComptimeStrBuilder", .kind = .struct_sym },
    .{ .name = "EnumInfo", .kind = .struct_sym },
    .{ .name = "FieldInfo", .kind = .struct_sym },
    .{ .name = "MetaTypeId", .kind = .struct_sym },
    .{ .name = "PrimKind", .kind = .enum_sym },
    .{ .name = "StructInfo", .kind = .struct_sym },
    .{ .name = "TypeInfo", .kind = .struct_sym },
    .{ .name = "TypeKind", .kind = .enum_sym },
    .{ .name = "VariantInfo", .kind = .struct_sym },
    .{ .name = "VariantKind", .kind = .enum_sym },
};

/// Built-in primitive, runtime nominal, and Constrained Type Group mappings in `.global_prelude` (`DR-04`, `DR-22`).
pub const BuiltinTypeEntry = struct {
    /// Surface identifier in `.cx` source code.
    name: []const u8,
    /// Pre-assigned static `TypeId` (`0..50`).
    type_id: TypeId,
    /// `true` if this entry is one of the 13 Constrained Type Groups (`32..36`, `38..44`, `group_trivial_drop`).
    is_group: bool,
};

/// Canonical table of 20 primitive types, 6 built-in runtime types, and 13 Constrained Type Groups (`DR-22`, `STD-01`).
pub const BUILTIN_TYPES_AND_GROUPS = [_]BuiltinTypeEntry{
    .{ .name = "i8", .type_id = .i8_ty, .is_group = false },
    .{ .name = "i16", .type_id = .i16_ty, .is_group = false },
    .{ .name = "i32", .type_id = .i32_ty, .is_group = false },
    .{ .name = "i64", .type_id = .i64_ty, .is_group = false },
    .{ .name = "i128", .type_id = .i128_ty, .is_group = false },
    .{ .name = "isize", .type_id = .isize_ty, .is_group = false },
    .{ .name = "u8", .type_id = .u8_ty, .is_group = false },
    .{ .name = "u16", .type_id = .u16_ty, .is_group = false },
    .{ .name = "u32", .type_id = .u32_ty, .is_group = false },
    .{ .name = "u64", .type_id = .u64_ty, .is_group = false },
    .{ .name = "u128", .type_id = .u128_ty, .is_group = false },
    .{ .name = "usize", .type_id = .usize_ty, .is_group = false },
    .{ .name = "f32", .type_id = .f32_ty, .is_group = false },
    .{ .name = "f64", .type_id = .f64_ty, .is_group = false },
    .{ .name = "bool", .type_id = .bool_ty, .is_group = false },
    .{ .name = "char", .type_id = .char_ty, .is_group = false },
    .{ .name = "str", .type_id = .str_ty, .is_group = false },
    .{ .name = "never", .type_id = .never_ty, .is_group = false },
    .{ .name = "unit", .type_id = .unit_ty, .is_group = false },
    .{ .name = "opaque", .type_id = .opaque_ty, .is_group = false },
    .{ .name = "Signed", .type_id = .group_signed, .is_group = true },
    .{ .name = "Unsigned", .type_id = .group_unsigned, .is_group = true },
    .{ .name = "Integer", .type_id = .group_integer, .is_group = true },
    .{ .name = "Float", .type_id = .group_float, .is_group = true },
    .{ .name = "Number", .type_id = .group_number, .is_group = true },
    .{ .name = "Comparable", .type_id = .group_comparable, .is_group = true },
    .{ .name = "Equatable", .type_id = .group_equatable, .is_group = true },
    .{ .name = "Bytes", .type_id = .group_bytes, .is_group = true },
    .{ .name = "Scalar", .type_id = .group_scalar, .is_group = true },
    .{ .name = "Copy", .type_id = .group_copy, .is_group = true },
    .{ .name = "FromBytes", .type_id = .group_from_bytes, .is_group = true },
    .{ .name = "IntoBytes", .type_id = .group_into_bytes, .is_group = true },
    .{ .name = "TrivialDrop", .type_id = .group_trivial_drop, .is_group = true },
    .{ .name = "SourceLoc", .type_id = .source_loc_ty, .is_group = false },
    .{ .name = "FmtSpec", .type_id = .fmt_spec_ty, .is_group = false },
    .{ .name = "FmtArgs", .type_id = .fmt_args_ty, .is_group = false },
    .{ .name = "Bencher", .type_id = .bencher_ty, .is_group = false },
    .{ .name = "TaskGroup", .type_id = .task_group_base_ty, .is_group = false },
    .{ .name = "TaskHandle", .type_id = .task_handle_base_ty, .is_group = false },
};

/// $O(1)$ static lookup map from built-in primitive, runtime, and Constrained Type Group names to `TypeId`.
pub const BUILTIN_TYPE_AND_GROUP_MAP = std.StaticStringMap(TypeId).initComptime(.{
    .{ "Bencher", .bencher_ty },
    .{ "Bytes", .group_bytes },
    .{ "Comparable", .group_comparable },
    .{ "Copy", .group_copy },
    .{ "Equatable", .group_equatable },
    .{ "Float", .group_float },
    .{ "FmtArgs", .fmt_args_ty },
    .{ "FmtSpec", .fmt_spec_ty },
    .{ "FromBytes", .group_from_bytes },
    .{ "Integer", .group_integer },
    .{ "IntoBytes", .group_into_bytes },
    .{ "Number", .group_number },
    .{ "Scalar", .group_scalar },
    .{ "Signed", .group_signed },
    .{ "SourceLoc", .source_loc_ty },
    .{ "TaskGroup", .task_group_base_ty },
    .{ "TaskHandle", .task_handle_base_ty },
    .{ "TrivialDrop", .group_trivial_drop },
    .{ "Unsigned", .group_unsigned },
    .{ "bool", .bool_ty },
    .{ "char", .char_ty },
    .{ "f32", .f32_ty },
    .{ "f64", .f64_ty },
    .{ "i128", .i128_ty },
    .{ "i16", .i16_ty },
    .{ "i32", .i32_ty },
    .{ "i64", .i64_ty },
    .{ "i8", .i8_ty },
    .{ "isize", .isize_ty },
    .{ "never", .never_ty },
    .{ "opaque", .opaque_ty },
    .{ "str", .str_ty },
    .{ "u128", .u128_ty },
    .{ "u16", .u16_ty },
    .{ "u32", .u32_ty },
    .{ "u64", .u64_ty },
    .{ "u8", .u8_ty },
    .{ "unit", .unit_ty },
    .{ "usize", .usize_ty },
});

/// $O(1)$ static lookup map from `@std_cap_boundary` capability names to `CapabilityBits` (`DR-17` §2.1–2.3).
pub const CAPABILITY_NAME_MAP = std.StaticStringMap(u16).initComptime(.{
    .{ "Alloc", CapabilityBits.ALLOC },
    .{ "BlockingSync", CapabilityBits.BLOCKING_SYNC },
    .{ "Clock", CapabilityBits.CLOCK },
    .{ "ClockEntropy", CapabilityBits.CLOCK_ENTROPY },
    .{ "Entropy", CapabilityBits.ENTROPY },
    .{ "Env", CapabilityBits.ENV },
    .{ "Ffi", CapabilityBits.FFI },
    .{ "FfiUnsafe", CapabilityBits.FFI_UNSAFE },
    .{ "Fs", CapabilityBits.FS },
    .{ "HeapAlloc", CapabilityBits.HEAP_ALLOC },
    .{ "IndirectOpaque", CapabilityBits.INDIRECT_OPAQUE },
    .{ "IoAsync", CapabilityBits.IO_ASYNC },
    .{ "IoFs", CapabilityBits.IO_FS },
    .{ "IoNet", CapabilityBits.IO_NET },
    .{ "MayPanic", CapabilityBits.MAY_PANIC },
    .{ "Net", CapabilityBits.NET },
    .{ "Process", CapabilityBits.PROCESS },
    .{ "ThreadSpawn", CapabilityBits.THREAD_SPAWN },
    .{ "UnsafeOp", CapabilityBits.UNSAFE_OP },
    .{ "alloc", CapabilityBits.ALLOC },
    .{ "block", CapabilityBits.BLOCKING_SYNC },
    .{ "blocking_sync", CapabilityBits.BLOCKING_SYNC },
    .{ "clock", CapabilityBits.CLOCK },
    .{ "clock_entropy", CapabilityBits.CLOCK_ENTROPY },
    .{ "entropy", CapabilityBits.ENTROPY },
    .{ "env", CapabilityBits.ENV },
    .{ "ffi", CapabilityBits.FFI },
    .{ "ffi_unsafe", CapabilityBits.FFI_UNSAFE },
    .{ "fs", CapabilityBits.FS },
    .{ "heap_alloc", CapabilityBits.HEAP_ALLOC },
    .{ "indirect_opaque", CapabilityBits.INDIRECT_OPAQUE },
    .{ "io_async", CapabilityBits.IO_ASYNC },
    .{ "io_fs", CapabilityBits.IO_FS },
    .{ "io_net", CapabilityBits.IO_NET },
    .{ "may_panic", CapabilityBits.MAY_PANIC },
    .{ "net", CapabilityBits.NET },
    .{ "panic", CapabilityBits.MAY_PANIC },
    .{ "process", CapabilityBits.PROCESS },
    .{ "thread_spawn", CapabilityBits.THREAD_SPAWN },
    .{ "unsafe_op", CapabilityBits.UNSAFE_OP },
});

/// Canonical `AttributeTarget` variant names for `@attribute_schema(targets = […])` typo suggestions.
const ATTRIBUTE_TARGET_NAMES = [_][]const u8{
    "Enum",
    "EnumVariant",
    "Field",
    "Fn",
    "Function",
    "Local",
    "Param",
    "Struct",
    "StructField",
    "Union",
    "Variant",
};

/// $O(1)$ static lookup map from `AttributeTarget` variant names to `AttrTargetMask` bits.
const ATTRIBUTE_TARGET_MAP = std.StaticStringMap(AttrTargetMask).initComptime(.{
    .{ "Enum", AttrTargetMask{ .has_enum_target = true } },
    .{ "EnumVariant", AttrTargetMask{ .has_variant_target = true } },
    .{ "Field", AttrTargetMask{ .has_field_target = true } },
    .{ "Fn", AttrTargetMask{ .has_fn_target = true } },
    .{ "Function", AttrTargetMask{ .has_fn_target = true } },
    .{ "Local", AttrTargetMask{ .has_local_target = true } },
    .{ "LocalVar", AttrTargetMask{ .has_local_target = true } },
    .{ "Param", AttrTargetMask{ .has_param_target = true } },
    .{ "Struct", AttrTargetMask{ .has_struct_target = true } },
    .{ "StructField", AttrTargetMask{ .has_field_target = true } },
    .{ "Union", AttrTargetMask{ .has_union_target = true } },
    .{ "Variant", AttrTargetMask{ .has_variant_target = true } },
});

/// $O(1)$ static lookup map from `@repr(…)` integer/ABI argument names to discriminant bit widths.
const REPR_TAG_BITS_MAP = std.StaticStringMap(u8).initComptime(.{
    .{ "C", 32 },
    .{ "i128", 128 },
    .{ "i16", 16 },
    .{ "i32", 32 },
    .{ "i64", 64 },
    .{ "i8", 8 },
    .{ "isize", 64 },
    .{ "u128", 128 },
    .{ "u16", 16 },
    .{ "u32", 32 },
    .{ "u64", 64 },
    .{ "u8", 8 },
    .{ "usize", 64 },
});

/// $O(1)$ static lookup map of the 13 canonical C primitive type aliases exempt from `W0201` `PascalCase` checks.
pub const C_PRIMITIVE_TYPE_ALIAS_MAP = std.StaticStringMap(void).initComptime(.{
    .{ "c_char", {} },
    .{ "c_int", {} },
    .{ "c_long", {} },
    .{ "c_longdouble", {} },
    .{ "c_longlong", {} },
    .{ "c_schar", {} },
    .{ "c_short", {} },
    .{ "c_uchar", {} },
    .{ "c_uint", {} },
    .{ "c_ulong", {} },
    .{ "c_ulonglong", {} },
    .{ "c_ushort", {} },
    .{ "c_void", {} },
});

/// $O(1)$ static lookup map from unambiguous `PascalCase` foreign scalar spellings to CoreX primitives (`ADR-23D`).
pub const UNAMBIGUOUS_FOREIGN_SCALAR_MAP = std.StaticStringMap([]const u8).initComptime(.{
    .{ "Bool", "bool" },
    .{ "Char", "char" },
    .{ "F32", "f32" },
    .{ "F64", "f64" },
    .{ "Float32", "f32" },
    .{ "Float64", "f64" },
    .{ "I128", "i128" },
    .{ "I16", "i16" },
    .{ "I32", "i32" },
    .{ "I64", "i64" },
    .{ "I8", "i8" },
    .{ "ISize", "isize" },
    .{ "Int128", "i128" },
    .{ "Int16", "i16" },
    .{ "Int32", "i32" },
    .{ "Int64", "i64" },
    .{ "Int8", "i8" },
    .{ "Isize", "isize" },
    .{ "Never", "never" },
    .{ "Opaque", "opaque" },
    .{ "Str", "str" },
    .{ "U128", "u128" },
    .{ "U16", "u16" },
    .{ "U32", "u32" },
    .{ "U64", "u64" },
    .{ "U8", "u8" },
    .{ "UInt128", "u128" },
    .{ "UInt16", "u16" },
    .{ "UInt32", "u32" },
    .{ "UInt64", "u64" },
    .{ "UInt8", "u8" },
    .{ "USize", "usize" },
    .{ "Uint128", "u128" },
    .{ "Uint16", "u16" },
    .{ "Uint32", "u32" },
    .{ "Uint64", "u64" },
    .{ "Uint8", "u8" },
    .{ "Unit", "unit" },
    .{ "Usize", "usize" },
    .{ "Void", "unit" },
});

/// $O(1)$ static lookup map from width-ambiguous lowercase C/Go/TS scalar spellings to CoreX hints (`ADR-23D`).
const LOWERCASE_FOREIGN_SCALAR_HINT_MAP = std.StaticStringMap([]const u8).initComptime(.{
    .{ "double", "f64" },
    .{ "float", "f32" },
    .{ "int", "i32" },
    .{ "string", "str" },
    .{ "uint", "u32" },
});

/// $O(1)$ static lookup map from declaration `@attr` identifiers to `HeaderAttrKind`.
const HEADER_ATTR_MAP = std.StaticStringMap(HeaderAttrKind).initComptime(.{
    .{ "align", .align_attr },
    .{ "allow", .allow_attr },
    .{ "attribute_schema", .attribute_schema },
    .{ "builder", .builder },
    .{ "builder_item", .builder_item },
    .{ "cache_aligned", .cache_aligned },
    .{ "cold", .cold },
    .{ "constructor", .constructor },
    .{ "deprecated", .deprecated },
    .{ "derive", .derive },
    .{ "export", .export_attr },
    .{ "extern", .extern_attr },
    .{ "fix_inline", .fix_inline },
    .{ "from", .from },
    .{ "ifunc", .ifunc },
    .{ "inline", .inline_attr },
    .{ "interior_mutable", .interior_mutable },
    .{ "linear", .linear },
    .{ "link", .link },
    .{ "link_lib", .link_lib },
    .{ "link_name", .link_name },
    .{ "link_section", .link_section },
    .{ "local", .local },
    .{ "max_stack", .max_stack },
    .{ "must_use", .must_use },
    .{ "no_alloc", .no_alloc },
    .{ "no_block", .no_block },
    .{ "no_fuzz_instrument", .no_fuzz_instrument },
    .{ "no_panic", .no_panic },
    .{ "noalloc", .noalloc },
    .{ "noinline", .noinline_attr },
    .{ "not_send", .not_send },
    .{ "not_sync", .not_sync },
    .{ "overload", .overload },
    .{ "packed", .packed_attr },
    .{ "repr", .repr },
    .{ "repr_c", .repr_c },
    .{ "secret", .secret },
    .{ "soa", .soa },
    .{ "std_cap_boundary", .std_cap_boundary },
    .{ "thread_local", .thread_local },
    .{ "trusted", .trusted },
    .{ "wasm_export", .wasm_export },
    .{ "wasm_import", .wasm_import },
    .{ "zero_pad", .zero_pad },
});

/// Virtual `SymbolIndex` sentinel for the built-in `@expect` attribute schema (`DR-25`, zero `SymbolIndex` shift).
const BUILTIN_EXPECT_ATTR_SYM_IDX: SymbolIndex = SymbolIndex.fromInt(std.math.maxInt(u32) - 1);

/// Maximum fixed-point iteration and hop depth for `[Vis] use` re-export chains (`DR-30` §2.3, `E0024`).
pub const MAX_REEXPORT_DEPTH: usize = 32;

/// $O(1)$ static set of public `cx/<subsys>` namespaces overlaid directly onto `core/<subsys>.cx` (`ADR-30B`).
pub const CX_KERNEL_OVERLAY_SEGMENTS = std.StaticStringMap(void).initComptime(.{
    .{ "atomic", {} },
    .{ "ffi", {} },
    .{ "runtime", {} },
    .{ "simd", {} },
    .{ "sys", {} },
});

/// Static `SymbolRecord` returned for `BUILTIN_EXPECT_ATTR_SYM_IDX` during `TypeChecker` `@expect(…)` validation.
const BUILTIN_EXPECT_ATTR_RECORD: SymbolRecord = .{
    .name = .empty,
    .name_text = "ExpectAttr",
    .kind = .struct_sym,
    .namespace = .type_ns,
    .visibility = .public,
    .flags = .{
        .is_pub = true,
        .is_used = true,
        .is_builtin = true,
        .is_attribute_schema = true,
    },
    .scope_id = ScopeId.fromInt(0),
    .target_scope = .none,
    .type_id = .err_ty,
    .attr_target_mask = .{
        .has_struct_target = true,
        .has_enum_target = true,
        .has_union_target = true,
        .has_field_target = true,
        .has_variant_target = true,
        .has_fn_target = true,
        .has_param_target = true,
        .has_local_target = true,
    },
};

/// Canonical scoped `@allow(…)` lint names for typo suggestions on `E0403`.
pub const ALLOW_LINT_NAMES = [_][]const u8{
    "W0119",
    "W0120",
    "W0201",
    "W0202",
    "W0333",
    "W0401",
    "W0402",
    "W0403",
    "deprecated",
    "idiom",
    "non_canonical_case",
    "non_idiomatic",
    "redundant_private_contract",
    "style",
    "uninterpolated_fmt_placeholder",
    "unreachable-code",
    "unreachable_code",
    "unreachable_pattern",
    "unused",
    "unused_binding",
    "unused_variables",
    "useless_format_string",
};

/// $O(1)$ static lookup map from scoped `@allow(…)` lint identifiers to `AllowLintMask` bits.
pub const ALLOW_LINT_NAME_MAP = std.StaticStringMap(AllowLintMask).initComptime(.{
    .{ "W0119", AllowLintMask{ .has_allow_useless_fmt_w0119 = true } },
    .{ "W0120", AllowLintMask{ .has_allow_uninterp_fmt_w0120 = true } },
    .{ "W0201", AllowLintMask{ .has_allow_case_w0201 = true } },
    .{ "W0202", AllowLintMask{ .has_allow_idiom_w0202 = true } },
    .{ "W0333", AllowLintMask{ .has_allow_redundant_contract_w0333 = true } },
    .{ "W0401", AllowLintMask{ .has_allow_unreachable_w0401 = true } },
    .{ "W0402", AllowLintMask{ .has_allow_unused_w0402 = true } },
    .{ "W0403", AllowLintMask{ .has_allow_deprecated_w0403 = true } },
    .{ "deprecated", AllowLintMask{ .has_allow_deprecated_w0403 = true } },
    .{ "idiom", AllowLintMask{ .has_allow_idiom_w0202 = true } },
    .{ "non_canonical_case", AllowLintMask{ .has_allow_case_w0201 = true } },
    .{ "non_idiomatic", AllowLintMask{ .has_allow_idiom_w0202 = true } },
    .{ "redundant_private_contract", AllowLintMask{ .has_allow_redundant_contract_w0333 = true } },
    .{ "style", AllowLintMask{ .has_allow_idiom_w0202 = true } },
    .{ "uninterpolated_fmt_placeholder", AllowLintMask{ .has_allow_uninterp_fmt_w0120 = true } },
    .{ "unreachable-code", AllowLintMask{ .has_allow_unreachable_w0401 = true } },
    .{ "unreachable_code", AllowLintMask{ .has_allow_unreachable_w0401 = true } },
    .{ "unreachable_pattern", AllowLintMask{ .has_allow_unreachable_w0401 = true } },
    .{ "unused", AllowLintMask{ .has_allow_unused_w0402 = true } },
    .{ "unused_binding", AllowLintMask{ .has_allow_unused_w0402 = true } },
    .{ "unused_variables", AllowLintMask{ .has_allow_unused_w0402 = true } },
    .{ "useless_format_string", AllowLintMask{ .has_allow_useless_fmt_w0119 = true } },
});

/// $O(1)$ static lookup map from built-in `@derive` trait identifiers to `DeriveMask` bits.
const DERIVE_TRAIT_MAP = std.StaticStringMap(DeriveMask).initComptime(.{
    .{ "Arbitrary", DeriveMask{ .has_arbitrary = true } },
    .{ "Clone", DeriveMask{ .has_clone = true } },
    .{ "Comparable", DeriveMask{ .has_comparable = true } },
    .{ "Copy", DeriveMask{ .has_copy = true } },
    .{ "Debug", DeriveMask{ .has_debug = true } },
    .{ "Default", DeriveMask{ .has_default = true } },
    .{ "Deserialize", DeriveMask{ .has_deserialize = true } },
    .{ "Equatable", DeriveMask{ .has_equatable = true } },
    .{ "From", DeriveMask{ .has_from = true } },
    .{ "Hash", DeriveMask{ .has_hash = true } },
    .{ "Serialize", DeriveMask{ .has_serialize = true } },
});

/// Sandbox-bypass attributes strictly forbidden inside external packages (`PackageId >= 2`, `E0327`).
const FORBIDDEN_EXTERNAL_PKG_ATTR_MAP = std.StaticStringMap(void).initComptime(.{
    .{ "allow_unsafe_in_safe", {} },
    .{ "export_section", {} },
    .{ "ifunc", {} },
    .{ "interior_mutable", {} },
    .{ "link_section", {} },
    .{ "naked", {} },
    .{ "std_cap_boundary", {} },
    .{ "trusted", {} },
    .{ "used", {} },
});

/// $O(1)$ static lookup map from `cx.<domain>` / `core.<domain>` submodules to `CapabilityBits` (`DR-17`).
const CX_DOMAIN_CAP_MAP = std.StaticStringMap(u16).initComptime(.{
    .{ "clock", CapabilityBits.CLOCK },
    .{ "crypto", CapabilityBits.ENTROPY },
    .{ "env", CapabilityBits.ENV },
    .{ "ffi", CapabilityBits.FFI },
    .{ "fs", CapabilityBits.FS },
    .{ "http", CapabilityBits.NET },
    .{ "net", CapabilityBits.NET },
    .{ "os", CapabilityBits.PROCESS },
    .{ "process", CapabilityBits.PROCESS },
    .{ "rand", CapabilityBits.ENTROPY },
    .{ "random", CapabilityBits.ENTROPY },
    .{ "sys", CapabilityBits.LOCKFILE_CAP_BITS },
    .{ "time", CapabilityBits.CLOCK },
    .{ "tls", CapabilityBits.NET },
});

// -------------------------------------- INTERNALS --------------------------------------

// -------------- Scoped Hash Key & Lexeme Helpers --------------

/// Packs `(caller_pkg_id, alias_sym_id)` into a collision-free 64-bit lookup key.
pub inline fn packPackageDepKey(caller_pkg_id: PackageId, alias_sym_id: SymbolId) u64 {
    return (@as(u64, caller_pkg_id.asInt()) << 32) | @as(u64, alias_sym_id.asInt());
}

/// Computes target-ABI `c_char`, `c_long`, and `c_ulong` `TypeId`s from `cfg_env` (`DR-10` §2.1).
fn computeTargetCFfiTypes(cfg_env: CfgEnv) struct {
    c_char_ty: TypeId,
    c_long_ty: TypeId,
    c_ulong_ty: TypeId,
} {
    const c_char_ty: TypeId = if (cfg_env.arch == .aarch64 and
        cfg_env.os != .macos and cfg_env.os != .windows)
        .u8_ty
    else
        .i8_ty;
    const c_long_ty: TypeId = if (cfg_env.os == .windows or cfg_env.ptr_width == 32)
        .i32_ty
    else
        .i64_ty;
    const c_ulong_ty: TypeId = if (cfg_env.os == .windows or cfg_env.ptr_width == 32)
        .u32_ty
    else
        .u64_ty;
    return .{
        .c_char_ty = c_char_ty,
        .c_long_ty = c_long_ty,
        .c_ulong_ty = c_ulong_ty,
    };
}

/// Packs `(scope_id, symbol_id, namespace)` into a collision-free 64-bit lookup key.
inline fn packScopedSymbolKey(scope_id: ScopeId, name: SymbolId, namespace: Namespace) u64 {
    const scope_part: u64 = @as(u64, scope_id.asInt() & 0x3FFF_FFFF);
    const ns_part: u64 = @as(u64, @backingInt(namespace)) << 30;
    const sym_part: u64 = @as(u64, name.asInt()) << 32;
    return sym_part | ns_part | scope_part;
}

/// Packs `(target_ty, trait_sym_idx)` into a collision-free 64-bit key for `SymbolTable.trait_impl_pairs`.
pub inline fn packTraitImplKey(target_ty: TypeId, trait_sym_idx: SymbolIndex) u64 {
    return (@as(u64, target_ty.toU32()) << 32) | @as(u64, trait_sym_idx.asInt());
}

/// Packs `(target_ty, trait_name_id)` into a collision-free 64-bit key for `SymbolTable.std_trait_name_impl_pairs`.
pub inline fn packTraitNameImplKey(target_ty: TypeId, trait_name_id: SymbolId) u64 {
    return (@as(u64, target_ty.toU32()) << 32) | @as(u64, trait_name_id.asInt());
}

/// Returns the UTF-8 source slice of `token_id`, or `""` for synthesized/out-of-bounds tokens.
pub inline fn extractTokenSlice(
    source: []const u8,
    token_buffer: *const TokenBuffer,
    token_id: TokenIndex,
) []const u8 {
    if (token_id.isNone() or token_id.asInt() >= token_buffer.countTokens()) return "";
    const record = token_buffer.getToken(token_id);
    if (record.flags.is_synthesized or record.byte_len == 0) return "";
    const start_off: usize = record.byte_offset;
    const end_off: usize = @min(start_off + @as(usize, record.byte_len), source.len);
    if (start_off >= end_off) return "";
    return source[start_off..end_off];
}

/// Returns `true` if `kind` is an identifier token (`.ident`, `.type_ident`, or `.const_ident`).
pub inline fn isIdentifierToken(kind: TokenKind) bool {
    return kind == .ident or kind == .type_ident or kind == .const_ident;
}

/// Returns `true` if `kind` is a primitive type or lowercase keyword permitted as a module path segment.
pub inline fn isModuleSegmentExtraToken(kind: TokenKind) bool {
    return kind == .prim_type or
        (kind != .kw_as and kind != .kw_self_type and @backingInt(kind) <= @backingInt(TokenKind.kw_not));
}

/// Classifies the canonical `Namespace` of an identifier token kind.
pub inline fn classifyTokenNamespace(kind: TokenKind) Namespace {
    return switch (kind) {
        .type_ident, .prim_type, .kw_self_type => .type_ns,
        .const_ident => .const_ns,
        else => .value_ns,
    };
}

/// Returns `true` when `kind` is a `.use_symbol_tree` or `.use_tree` CST container.
pub inline fn isUseSymbolTreeKind(kind: CstNodeKind) bool {
    return kind == .use_symbol_tree or kind == .use_tree;
}

/// Computes the `DR-30` logical module stem (`""` for package root `lib.cx`/`main.cx`, else `"a/b"` without `".cx"`).
pub fn computeModStemFromRelPath(raw_mod_rel: []const u8) []const u8 {
    var rel_view = std.mem.trimStart(u8, raw_mod_rel, "/\\");
    while (std.mem.startsWith(u8, rel_view, "./")) {
        rel_view = rel_view[2..];
    }
    if (std.mem.startsWith(u8, rel_view, "src/")) {
        rel_view = rel_view[4..];
    } else if (std.mem.startsWith(u8, rel_view, "stdlib/cx/")) {
        rel_view = rel_view["stdlib/cx/".len..];
    } else if (std.mem.startsWith(u8, rel_view, "core/")) {
        rel_view = rel_view["core/".len..];
    }
    if (std.mem.eql(u8, rel_view, "lib.cx") or
        std.mem.eql(u8, rel_view, "main.cx"))
    {
        return "";
    }
    if (std.mem.endsWith(u8, rel_view, ".cx")) {
        return rel_view[0 .. rel_view.len - 3];
    }
    return rel_view;
}

/// Computes the parent subtree prefix (`superPrefix`) of `def_stem` (`""` when at package top level).
pub fn computeSuperPrefix(def_stem: []const u8) []const u8 {
    if (std.mem.lastIndexOfScalar(u8, def_stem, '/')) |slash_pos| {
        return def_stem[0..slash_pos];
    }
    return "";
}

/// Evaluates whether `caller_stem` resides inside the module subtree rooted at `prefix` (`ADR-30C`).
pub fn isModuleStemPrefix(prefix: []const u8, caller_stem: []const u8) bool {
    if (prefix.len == 0) return true;
    return std.mem.startsWith(u8, caller_stem, prefix) and
        (caller_stem.len == prefix.len or caller_stem[prefix.len] == '/');
}

/// Returns the owning directory prefix before the deepest `"internal"` path segment, or `null` if unjailed.
pub fn findInternalJailOwnerPrefix(target_stem: []const u8) ?[]const u8 {
    var deepest_owner: ?[]const u8 = null;
    if (std.mem.eql(u8, target_stem, "internal") or std.mem.startsWith(u8, target_stem, "internal/")) {
        deepest_owner = "";
    }
    var scan_offset: usize = 0;
    while (scan_offset < target_stem.len) {
        const rel_hit = std.mem.indexOfPos(u8, target_stem, scan_offset, "/internal") orelse break;
        const after_pos = rel_hit + "/internal".len;
        if (after_pos == target_stem.len or target_stem[after_pos] == '/') {
            deepest_owner = target_stem[0..rel_hit];
        }
        scan_offset = rel_hit + 1;
    }
    return deepest_owner;
}

/// Packs `(caller_fid, use_item_cst)` into a 64-bit lookup key for `SymbolTable.use_spec_target_files`.
pub inline fn packUseSpecTargetKey(caller_fid: FileId, use_item_cst: CstNodeIndex) u64 {
    return (@as(u64, caller_fid.asInt()) << 32) | @as(u64, use_item_cst.asInt());
}

/// Extracts a zero-allocation `HeaderUseSpecView` from a `.use_item` CST node (`DR-30` §1.2).
pub fn extractHeaderUseSpecView(
    source: []const u8,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    use_item_cst: CstNodeIndex,
) ?HeaderUseSpecView {
    if (use_item_cst.isNone() or use_item_cst.asInt() >= cst_arena.countNodes()) return null;
    const root_idx: usize = use_item_cst.asInt();
    const root_rec = cst_arena.getNode(use_item_cst);
    if (root_rec.kind != .use_item) return null;
    const end_idx: usize = @min(
        root_idx + @max(@as(usize, root_rec.subtree_size), 1),
        cst_arena.countNodes(),
    );
    const tok_count = token_buffer.countTokens();

    const header_meta = extractItemHeaderMetadata(source, token_buffer, cst_arena, use_item_cst, .none);
    var view = HeaderUseSpecView{
        .source = source,
        .token_buffer = token_buffer,
        .use_item_cst = use_item_cst,
        .decl_span = computeCstSubtreeTokenSpan(file_id, token_buffer, cst_arena, use_item_cst),
        .visibility = header_meta.visibility,
        .has_cfg_attr = header_meta.has_cfg_attr,
    };

    var has_seen_mod_spec = false;
    var is_awaiting_mod_alias = false;
    var cursor: usize = root_idx + 1;
    while (cursor < end_idx) {
        const sub_id = CstNodeIndex.fromInt(@intCast(cursor));
        const sub = cst_arena.getNode(sub_id);
        const step_size: usize = @max(@as(usize, sub.subtree_size), 1);

        if (sub.kind == .attribute or sub.kind == .visibility_modifier or sub.kind == .use_introducer) {
            cursor += step_size;
            continue;
        }
        if (sub.kind == .use_module_spec) {
            has_seen_mod_spec = true;
            view.module_spec_cst = sub_id;
            view.spec_span = computeCstSubtreeTokenSpan(file_id, token_buffer, cst_arena, sub_id);

            const spec_end = @min(cursor + step_size, end_idx);
            var spec_cur = cursor + 1;
            var has_seen_segment = false;
            while (spec_cur < spec_end) : (spec_cur += 1) {
                const leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(spec_cur)));
                if (leaf.subtree_size > 1 or leaf.flags.is_missing_or_injected or
                    leaf.token.isNone() or leaf.token.asInt() >= tok_count)
                {
                    continue;
                }
                const tok_kind = token_buffer.getToken(leaf.token).kind;
                if (!has_seen_segment and tok_kind == .dot and view.up_hops == 0) {
                    view.kind = .relative_current;
                } else if (!has_seen_segment and tok_kind == .dotdot) {
                    view.kind = .relative_parent;
                    view.up_hops +|= 1;
                } else if (!has_seen_segment and tok_kind == .string_lit) {
                    view.kind = .inline_package_string;
                    view.string_spec_token = leaf.token;
                    const raw_str = extractTokenSlice(source, token_buffer, leaf.token);
                    if (raw_str.len >= 2 and raw_str[0] == '"' and raw_str[raw_str.len - 1] == '"') {
                        view.unquoted_string_spec = raw_str[1 .. raw_str.len - 1];
                    }
                    has_seen_segment = true;
                } else if (tok_kind == .slash) {
                    continue;
                } else if (isIdentifierToken(tok_kind) or isModuleSegmentExtraToken(tok_kind)) {
                    has_seen_segment = true;
                    if (view.segment_count < view.segments.len) {
                        view.segments[view.segment_count] = leaf.token;
                        view.segment_count += 1;
                    }
                }
            }
            cursor = spec_end;
            continue;
        }
        if (isUseSymbolTreeKind(sub.kind) or sub.kind == .use_module_spec) {
            if (!has_seen_mod_spec) {
                // Unmigrated or recovery `.use_tree` fallback:
                view.module_spec_cst = sub_id;
                view.symbol_tree_cst = sub_id;
                view.spec_span = computeCstSubtreeTokenSpan(file_id, token_buffer, cst_arena, sub_id);
                view.is_legacy_use_tree = true;
                return view;
            }
            view.symbol_tree_cst = sub_id;
            if (view.dot_token.isNone()) {
                const sym_end = @min(cursor + step_size, end_idx);
                var sym_cur = cursor + 1;
                while (sym_cur < sym_end) : (sym_cur += 1) {
                    const sym_leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(sym_cur)));
                    if (sym_leaf.subtree_size <= 1 and !sym_leaf.flags.is_missing_or_injected and
                        !sym_leaf.token.isNone() and sym_leaf.token.asInt() < tok_count)
                    {
                        if (token_buffer.getToken(sym_leaf.token).kind == .dot) {
                            view.dot_token = sym_leaf.token;
                        }
                        break;
                    }
                }
            }
            cursor += step_size;
            continue;
        }
        if (sub.subtree_size <= 1 and !sub.flags.is_missing_or_injected and
            !sub.token.isNone() and sub.token.asInt() < tok_count)
        {
            const tok_kind = token_buffer.getToken(sub.token).kind;
            if (has_seen_mod_spec and view.symbol_tree_cst.isNone()) {
                if (tok_kind == .kw_as) {
                    is_awaiting_mod_alias = true;
                } else if (is_awaiting_mod_alias and
                    (isIdentifierToken(tok_kind) or tok_kind == .underscore or isModuleSegmentExtraToken(tok_kind)))
                {
                    view.mod_alias_token = sub.token;
                    is_awaiting_mod_alias = false;
                } else if (tok_kind == .amp) {
                    view.amp_token = sub.token;
                    is_awaiting_mod_alias = false;
                } else if (tok_kind == .dot) {
                    view.dot_token = sub.token;
                    is_awaiting_mod_alias = false;
                } else if (tok_kind == .semi) {
                    is_awaiting_mod_alias = false;
                }
            }
        }
        cursor += 1;
    }
    if (!has_seen_mod_spec) return null;
    return view;
}

// ------- Bounded Levenshtein & Jaro-Winkler Typo Engine -------

/// Computes the Damerau-Levenshtein edit distance between `query` and `candidate` using a 130-byte stack row.
pub fn computeEditDistance(query: []const u8, candidate: []const u8) u16 {
    if (std.mem.eql(u8, query, candidate)) return 0;
    const query_len = @min(query.len, MAX_EDIT_DISTANCE_LEN);
    const cand_len = @min(candidate.len, MAX_EDIT_DISTANCE_LEN);
    if (query_len == 0) return @intCast(cand_len);
    if (cand_len == 0) return @intCast(query_len);

    // Case-only mismatch (e.g., ` my_var` vs `MyVar` or `MAX_VAL` vs `max_val`) gets distance 1:
    if (query_len == cand_len and std.ascii.eqlIgnoreCase(query[0..query_len], candidate[0..cand_len])) {
        return 1;
    }

    var prev_prev_row: [MAX_EDIT_DISTANCE_LEN + 1]u16 = @splat(0);
    var prev_row: [MAX_EDIT_DISTANCE_LEN + 1]u16 = undefined;
    var curr_row: [MAX_EDIT_DISTANCE_LEN + 1]u16 = undefined;

    var j: usize = 0;
    while (j <= cand_len) : (j += 1) {
        prev_row[j] = @intCast(j);
    }

    var i: usize = 1;
    while (i <= query_len) : (i += 1) {
        curr_row[0] = @intCast(i);
        j = 1;
        while (j <= cand_len) : (j += 1) {
            const subst_cost: u16 = if (query[i - 1] == candidate[j - 1]) 0 else 1;
            const deletion = prev_row[j] + 1;
            const insertion = curr_row[j - 1] + 1;
            const substitution = prev_row[j - 1] + subst_cost;
            var best = @min(deletion, @min(insertion, substitution));

            // Adjacent transposition check (`ab` <-> `ba`):
            if (i > 1 and j > 1 and
                query[i - 1] == candidate[j - 2] and
                query[i - 2] == candidate[j - 1])
            {
                best = @min(best, prev_prev_row[j - 2] + 1);
            }
            curr_row[j] = best;
        }
        prev_prev_row = prev_row;
        prev_row = curr_row;
    }
    return prev_row[cand_len];
}

/// Returns the primary string description lexeme for a `.test_decl` or `.bench_decl` node.
pub fn extractTestOrBenchDescriptionSlice(
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    item_cst: CstNodeIndex,
    main_token: TokenIndex,
) []const u8 {
    if (!main_token.isNone() and main_token.asInt() < token_buffer.countTokens() and
        token_buffer.getToken(main_token).kind == .string_lit)
    {
        return extractTokenSlice(source, token_buffer, main_token);
    }
    if (!item_cst.isNone() and item_cst.asInt() < cst_arena.countNodes()) {
        const start_idx: usize = item_cst.asInt();
        const root_rec = cst_arena.getNode(item_cst);
        const end_idx: usize = @min(
            start_idx + @max(@as(usize, root_rec.subtree_size), 1),
            cst_arena.countNodes(),
        );
        var cursor: usize = start_idx + 1;
        while (cursor < end_idx) : (cursor += 1) {
            const node = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
            if (node.kind == .attribute and node.subtree_size > 1) {
                cursor += @as(usize, node.subtree_size) - 1;
                continue;
            }
            if (node.kind == .block or node.kind == .param_list) break;
            const is_leaf = node.subtree_size <= 1 and !node.flags.is_bracketed;
            if (!is_leaf or node.flags.is_missing_or_injected or node.token.isNone()) continue;
            if (node.token.asInt() >= token_buffer.countTokens()) continue;
            const tok_kind = token_buffer.getToken(node.token).kind;
            if (tok_kind == .lbrace or tok_kind == .lparen or tok_kind == .colon) break;
            if (tok_kind == .string_lit) return extractTokenSlice(source, token_buffer, node.token);
        }
    }
    return "";
}

/// Appends function-like AST/CST handles from `item_slice` in exact `collectItemSliceInScope` DFS order.
fn collectFnDeclHandlesInSlice(
    allocator: std.mem.Allocator,
    item_slice: []const u32,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    ast_arena: *const AstArena,
    extra_ends: []const u32,
    is_including_tests: bool,
    out_handles: *std.ArrayListUnmanaged(FnDeclSyntaxHandle),
    depth: u32,
) std.mem.Allocator.Error!void {
    if (depth >= MAX_SCOPE_DEPTH) return;
    for (item_slice) |raw_node_idx| {
        const item_node_idx = NodeIndex.fromInt(raw_node_idx);
        if (item_node_idx.asInt() >= ast_arena.countNodes()) continue;
        const ast_node = ast_arena.getNode(item_node_idx);
        if (ast_node.tag == .item_hole) continue;
        const item_cst = ast_arena.getCstOrigin(item_node_idx);
        switch (ast_node.tag) {
            .fn_decl => {
                const name_tok = findItemNameToken(token_buffer, cst_arena, item_cst, ast_node.main_token);
                if (extractTokenSlice(source, token_buffer, name_tok).len == 0) continue;
                try out_handles.append(allocator, .{ .ast_node = item_node_idx, .cst_node = item_cst });
            },
            .subscript_decl => {
                try out_handles.append(allocator, .{ .ast_node = item_node_idx, .cst_node = item_cst });
            },
            .test_decl, .bench_decl => {
                if (!is_including_tests) continue;
                if (extractTestOrBenchDescriptionSlice(source, token_buffer, cst_arena, item_cst, ast_node.main_token).len == 0) {
                    continue;
                }
                try out_handles.append(allocator, .{ .ast_node = item_node_idx, .cst_node = item_cst });
            },
            .trait_decl => {
                const name_tok = findItemNameToken(token_buffer, cst_arena, item_cst, ast_node.main_token);
                if (extractTokenSlice(source, token_buffer, name_tok).len == 0) continue;
                if (ast_node.lhs.tag == .extra and ast_node.rhs.tag == .extra and ast_node.rhs.payload > 0) {
                    try collectFnDeclHandlesInSlice(
                        allocator,
                        ast_arena.getExtraSlice(ExtraIndex.fromInt(ast_node.lhs.payload), ast_node.rhs.payload),
                        source,
                        token_buffer,
                        cst_arena,
                        ast_arena,
                        extra_ends,
                        is_including_tests,
                        out_handles,
                        depth + 1,
                    );
                }
            },
            .impl_decl => {
                const impl_view = ast_arena.getImplDeclView(item_node_idx, extra_ends);
                const target_total = @max(impl_view.countTargets(), 1);
                var target_ord: usize = 0;
                while (target_ord < target_total) : (target_ord += 1) {
                    try collectFnDeclHandlesInSlice(
                        allocator,
                        impl_view.members,
                        source,
                        token_buffer,
                        cst_arena,
                        ast_arena,
                        extra_ends,
                        is_including_tests,
                        out_handles,
                        depth + 1,
                    );
                }
            },
            .extern_block_decl => {
                try collectFnDeclHandlesInSlice(
                    allocator,
                    ast_arena.getExternBlockItems(item_node_idx),
                    source,
                    token_buffer,
                    cst_arena,
                    ast_arena,
                    extra_ends,
                    is_including_tests,
                    out_handles,
                    depth + 1,
                );
            },
            .mod_decl => {
                const name_tok = findItemNameToken(token_buffer, cst_arena, item_cst, ast_node.main_token);
                if (extractTokenSlice(source, token_buffer, name_tok).len == 0) continue;
                if (ast_node.lhs.tag == .extra and ast_node.rhs.tag == .extra and ast_node.rhs.payload > 0) {
                    try collectFnDeclHandlesInSlice(
                        allocator,
                        ast_arena.getExtraSlice(ExtraIndex.fromInt(ast_node.lhs.payload), ast_node.rhs.payload),
                        source,
                        token_buffer,
                        cst_arena,
                        ast_arena,
                        extra_ends,
                        is_including_tests,
                        out_handles,
                        depth + 1,
                    );
                }
            },
            else => {},
        }
    }
}

/// Returns `true` if `cst_start .. cst_end` contains an `@builder` attribute node (`SE-22`).
fn hasBuilderAttributeInCstRange(
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    cst_start: usize,
    cst_end: usize,
) bool {
    var cursor = cst_start;
    while (cursor < cst_end) : (cursor += 1) {
        const node = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
        if (node.kind == .attribute) {
            const attr_end = @min(cursor + @max(@as(usize, node.subtree_size), 1), cst_end);
            var attr_cur = cursor + 1;
            while (attr_cur < attr_end) : (attr_cur += 1) {
                const leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(attr_cur)));
                if (leaf.subtree_size <= 1 and !leaf.token.isNone() and
                    leaf.token.asInt() < token_buffer.countTokens())
                {
                    const tok_kind = token_buffer.getToken(leaf.token).kind;
                    if (isIdentifierToken(tok_kind)) {
                        if (std.mem.eql(u8, extractTokenSlice(source, token_buffer, leaf.token), "builder")) {
                            return true;
                        }
                        break;
                    }
                }
            }
            if (node.subtree_size > 1) cursor += @as(usize, node.subtree_size) - 1;
        }
    }
    return false;
}

/// Extracts a single string literal argument inside `[arg_start .. attr_end)` into `dest_buf` and `dest_len`.
fn extractSingleStringAttrIntoBuf(
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    arg_start: usize,
    attr_end: usize,
    dest_buf: *[256]u8,
    dest_len: *u16,
) void {
    var arg_cur = arg_start;
    while (arg_cur < attr_end) : (arg_cur += 1) {
        const arg_leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(arg_cur)));
        if (arg_leaf.subtree_size <= 1 and !arg_leaf.token.isNone() and
            arg_leaf.token.asInt() < token_buffer.countTokens())
        {
            const arg_kind = token_buffer.getToken(arg_leaf.token).kind;
            if (arg_kind == .string_lit or arg_kind == .byte_string_lit) {
                var unesc_buf: [256]u8 = undefined;
                const unquoted = unquoteAttrStringLexeme(
                    extractTokenSlice(source, token_buffer, arg_leaf.token),
                    &unesc_buf,
                );
                const copy_len = @min(unquoted.len, dest_buf.len);
                @memcpy(dest_buf[0..copy_len], unquoted[0..copy_len]);
                dest_len.* = @intCast(copy_len);
                break;
            }
        }
    }
}

/// Extracts `@wasm_import("mod", "name")` string literal arguments inside `[arg_start .. attr_end)`.
fn extractWasmImportAttr(
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    arg_start: usize,
    attr_end: usize,
    meta: *ItemHeaderMetadata,
) void {
    var seen_strings: u8 = 0;
    var arg_cur = arg_start;
    while (arg_cur < attr_end and seen_strings < 2) : (arg_cur += 1) {
        const arg_leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(arg_cur)));
        if (arg_leaf.subtree_size <= 1 and !arg_leaf.token.isNone() and
            arg_leaf.token.asInt() < token_buffer.countTokens())
        {
            const arg_kind = token_buffer.getToken(arg_leaf.token).kind;
            if (arg_kind == .string_lit or arg_kind == .byte_string_lit) {
                var unesc_buf: [256]u8 = undefined;
                const unquoted = unquoteAttrStringLexeme(
                    extractTokenSlice(source, token_buffer, arg_leaf.token),
                    &unesc_buf,
                );
                if (seen_strings == 0) {
                    const copy_len = @min(unquoted.len, meta.wasm_import_mod_buf.len);
                    @memcpy(meta.wasm_import_mod_buf[0..copy_len], unquoted[0..copy_len]);
                    meta.wasm_import_mod_len = @intCast(copy_len);
                } else {
                    const copy_len = @min(unquoted.len, meta.wasm_import_name_buf.len);
                    @memcpy(meta.wasm_import_name_buf[0..copy_len], unquoted[0..copy_len]);
                    meta.wasm_import_name_len = @intCast(copy_len);
                }
                seen_strings += 1;
            }
        }
    }
}

/// Evaluates `@cfg` predicates on symbols in `scope_id` against `sym_table.cfg_env` to keep `scoped_map` synchronized
/// for cross-file `use` resolution before `TypeChecker` runs (`core/ffi.cx` `@cfg` `c_char` twins).
fn pruneScopeMapWithCfgEnvQuiet(
    sym_table: *SymbolTable,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    scope_id: ScopeId,
    depth: u32,
) !void {
    if (scope_id.isNone() or depth >= MAX_SCOPE_DEPTH) return;
    const effective_cfg = sym_table.resolveCfgEnvForFile(file_id);
    const members_copy = try sym_table.allocator.dupe(
        SymbolIndex,
        sym_table.getScopeMembers(scope_id),
    );
    defer sym_table.allocator.free(members_copy);

    for (members_copy) |sym_idx| {
        const sym = sym_table.getSymbol(sym_idx).*;
        if (sym.flags.is_builtin or sym.flags.is_imported) continue;
        if (sym.kind == .overload_group_sym) continue;

        if (sym.has_cfg_attr) {
            const is_own_enabled = if (!sym.cst_node.isNone())
                (evaluateCstNodeCfgWithEnv(
                    &effective_cfg,
                    file_id,
                    source,
                    token_buffer,
                    cst_arena,
                    sym.cst_node,
                    null,
                ) catch true)
            else
                true;
            const is_enc_enabled = if (!sym.enclosing_cfg_cst.isNone())
                (evaluateCstNodeCfgWithEnv(
                    &effective_cfg,
                    file_id,
                    source,
                    token_buffer,
                    cst_arena,
                    sym.enclosing_cfg_cst,
                    null,
                ) catch true)
            else
                true;
            const key = packScopedSymbolKey(scope_id, sym.name, sym.namespace);
            if (!(is_own_enabled and is_enc_enabled)) {
                if (sym_table.scoped_map.get(key)) |mapped_idx| {
                    if (mapped_idx == sym_idx) {
                        _ = sym_table.scoped_map.remove(key);
                    }
                }
                continue;
            }
            if (sym_table.scoped_map.get(key) == null) {
                try sym_table.scoped_map.put(sym_table.allocator, key, sym_idx);
            }
        }

        if (!sym.target_scope.isNone() and
            sym_table.scope_arena.getScope(sym.target_scope).file_id == file_id)
        {
            try pruneScopeMapWithCfgEnvQuiet(
                sym_table,
                file_id,
                source,
                token_buffer,
                cst_arena,
                sym.target_scope,
                depth + 1,
            );
        }
    }
}

/// Extracts any explicit `extern "ABI"` string and `unsafe` prefix before `main_token` in `item_cst`.
fn extractItemExternAbiAndUnsafe(
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    item_cst: CstNodeIndex,
    main_token: TokenIndex,
    abi_out_buf: *[256]u8,
) struct { abi_slice: []const u8, is_unsafe: bool } {
    var abi_slice: []const u8 = "";
    var is_unsafe = false;
    if (item_cst.isNone() or item_cst.asInt() >= cst_arena.countNodes()) {
        return .{ .abi_slice = abi_slice, .is_unsafe = is_unsafe };
    }
    const start_idx: usize = item_cst.asInt();
    const root_rec = cst_arena.getNode(item_cst);
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, root_rec.subtree_size), 1),
        cst_arena.countNodes(),
    );
    var has_seen_extern = false;
    var cursor: usize = start_idx + 1;
    while (cursor < end_idx) : (cursor += 1) {
        const node = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
        if (node.kind == .attribute or node.kind == .visibility_modifier) {
            if (node.subtree_size > 1) cursor += @as(usize, node.subtree_size) - 1;
            continue;
        }
        if (!node.token.isNone() and !main_token.isNone() and node.token.asInt() >= main_token.asInt()) {
            break;
        }
        if (node.subtree_size <= 1 and !node.flags.is_bracketed and !node.token.isNone() and
            node.token.asInt() < token_buffer.countTokens())
        {
            const tok_kind = token_buffer.getToken(node.token).kind;
            if (tok_kind == .kw_unsafe) {
                is_unsafe = true;
                has_seen_extern = false;
            } else if (tok_kind == .kw_extern) {
                has_seen_extern = true;
            } else if (has_seen_extern and tok_kind == .string_lit) {
                abi_slice = unquoteAttrStringLexeme(
                    extractTokenSlice(source, token_buffer, node.token),
                    abi_out_buf,
                );
                has_seen_extern = false;
            } else {
                has_seen_extern = false;
            }
        }
    }
    return .{ .abi_slice = abi_slice, .is_unsafe = is_unsafe };
}

/// Populates or updates initial linkage/trust `FfiFnContract` metadata on `sym_idx` when FFI attributes are present.
fn recordHeaderFfiContractIfPresent(
    sym_table: *SymbolTable,
    interner: *StringInterner,
    sym_idx: SymbolIndex,
    is_extern: bool,
    is_unsafe_extern: bool,
    abi_slice: []const u8,
    header_meta: *const ItemHeaderMetadata,
) !void {
    const link_lib_slice = header_meta.asLinkLibSlice();
    const wasm_mod_slice = header_meta.asWasmImportModSlice();
    const wasm_name_slice = header_meta.asWasmImportNameSlice();
    const wasm_exp_slice = header_meta.asWasmExportSlice();
    const has_any = header_meta.is_trusted or
        header_meta.is_thread_local or
        is_unsafe_extern or
        abi_slice.len > 0 or
        link_lib_slice.len > 0 or
        wasm_mod_slice.len > 0 or
        wasm_name_slice.len > 0 or
        wasm_exp_slice.len > 0;
    if (!has_any and !is_extern) return;
    if (!has_any) return;

    const abi_id: SymbolId = if (abi_slice.len > 0) try interner.intern(abi_slice) else .empty;
    const link_lib_id: SymbolId = if (link_lib_slice.len > 0) try interner.intern(link_lib_slice) else .empty;
    const wasm_mod_id: SymbolId = if (wasm_mod_slice.len > 0) try interner.intern(wasm_mod_slice) else .empty;
    const wasm_name_id: SymbolId = if (wasm_name_slice.len > 0) try interner.intern(wasm_name_slice) else .empty;
    const wasm_exp_id: SymbolId = if (wasm_exp_slice.len > 0) try interner.intern(wasm_exp_slice) else .empty;

    try sym_table.setFfiContract(sym_idx, .{
        .is_trusted = header_meta.is_trusted,
        .is_thread_local = header_meta.is_thread_local,
        .is_unsafe_extern = is_unsafe_extern,
        .abi_name = abi_id,
        .wasm_import_module = wasm_mod_id,
        .wasm_import_name = wasm_name_id,
        .wasm_export_name = wasm_exp_id,
        .link_lib_name = link_lib_id,
    }, &.{});
}

/// Deferred forward `impl` target slice awaiting nominal target or trait scope rebinding after Pass-1 item collection.
const ForwardImplRebind = struct {
    /// Temporary `.impl_scope` created before the target nominal type was seen.
    old_scope: ScopeId,
    /// Assigned `DefId` of the `.impl_decl`.
    def_id: DefId,
    /// AST node index of the `.impl_decl`.
    item_node_idx: NodeIndex,
    /// CST node index of the `.impl_item`.
    item_cst: CstNodeIndex,
    /// Specific target type AST `NodeIndex` for this `target_ord` (`ADR-26B`).
    target_node: NodeIndex,
    /// Zero-based target ordinal `0..K` in `impl [Trait for] T_0 | … | T_{K-1}`.
    target_ord: u16,
    /// Inclusive symbol table start index of this target's `impl` members.
    sym_start: usize,
    /// Exclusive symbol table end index of this target's `impl` members.
    sym_end: usize,
};

/// Collects AST items into `enclosing_scope`, advancing `top_ordinal_ptr` across flattened top-level `extern` blocks.
fn collectItemSliceInScopeWithOrdinal(
    sym_table: *SymbolTable,
    interner: *StringInterner,
    file_id: FileId,
    enclosing_scope: ScopeId,
    top_ordinal_ptr: ?*u12,
    enclosing_owner_def: DefId,
    item_slice: []const u32,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    ast_arena: *const AstArena,
    extra_ends: []const u32,
    diagnostic_sink: ?*DiagnosticSink,
) anyerror!void {
    const file_pkg_id = sym_table.getFilePackageId(file_id);
    const is_external_pkg = file_pkg_id.asInt() >= 2;
    const is_stdlib_privileged = sym_table.isCoreAllowedForFile(file_id);
    const is_file_including_tests = sym_table.is_including_tests and !is_external_pkg;
    var forward_impls: std.ArrayListUnmanaged(ForwardImplRebind) = .empty;
    defer forward_impls.deinit(sym_table.allocator);
    for (item_slice) |raw_node_idx| {
        const item_node_idx = NodeIndex.fromInt(raw_node_idx);
        if (item_node_idx.asInt() >= ast_arena.countNodes()) continue;
        const ast_node = ast_arena.getNode(item_node_idx);
        if (ast_node.tag == .item_hole) continue;
        if (!is_file_including_tests and (ast_node.tag == .test_decl or ast_node.tag == .bench_decl)) {
            continue;
        }

        const def_id: DefId = if (ast_node.tag != .extern_block_decl) blk: {
            if (top_ordinal_ptr) |ord_ptr| {
                const current_def = DefId.init(file_id, ord_ptr.*);
                if (ord_ptr.* < std.math.maxInt(u12)) ord_ptr.* += 1;
                break :blk current_def;
            }
            break :blk .NONE;
        } else .NONE;

        const item_cst = ast_arena.getCstOrigin(item_node_idx);
        var header_meta = try extractItemHeaderMetadataWithInterner(
            source,
            file_id,
            token_buffer,
            cst_arena,
            item_cst,
            ast_node.main_token,
            interner,
            diagnostic_sink,
        );
        if (!is_stdlib_privileged) {
            header_meta.contract_flags.is_std_cap_boundary = false;
            header_meta.cap_emits_mask = 0;
            header_meta.cap_clears_mask = 0;
            header_meta.flags.is_interior_mutable = false;
        }
        if (is_external_pkg) {
            header_meta.is_trusted = false;
            header_meta.extra_flags.is_trusted_ffi = false;
            header_meta.contract_flags.has_link_section = false;
            header_meta.link_section_len = 0;
        }
        const visibility = header_meta.visibility;
        var flags = header_meta.flags;
        flags.is_pub = (visibility == .public);
        var extra_flags = header_meta.extra_flags;
        const link_sec_slice = header_meta.asLinkSectionSlice();
        const interned_link_sec: []const u8 = if (link_sec_slice.len > 0)
            interner.get(try interner.intern(link_sec_slice))
        else
            "";
        const link_name_slice = header_meta.asLinkNameSlice();
        const interned_link_name: []const u8 = if (link_name_slice.len > 0)
            interner.get(try interner.intern(link_name_slice))
        else
            "";

        switch (ast_node.tag) {
            .file_cfg_decl => {},
            .use_decl => {
                try sym_table.pending_imports.append(sym_table.allocator, .{
                    .module_scope = enclosing_scope,
                    .file_id = file_id,
                    .def_id = def_id,
                    .visibility = visibility,
                    .ast_node = item_node_idx,
                    .cst_node = item_cst,
                });
            },
            .mod_decl => {
                const name_tok = findItemNameToken(token_buffer, cst_arena, item_cst, ast_node.main_token);
                const name_str = extractTokenSlice(source, token_buffer, name_tok);
                if (name_str.len == 0) continue;
                const name_sym = try interner.intern(name_str);
                const name_span = token_buffer.getTokenSpan(file_id, name_tok);
                const effective_owner_def = if (!def_id.isNone()) def_id else enclosing_owner_def;

                const mod_scope = try sym_table.scope_arena.allocScope(
                    .module_scope,
                    enclosing_scope,
                    effective_owner_def,
                    file_id,
                    .{},
                );
                const defined_sym_idx = try sym_table.defineSymbol(.{
                    .name = name_sym,
                    .name_text = interner.get(name_sym),
                    .kind = .module_sym,
                    .namespace = .value_ns,
                    .visibility = visibility,
                    .flags = flags,
                    .extra_flags = extra_flags,
                    .scope_id = enclosing_scope,
                    .def_id = def_id,
                    .owner_def_id = enclosing_owner_def,
                    .ast_node = item_node_idx,
                    .cst_node = item_cst,
                    .decl_span = name_span,
                    .target_scope = mod_scope,
                    .contract_flags = header_meta.contract_flags,
                    .has_cfg_attr = header_meta.has_cfg_attr,
                    .layout_inline_flags = header_meta.layout_inline_flags,
                    .sym_extra_flags = header_meta.sym_extra_flags,
                }, diagnostic_sink);
                try sym_table.applyItemHeaderLintAndDeprecation(defined_sym_idx, mod_scope, &header_meta);

                if (ast_node.lhs.tag == .extra and ast_node.rhs.tag == .extra and ast_node.rhs.payload > 0) {
                    const inner_items = ast_arena.getExtraSlice(
                        ExtraIndex.fromInt(ast_node.lhs.payload),
                        ast_node.rhs.payload,
                    );
                    const pre_mod_sym_len = sym_table.symbols.items.len;
                    try collectItemSliceInScopeWithOrdinal(
                        sym_table,
                        interner,
                        file_id,
                        mod_scope,
                        null,
                        effective_owner_def,
                        inner_items,
                        source,
                        token_buffer,
                        cst_arena,
                        ast_arena,
                        extra_ends,
                        diagnostic_sink,
                    );
                    if (header_meta.has_cfg_attr) {
                        var child_i = pre_mod_sym_len;
                        while (child_i < sym_table.symbols.items.len) : (child_i += 1) {
                            const child_sym = &sym_table.symbols.items[child_i];
                            if (child_sym.kind == .overload_group_sym) continue;
                            child_sym.has_cfg_attr = true;
                            if (child_sym.enclosing_cfg_cst.isNone()) {
                                child_sym.enclosing_cfg_cst = item_cst;
                            }
                        }
                    }
                }
            },
            .struct_decl, .union_decl, .bit_field_decl => {
                const is_bit_field = ast_node.tag == .bit_field_decl or
                    (!ast_node.main_token.isNone() and
                        ast_node.main_token.asInt() < token_buffer.countTokens() and
                        token_buffer.getToken(ast_node.main_token).kind == .kw_bit_field);
                const name_tok = findItemNameToken(token_buffer, cst_arena, item_cst, ast_node.main_token);
                const name_str = extractTokenSlice(source, token_buffer, name_tok);
                if (name_str.len == 0) continue;
                const name_sym = try interner.intern(name_str);
                const name_span = token_buffer.getTokenSpan(file_id, name_tok);
                const effective_owner_def = if (!def_id.isNone()) def_id else enclosing_owner_def;

                const static_builtin_tid: TypeId = if (!enclosing_scope.isNone() and
                    enclosing_scope.asInt() < sym_table.scope_arena.countScopes() and
                    sym_table.scope_arena.getScope(enclosing_scope).pkg_id == .std_core)
                blk_static_tid: {
                    if (std.mem.eql(u8, name_str, "SourceLoc")) break :blk_static_tid .source_loc_ty;
                    if (std.mem.eql(u8, name_str, "FmtSpec")) break :blk_static_tid .fmt_spec_ty;
                    if (std.mem.eql(u8, name_str, "FmtArgs")) break :blk_static_tid .fmt_args_ty;
                    break :blk_static_tid .err_ty;
                } else .err_ty;
                const member_scope = if (!static_builtin_tid.isError() and
                    !sym_table.prim_inherent_scopes[static_builtin_tid.toU32()].isNone())
                    sym_table.prim_inherent_scopes[static_builtin_tid.toU32()]
                else
                    try sym_table.scope_arena.allocScope(
                        .nominal_type_scope,
                        enclosing_scope,
                        effective_owner_def,
                        file_id,
                        .{},
                    );
                if (!static_builtin_tid.isError()) {
                    sym_table.prim_inherent_scopes[static_builtin_tid.toU32()] = member_scope;
                }
                const sym_kind: SymbolKind = if (is_bit_field)
                    .bit_field_sym
                else if (ast_node.tag == .union_decl)
                    .union_sym
                else
                    .struct_sym;
                const is_tuple_struct = sym_kind == .struct_sym and ast_arena.isTupleStructDecl(item_node_idx);
                var struct_sym_extra = header_meta.sym_extra_flags;
                struct_sym_extra.is_tuple_struct = is_tuple_struct;
                if (flags.is_attribute_schema) {
                    try internAttributeSchemaSnakeCandidates(interner, name_str);
                }

                const defined_sym_idx = try sym_table.defineSymbol(.{
                    .name = name_sym,
                    .name_text = interner.get(name_sym),
                    .kind = sym_kind,
                    .namespace = .type_ns,
                    .visibility = visibility,
                    .flags = flags,
                    .extra_flags = extra_flags,
                    .scope_id = enclosing_scope,
                    .def_id = def_id,
                    .owner_def_id = enclosing_owner_def,
                    .ast_node = item_node_idx,
                    .cst_node = item_cst,
                    .decl_span = name_span,
                    .type_id = static_builtin_tid,
                    .target_scope = member_scope,
                    .derive_mask = header_meta.derive_mask,
                    .attr_target_mask = header_meta.attr_target_mask,
                    .contract_flags = header_meta.contract_flags,
                    .max_stack_bytes = header_meta.max_stack_bytes,
                    .cap_emits_mask = header_meta.cap_emits_mask,
                    .cap_clears_mask = header_meta.cap_clears_mask,
                    .link_section_name = interned_link_sec,
                    .link_name_text = interned_link_name,
                    .repr_tag_bits = header_meta.repr_tag_bits,
                    .explicit_align_log2_plus1 = header_meta.explicit_align_log2_plus1,
                    .has_cfg_attr = header_meta.has_cfg_attr,
                    .layout_inline_flags = header_meta.layout_inline_flags,
                    .sym_extra_flags = struct_sym_extra,
                }, diagnostic_sink);
                try sym_table.applyItemHeaderLintAndDeprecation(defined_sym_idx, member_scope, &header_meta);

                const gen_specs = try extractGenericParamSpecsFromItemCst(
                    sym_table.allocator,
                    interner,
                    item_cst,
                    source,
                    token_buffer,
                    cst_arena,
                );
                defer sym_table.allocator.free(gen_specs);
                if (gen_specs.len > 0) {
                    try sym_table.setGenericParamSpecs(defined_sym_idx, gen_specs);
                }

                try collectStructOrBitFieldMembers(
                    sym_table,
                    interner,
                    file_id,
                    member_scope,
                    effective_owner_def,
                    item_cst,
                    source,
                    token_buffer,
                    cst_arena,
                    diagnostic_sink,
                );

                // Synthesize `Name(…)` constructor `.fn_sym` clamped to `min(struct_vis, field_0_vis, …)` (`ADR-31C`):
                if (is_tuple_struct) {
                    var ctor_vis: Visibility = visibility;
                    for (sym_table.getScopeMembers(member_scope)) |mem_idx| {
                        const mem_sym = sym_table.getSymbol(mem_idx).*;
                        if (mem_sym.kind == .field_sym and
                            @backingInt(mem_sym.visibility) < @backingInt(ctor_vis))
                        {
                            ctor_vis = mem_sym.visibility;
                        }
                    }
                    _ = try sym_table.defineSymbol(.{
                        .name = name_sym,
                        .name_text = interner.get(name_sym),
                        .kind = .fn_sym,
                        .namespace = .value_ns,
                        .visibility = ctor_vis,
                        .flags = .{
                            .is_pub = (ctor_vis == .public),
                            .is_used = true,
                        },
                        .extra_flags = .{
                            .is_constructor = true,
                        },
                        .sym_extra_flags = .{
                            .is_tuple_struct_ctor = true,
                        },
                        .contract_flags = .{
                            .is_no_alloc = true,
                            .is_no_panic = true,
                        },
                        .scope_id = member_scope,
                        .owner_def_id = effective_owner_def,
                        .ast_node = item_node_idx,
                        .cst_node = item_cst,
                        .decl_span = name_span,
                    }, null);
                }
            },
            .enum_decl => {
                const name_tok = findItemNameToken(token_buffer, cst_arena, item_cst, ast_node.main_token);
                const name_str = extractTokenSlice(source, token_buffer, name_tok);
                if (name_str.len == 0) continue;
                const name_sym = try interner.intern(name_str);
                const name_span = token_buffer.getTokenSpan(file_id, name_tok);
                const effective_owner_def = if (!def_id.isNone()) def_id else enclosing_owner_def;

                if (extra_flags.has_repr_int) {
                    if (diagnostic_sink) |sink| {
                        try emitRetiredEnumReprIntDiagnostic(
                            sink,
                            file_id,
                            source,
                            token_buffer,
                            name_str,
                            header_meta.repr_int_token,
                        );
                    }
                }

                const variant_scope = try sym_table.scope_arena.allocScope(
                    .nominal_type_scope,
                    enclosing_scope,
                    effective_owner_def,
                    file_id,
                    .{},
                );
                const defined_sym_idx = try sym_table.defineSymbol(.{
                    .name = name_sym,
                    .name_text = interner.get(name_sym),
                    .kind = .enum_sym,
                    .namespace = .type_ns,
                    .visibility = visibility,
                    .flags = flags,
                    .extra_flags = extra_flags,
                    .scope_id = enclosing_scope,
                    .def_id = def_id,
                    .owner_def_id = enclosing_owner_def,
                    .ast_node = item_node_idx,
                    .cst_node = item_cst,
                    .decl_span = name_span,
                    .target_scope = variant_scope,
                    .derive_mask = header_meta.derive_mask,
                    .attr_target_mask = header_meta.attr_target_mask,
                    .contract_flags = header_meta.contract_flags,
                    .max_stack_bytes = header_meta.max_stack_bytes,
                    .cap_emits_mask = header_meta.cap_emits_mask,
                    .cap_clears_mask = header_meta.cap_clears_mask,
                    .link_section_name = interned_link_sec,
                    .link_name_text = interned_link_name,
                    .repr_tag_bits = header_meta.repr_tag_bits,
                    .explicit_align_log2_plus1 = header_meta.explicit_align_log2_plus1,
                    .has_cfg_attr = header_meta.has_cfg_attr,
                    .layout_inline_flags = header_meta.layout_inline_flags,
                    .sym_extra_flags = header_meta.sym_extra_flags,
                }, diagnostic_sink);
                try sym_table.applyItemHeaderLintAndDeprecation(defined_sym_idx, variant_scope, &header_meta);

                const gen_specs = try extractGenericParamSpecsFromItemCst(
                    sym_table.allocator,
                    interner,
                    item_cst,
                    source,
                    token_buffer,
                    cst_arena,
                );
                defer sym_table.allocator.free(gen_specs);
                if (gen_specs.len > 0) {
                    try sym_table.setGenericParamSpecs(defined_sym_idx, gen_specs);
                }

                try collectEnumVariants(
                    sym_table,
                    interner,
                    file_id,
                    variant_scope,
                    effective_owner_def,
                    visibility,
                    item_cst,
                    source,
                    token_buffer,
                    cst_arena,
                    diagnostic_sink,
                );
            },
            .trait_decl => {
                const name_tok = findItemNameToken(token_buffer, cst_arena, item_cst, ast_node.main_token);
                const name_str = extractTokenSlice(source, token_buffer, name_tok);
                if (name_str.len == 0) continue;
                const name_sym = try interner.intern(name_str);
                const name_span = token_buffer.getTokenSpan(file_id, name_tok);
                const effective_owner_def = if (!def_id.isNone()) def_id else enclosing_owner_def;

                const trait_scope = try sym_table.scope_arena.allocScope(
                    .trait_scope,
                    enclosing_scope,
                    effective_owner_def,
                    file_id,
                    .{},
                );
                const defined_sym_idx = try sym_table.defineSymbol(.{
                    .name = name_sym,
                    .name_text = interner.get(name_sym),
                    .kind = .trait_sym,
                    .namespace = .type_ns,
                    .visibility = visibility,
                    .flags = flags,
                    .extra_flags = extra_flags,
                    .scope_id = enclosing_scope,
                    .def_id = def_id,
                    .owner_def_id = enclosing_owner_def,
                    .ast_node = item_node_idx,
                    .cst_node = item_cst,
                    .decl_span = name_span,
                    .target_scope = trait_scope,
                    .contract_flags = header_meta.contract_flags,
                    .has_cfg_attr = header_meta.has_cfg_attr,
                }, diagnostic_sink);
                try sym_table.applyItemHeaderLintAndDeprecation(defined_sym_idx, trait_scope, &header_meta);

                const gen_specs = try extractGenericParamSpecsFromItemCst(
                    sym_table.allocator,
                    interner,
                    item_cst,
                    source,
                    token_buffer,
                    cst_arena,
                );
                defer sym_table.allocator.free(gen_specs);
                if (gen_specs.len > 0) {
                    try sym_table.setGenericParamSpecs(defined_sym_idx, gen_specs);
                }

                if (ast_node.lhs.tag == .extra and ast_node.rhs.tag == .extra and ast_node.rhs.payload > 0) {
                    const member_slice = ast_arena.getExtraSlice(
                        ExtraIndex.fromInt(ast_node.lhs.payload),
                        ast_node.rhs.payload,
                    );
                    const pre_trait_sym_len = sym_table.symbols.items.len;
                    try collectItemSliceInScope(
                        sym_table,
                        interner,
                        file_id,
                        trait_scope,
                        false,
                        effective_owner_def,
                        member_slice,
                        source,
                        token_buffer,
                        cst_arena,
                        ast_arena,
                        extra_ends,
                        diagnostic_sink,
                    );
                    if (visibility != .private) {
                        for (sym_table.symbols.items[pre_trait_sym_len..]) |*added_sym| {
                            if (added_sym.scope_id == trait_scope and added_sym.visibility == .private) {
                                added_sym.visibility = visibility;
                                added_sym.flags.is_pub = (visibility == .public);
                            }
                        }
                    }
                }
            },
            .type_alias_decl => {
                const name_tok = findItemNameToken(token_buffer, cst_arena, item_cst, ast_node.main_token);
                const name_str = extractTokenSlice(source, token_buffer, name_tok);
                if (name_str.len == 0) continue;
                const name_sym = try interner.intern(name_str);
                const name_span = token_buffer.getTokenSpan(file_id, name_tok);
                const effective_owner_def = if (!def_id.isNone()) def_id else enclosing_owner_def;

                const gen_specs = try extractGenericParamSpecsFromItemCst(
                    sym_table.allocator,
                    interner,
                    item_cst,
                    source,
                    token_buffer,
                    cst_arena,
                );
                defer sym_table.allocator.free(gen_specs);

                // Classify whether this `type` item is a `bit_field` or Constrained Type Group (`|`/`&`, `ADR-31B`):
                var alias_kind: SymbolKind = .type_alias_sym;
                var bf_member_scope: ScopeId = .none;
                if (hasKeywordInCst(token_buffer, cst_arena, item_cst, .kw_bit_field)) {
                    alias_kind = .bit_field_sym;
                    bf_member_scope = try sym_table.scope_arena.allocScope(
                        .nominal_type_scope,
                        enclosing_scope,
                        effective_owner_def,
                        file_id,
                        .{},
                    );
                } else if (ast_node.lhs.tag == .extra and ast_node.rhs.tag == .extra) {
                    alias_kind = .type_group_sym;
                    flags.is_type_group = true;
                } else if (ast_node.lhs.tag == .node) {
                    const target_ast = ast_arena.getNode(NodeIndex.fromInt(ast_node.lhs.payload));
                    if (target_ast.tag == .union_bound_type or target_ast.tag == .intersect_bound_type) {
                        alias_kind = .type_group_sym;
                        flags.is_type_group = true;
                    }
                }
                if (bf_member_scope.isNone() and gen_specs.len > 0) {
                    bf_member_scope = try sym_table.scope_arena.allocScope(
                        .nominal_type_scope,
                        enclosing_scope,
                        effective_owner_def,
                        file_id,
                        .{},
                    );
                }

                const defined_sym_idx = try sym_table.defineSymbol(.{
                    .name = name_sym,
                    .name_text = interner.get(name_sym),
                    .kind = alias_kind,
                    .namespace = .type_ns,
                    .visibility = visibility,
                    .flags = flags,
                    .extra_flags = extra_flags,
                    .scope_id = enclosing_scope,
                    .def_id = def_id,
                    .owner_def_id = enclosing_owner_def,
                    .ast_node = item_node_idx,
                    .cst_node = item_cst,
                    .decl_span = name_span,
                    .target_scope = bf_member_scope,
                    .contract_flags = header_meta.contract_flags,
                    .link_section_name = interned_link_sec,
                    .link_name_text = interned_link_name,
                    .repr_tag_bits = header_meta.repr_tag_bits,
                    .explicit_align_log2_plus1 = header_meta.explicit_align_log2_plus1,
                    .has_cfg_attr = header_meta.has_cfg_attr,
                    .layout_inline_flags = header_meta.layout_inline_flags,
                    .sym_extra_flags = header_meta.sym_extra_flags,
                }, diagnostic_sink);
                try sym_table.applyItemHeaderLintAndDeprecation(defined_sym_idx, bf_member_scope, &header_meta);

                if (gen_specs.len > 0) {
                    try sym_table.setGenericParamSpecs(defined_sym_idx, gen_specs);
                }

                if (alias_kind == .bit_field_sym and !bf_member_scope.isNone()) {
                    try collectStructOrBitFieldMembers(
                        sym_table,
                        interner,
                        file_id,
                        bf_member_scope,
                        effective_owner_def,
                        item_cst,
                        source,
                        token_buffer,
                        cst_arena,
                        diagnostic_sink,
                    );
                }
            },
            .const_decl => {
                const name_tok = findItemNameToken(token_buffer, cst_arena, item_cst, ast_node.main_token);
                const name_str = extractTokenSlice(source, token_buffer, name_tok);
                if (name_str.len == 0) continue;
                const name_sym = try interner.intern(name_str);
                const name_span = token_buffer.getTokenSpan(file_id, name_tok);

                const defined_sym_idx = try sym_table.defineSymbol(.{
                    .name = name_sym,
                    .name_text = interner.get(name_sym),
                    .kind = .const_sym,
                    .namespace = .const_ns,
                    .visibility = visibility,
                    .flags = flags,
                    .extra_flags = extra_flags,
                    .scope_id = enclosing_scope,
                    .def_id = def_id,
                    .owner_def_id = enclosing_owner_def,
                    .ast_node = item_node_idx,
                    .cst_node = item_cst,
                    .decl_span = name_span,
                    .contract_flags = header_meta.contract_flags,
                    .link_section_name = interned_link_sec,
                    .link_name_text = interned_link_name,
                    .explicit_align_log2_plus1 = header_meta.explicit_align_log2_plus1,
                    .has_cfg_attr = header_meta.has_cfg_attr,
                    .layout_inline_flags = header_meta.layout_inline_flags,
                    .sym_extra_flags = header_meta.sym_extra_flags,
                }, diagnostic_sink);
                try sym_table.applyItemHeaderLintAndDeprecation(defined_sym_idx, .none, &header_meta);
            },
            .fn_decl => {
                const name_tok = findItemNameToken(token_buffer, cst_arena, item_cst, ast_node.main_token);
                const name_str = extractTokenSlice(source, token_buffer, name_tok);
                if (name_str.len == 0) continue;
                const name_sym = try interner.intern(name_str);
                const name_span = token_buffer.getTokenSpan(file_id, name_tok);
                flags.is_prototype_only = (ast_node.rhs.tag == .none);

                const effective_owner_def = if (!def_id.isNone()) def_id else enclosing_owner_def;
                const extracted_params = try extractFnParamSpecsFromItemCst(
                    sym_table.allocator,
                    interner,
                    file_id,
                    effective_owner_def,
                    item_cst,
                    source,
                    token_buffer,
                    cst_arena,
                );
                defer sym_table.allocator.free(extracted_params.specs);
                extra_flags.is_variadic = extracted_params.is_variadic;

                const defined_sym_idx = try sym_table.defineSymbol(.{
                    .name = name_sym,
                    .name_text = interner.get(name_sym),
                    .kind = .fn_sym,
                    .namespace = .value_ns,
                    .visibility = visibility,
                    .flags = flags,
                    .extra_flags = extra_flags,
                    .scope_id = enclosing_scope,
                    .def_id = def_id,
                    .owner_def_id = enclosing_owner_def,
                    .ast_node = item_node_idx,
                    .cst_node = item_cst,
                    .decl_span = name_span,
                    .contract_flags = header_meta.contract_flags,
                    .max_stack_bytes = header_meta.max_stack_bytes,
                    .cap_emits_mask = header_meta.cap_emits_mask,
                    .cap_clears_mask = header_meta.cap_clears_mask,
                    .link_section_name = interned_link_sec,
                    .link_name_text = interned_link_name,
                    .explicit_align_log2_plus1 = header_meta.explicit_align_log2_plus1,
                    .has_cfg_attr = header_meta.has_cfg_attr,
                    .layout_inline_flags = header_meta.layout_inline_flags,
                    .sym_extra_flags = header_meta.sym_extra_flags,
                }, diagnostic_sink);

                try sym_table.applyItemHeaderLintAndDeprecation(defined_sym_idx, .none, &header_meta);
                if (extracted_params.specs.len > 0) {
                    try sym_table.setFnParamSpecs(defined_sym_idx, extracted_params.specs);
                }
                const gen_specs = try extractGenericParamSpecsFromItemCst(
                    sym_table.allocator,
                    interner,
                    item_cst,
                    source,
                    token_buffer,
                    cst_arena,
                );
                defer sym_table.allocator.free(gen_specs);
                if (gen_specs.len > 0) {
                    try sym_table.setGenericParamSpecs(defined_sym_idx, gen_specs);
                }
                var fn_abi_buf: [256]u8 = undefined;
                const fn_ext_info = extractItemExternAbiAndUnsafe(
                    source,
                    token_buffer,
                    cst_arena,
                    item_cst,
                    ast_node.main_token,
                    &fn_abi_buf,
                );
                try recordHeaderFfiContractIfPresent(
                    sym_table,
                    interner,
                    defined_sym_idx,
                    flags.is_extern,
                    fn_ext_info.is_unsafe,
                    fn_ext_info.abi_slice,
                    &header_meta,
                );
            },
            .extern_static_decl => {
                const static_extra = ast_arena.getExternStaticExtra(item_node_idx);
                const name_tok = ast_node.main_token;
                const name_str = extractTokenSlice(source, token_buffer, name_tok);
                if (name_str.len == 0) continue;
                const name_sym = try interner.intern(name_str);
                const name_span = token_buffer.getTokenSpan(file_id, name_tok);

                const static_vis: Visibility = if (visibility != .private)
                    visibility
                else
                    @fromBackingInt(@backingInt(static_extra.flags.visibility));
                flags.is_pub = (static_vis == .public);
                flags.is_extern = static_extra.flags.has_extern;
                flags.is_mut = static_extra.flags.is_mut;

                const defined_sym_idx = try sym_table.defineSymbol(.{
                    .name = name_sym,
                    .name_text = interner.get(name_sym),
                    .kind = .extern_static_sym,
                    .namespace = .value_ns,
                    .visibility = static_vis,
                    .flags = flags,
                    .extra_flags = extra_flags,
                    .scope_id = enclosing_scope,
                    .def_id = def_id,
                    .owner_def_id = enclosing_owner_def,
                    .ast_node = item_node_idx,
                    .cst_node = item_cst,
                    .decl_span = name_span,
                    .contract_flags = header_meta.contract_flags,
                    .link_section_name = interned_link_sec,
                    .link_name_text = interned_link_name,
                    .explicit_align_log2_plus1 = header_meta.explicit_align_log2_plus1,
                    .has_cfg_attr = header_meta.has_cfg_attr,
                    .layout_inline_flags = header_meta.layout_inline_flags,
                    .sym_extra_flags = header_meta.sym_extra_flags,
                }, diagnostic_sink);

                try sym_table.applyItemHeaderLintAndDeprecation(defined_sym_idx, .none, &header_meta);

                var static_abi_buf: [256]u8 = undefined;
                const static_abi_slice: []const u8 = if (!static_extra.abi_tok.isNone())
                    unquoteAttrStringLexeme(
                        extractTokenSlice(source, token_buffer, static_extra.abi_tok),
                        &static_abi_buf,
                    )
                else
                    "";
                try recordHeaderFfiContractIfPresent(
                    sym_table,
                    interner,
                    defined_sym_idx,
                    flags.is_extern,
                    static_extra.flags.is_unsafe,
                    static_abi_slice,
                    &header_meta,
                );
            },
            .extern_block_decl => {
                const block_hdr = ast_arena.getExternBlockHeader(item_node_idx);
                const member_items = ast_arena.getExternBlockItems(item_node_idx);
                const outer_vis: Visibility = if (visibility != .private)
                    visibility
                else
                    @fromBackingInt(@backingInt(block_hdr.flags.visibility));

                var block_abi_buf: [256]u8 = undefined;
                const block_abi_slice: []const u8 = if (!block_hdr.abi_tok.isNone())
                    unquoteAttrStringLexeme(
                        extractTokenSlice(source, token_buffer, block_hdr.abi_tok),
                        &block_abi_buf,
                    )
                else
                    "C";
                const block_abi_id: SymbolId = if (block_abi_slice.len > 0)
                    try interner.intern(block_abi_slice)
                else
                    .empty;
                const block_link_lib = header_meta.asLinkLibSlice();
                const block_link_lib_id: SymbolId = if (block_link_lib.len > 0)
                    try interner.intern(block_link_lib)
                else
                    .empty;
                const block_wasm_mod = header_meta.asWasmImportModSlice();
                const block_wasm_mod_id: SymbolId = if (block_wasm_mod.len > 0)
                    try interner.intern(block_wasm_mod)
                else
                    .empty;
                const block_wasm_name = header_meta.asWasmImportNameSlice();
                const block_wasm_name_id: SymbolId = if (block_wasm_name.len > 0)
                    try interner.intern(block_wasm_name)
                else
                    .empty;

                const effective_owner_def = if (!def_id.isNone()) def_id else enclosing_owner_def;
                const pre_sym_len = sym_table.symbols.items.len;
                try collectItemSliceInScopeWithOrdinal(
                    sym_table,
                    interner,
                    file_id,
                    enclosing_scope,
                    top_ordinal_ptr,
                    effective_owner_def,
                    member_items,
                    source,
                    token_buffer,
                    cst_arena,
                    ast_arena,
                    extra_ends,
                    diagnostic_sink,
                );

                var sym_i = pre_sym_len;
                while (sym_i < sym_table.symbols.items.len) : (sym_i += 1) {
                    const added_idx = SymbolIndex.fromInt(@intCast(sym_i));
                    const added_sym = &sym_table.symbols.items[sym_i];
                    if (added_sym.scope_id != enclosing_scope) continue;
                    if (added_sym.kind == .overload_group_sym) continue;

                    if (outer_vis != .private and added_sym.visibility == .private) {
                        added_sym.visibility = outer_vis;
                        added_sym.flags.is_pub = (outer_vis == .public);
                    }
                    if (header_meta.has_cfg_attr) {
                        added_sym.has_cfg_attr = true;
                        if (added_sym.enclosing_cfg_cst.isNone()) {
                            added_sym.enclosing_cfg_cst = item_cst;
                        }
                    }
                    if (!header_meta.allow_mask.isEmpty()) {
                        try sym_table.mergeSymbolAllowMask(added_idx, header_meta.allow_mask);
                    }
                    if (header_meta.has_deprecated_meta and sym_table.getDeprecatedMeta(added_idx) == null) {
                        if (header_meta.deprecated_meta.is_deprecated) {
                            added_sym.extra_flags.is_deprecated = true;
                        }
                        try sym_table.setDeprecatedMeta(added_idx, header_meta.deprecated_meta);
                    }
                    if (added_sym.kind == .fn_sym or added_sym.kind == .extern_static_sym) {
                        added_sym.flags.is_extern = true;
                        const existing_contract = if (sym_table.getFfiContract(added_idx)) |ptr|
                            ptr.*
                        else
                            FfiFnContract{};
                        const has_inherited = header_meta.is_trusted or
                            header_meta.is_thread_local or
                            block_hdr.flags.is_unsafe or
                            block_abi_id != .empty or
                            block_link_lib_id != .empty or
                            block_wasm_mod_id != .empty or
                            block_wasm_name_id != .empty;
                        if (header_meta.is_trusted) {
                            added_sym.extra_flags.is_trusted_ffi = true;
                        }
                        if (header_meta.is_thread_local) {
                            added_sym.extra_flags.is_thread_local = true;
                        }
                        if (has_inherited or sym_table.getFfiContract(added_idx) != null) {
                            var merged = existing_contract;
                            if (header_meta.is_trusted) merged.is_trusted = true;
                            if (header_meta.is_thread_local) merged.is_thread_local = true;
                            if (block_hdr.flags.is_unsafe) merged.is_unsafe_extern = true;
                            if (merged.abi_name == .empty) merged.abi_name = block_abi_id;
                            if (merged.link_lib_name == .empty) merged.link_lib_name = block_link_lib_id;
                            if (merged.wasm_import_module == .empty) merged.wasm_import_module = block_wasm_mod_id;
                            if (merged.wasm_import_name == .empty) merged.wasm_import_name = block_wasm_name_id;
                            try sym_table.setFfiContract(added_idx, merged, existing_contract.param_contracts);
                        }
                    }
                }
            },
            .subscript_decl => {
                const sub_sym = try interner.intern("subscript");
                const sub_span = token_buffer.getTokenSpan(file_id, ast_node.main_token);
                flags.is_prototype_only = (ast_node.rhs.tag == .none);
                extra_flags.is_subscript = true;

                const effective_owner_def = if (!def_id.isNone()) def_id else enclosing_owner_def;
                const extracted_params = try extractFnParamSpecsFromItemCst(
                    sym_table.allocator,
                    interner,
                    file_id,
                    effective_owner_def,
                    item_cst,
                    source,
                    token_buffer,
                    cst_arena,
                );
                defer sym_table.allocator.free(extracted_params.specs);
                extra_flags.is_variadic = extracted_params.is_variadic;

                const defined_sym_idx = try sym_table.defineSymbol(.{
                    .name = sub_sym,
                    .name_text = interner.get(sub_sym),
                    .kind = .fn_sym,
                    .namespace = .value_ns,
                    .visibility = visibility,
                    .flags = flags,
                    .extra_flags = extra_flags,
                    .scope_id = enclosing_scope,
                    .def_id = def_id,
                    .owner_def_id = enclosing_owner_def,
                    .ast_node = item_node_idx,
                    .cst_node = item_cst,
                    .decl_span = sub_span,
                    .contract_flags = header_meta.contract_flags,
                    .max_stack_bytes = header_meta.max_stack_bytes,
                    .cap_emits_mask = header_meta.cap_emits_mask,
                    .cap_clears_mask = header_meta.cap_clears_mask,
                    .link_section_name = interned_link_sec,
                    .link_name_text = interned_link_name,
                    .explicit_align_log2_plus1 = header_meta.explicit_align_log2_plus1,
                    .has_cfg_attr = header_meta.has_cfg_attr,
                    .layout_inline_flags = header_meta.layout_inline_flags,
                    .sym_extra_flags = header_meta.sym_extra_flags,
                }, diagnostic_sink);

                try sym_table.applyItemHeaderLintAndDeprecation(defined_sym_idx, .none, &header_meta);
                if (extracted_params.specs.len > 0) {
                    try sym_table.setFnParamSpecs(defined_sym_idx, extracted_params.specs);
                }
                const gen_specs = try extractGenericParamSpecsFromItemCst(
                    sym_table.allocator,
                    interner,
                    item_cst,
                    source,
                    token_buffer,
                    cst_arena,
                );
                defer sym_table.allocator.free(gen_specs);
                if (gen_specs.len > 0) {
                    try sym_table.setGenericParamSpecs(defined_sym_idx, gen_specs);
                }
            },
            .test_decl, .bench_decl => {
                const desc_slice = extractTestOrBenchDescriptionSlice(
                    source,
                    token_buffer,
                    cst_arena,
                    item_cst,
                    ast_node.main_token,
                );
                if (desc_slice.len == 0) continue;
                const desc_sym = try interner.intern(desc_slice);
                const desc_span = token_buffer.getTokenSpan(file_id, ast_node.main_token);
                flags.is_used = true;
                extra_flags.is_test = (ast_node.tag == .test_decl);
                extra_flags.is_bench = (ast_node.tag == .bench_decl);

                const effective_owner_def = if (!def_id.isNone()) def_id else enclosing_owner_def;
                const extracted_params = try extractFnParamSpecsFromItemCst(
                    sym_table.allocator,
                    interner,
                    file_id,
                    effective_owner_def,
                    item_cst,
                    source,
                    token_buffer,
                    cst_arena,
                );
                defer sym_table.allocator.free(extracted_params.specs);

                const defined_sym_idx = try sym_table.defineSymbol(.{
                    .name = desc_sym,
                    .name_text = interner.get(desc_sym),
                    .kind = .fn_sym,
                    .namespace = .value_ns,
                    .visibility = visibility,
                    .flags = flags,
                    .extra_flags = extra_flags,
                    .scope_id = enclosing_scope,
                    .def_id = def_id,
                    .owner_def_id = enclosing_owner_def,
                    .ast_node = item_node_idx,
                    .cst_node = item_cst,
                    .decl_span = desc_span,
                    .contract_flags = header_meta.contract_flags,
                    .max_stack_bytes = header_meta.max_stack_bytes,
                    .has_cfg_attr = header_meta.has_cfg_attr,
                    .layout_inline_flags = header_meta.layout_inline_flags,
                    .sym_extra_flags = header_meta.sym_extra_flags,
                }, diagnostic_sink);

                try sym_table.applyItemHeaderLintAndDeprecation(defined_sym_idx, .none, &header_meta);
                if (extracted_params.specs.len > 0) {
                    try sym_table.setFnParamSpecs(defined_sym_idx, extracted_params.specs);
                }
            },
            .impl_decl => {
                // Collect methods across all `K >= 1` targets in `impl [Trait for] T_0 | … | T_{K-1} { … }` (`ADR-26B`):
                const effective_owner_def = if (!def_id.isNone()) def_id else enclosing_owner_def;
                const impl_view = ast_arena.getImplDeclView(item_node_idx, extra_ends);
                const raw_target_count = impl_view.countTargets();
                const target_total = @max(raw_target_count, 1);

                var target_ord: usize = 0;
                while (target_ord < target_total) : (target_ord += 1) {
                    const target_type_node: NodeIndex = if (raw_target_count > 0)
                        impl_view.getTarget(target_ord)
                    else
                        .none;
                    const impl_target = try resolveImplTargetScopeForTargetNode(
                        sym_table,
                        interner,
                        file_id,
                        enclosing_scope,
                        effective_owner_def,
                        item_cst,
                        ast_node,
                        impl_view.trait_node,
                        target_type_node,
                        source,
                        token_buffer,
                        cst_arena,
                        ast_arena,
                    );
                    const pre_sym_len = sym_table.symbols.items.len;
                    try collectItemSliceInScope(
                        sym_table,
                        interner,
                        file_id,
                        impl_target.target_scope,
                        false,
                        effective_owner_def,
                        impl_view.members,
                        source,
                        token_buffer,
                        cst_arena,
                        ast_arena,
                        extra_ends,
                        if (target_ord == 0) diagnostic_sink else null,
                    );
                    const post_sym_len = sym_table.symbols.items.len;
                    const clamped_ord: u16 = @intCast(@min(target_ord, std.math.maxInt(u16)));
                    var sym_i = pre_sym_len;
                    while (sym_i < post_sym_len) : (sym_i += 1) {
                        const added_idx = SymbolIndex.fromInt(@intCast(sym_i));
                        const added_sym = &sym_table.symbols.items[sym_i];
                        if (added_sym.scope_id == impl_target.target_scope) {
                            if (!target_type_node.isNone()) {
                                try sym_table.impl_member_target_node.put(
                                    sym_table.allocator,
                                    @intCast(sym_i),
                                    target_type_node,
                                );
                            }
                            try sym_table.impl_member_target_ord.put(
                                sym_table.allocator,
                                @intCast(sym_i),
                                clamped_ord,
                            );
                            if (header_meta.has_cfg_attr) {
                                added_sym.has_cfg_attr = true;
                                added_sym.enclosing_cfg_cst = item_cst;
                            }
                            if (header_meta.sym_extra_flags.is_no_fuzz_instrument) {
                                added_sym.sym_extra_flags.is_no_fuzz_instrument = true;
                            }
                            if (!impl_target.trait_sym_idx.isNone() and added_sym.kind == .fn_sym) {
                                try sym_table.impl_method_trait.put(
                                    sym_table.allocator,
                                    @intCast(sym_i),
                                    impl_target.trait_sym_idx,
                                );
                            }
                            if (!header_meta.allow_mask.isEmpty()) {
                                try sym_table.mergeSymbolAllowMask(added_idx, header_meta.allow_mask);
                            }
                            if (header_meta.has_deprecated_meta and sym_table.getDeprecatedMeta(added_idx) == null) {
                                if (header_meta.deprecated_meta.is_deprecated) {
                                    added_sym.extra_flags.is_deprecated = true;
                                }
                                try sym_table.setDeprecatedMeta(added_idx, header_meta.deprecated_meta);
                            }
                        }
                    }
                    const is_unresolved_scope = !impl_target.target_scope.isNone() and
                        impl_target.target_scope.asInt() < sym_table.scope_arena.scopes.len and
                        sym_table.scope_arena.scopes.get(impl_target.target_scope.asInt()).kind == .impl_scope;
                    if (is_unresolved_scope or (!impl_view.trait_node.isNone() and impl_target.trait_sym_idx.isNone())) {
                        try forward_impls.append(sym_table.allocator, .{
                            .old_scope = impl_target.target_scope,
                            .def_id = effective_owner_def,
                            .item_node_idx = item_node_idx,
                            .item_cst = item_cst,
                            .target_node = target_type_node,
                            .target_ord = clamped_ord,
                            .sym_start = pre_sym_len,
                            .sym_end = post_sym_len,
                        });
                    }
                }
            },
            else => {},
        }
    }

    // Rebind any forward `impl` target slices whose nominal target type or trait was declared later in `enclosing_scope`:
    for (forward_impls.items) |fwd_impl| {
        const impl_ast = ast_arena.getNode(fwd_impl.item_node_idx);
        const fwd_view = ast_arena.getImplDeclView(fwd_impl.item_node_idx, extra_ends);
        const rebound = try resolveImplTargetScopeForTargetNode(
            sym_table,
            interner,
            file_id,
            enclosing_scope,
            fwd_impl.def_id,
            fwd_impl.item_cst,
            impl_ast,
            fwd_view.trait_node,
            fwd_impl.target_node,
            source,
            token_buffer,
            cst_arena,
            ast_arena,
        );
        const has_rebound_scope = rebound.target_scope != fwd_impl.old_scope and
            !rebound.target_scope.isNone() and
            rebound.target_scope.asInt() < sym_table.scope_arena.scopes.len and
            sym_table.scope_arena.scopes.get(rebound.target_scope.asInt()).kind == .nominal_type_scope;
        if (!has_rebound_scope and rebound.trait_sym_idx.isNone()) continue;

        var sym_i = fwd_impl.sym_start;
        while (sym_i < fwd_impl.sym_end) : (sym_i += 1) {
            const sym_idx = SymbolIndex.fromInt(@intCast(sym_i));
            const sym_mut = &sym_table.symbols.items[sym_i];
            if (sym_mut.scope_id != fwd_impl.old_scope) continue;
            if (has_rebound_scope) {
                sym_mut.scope_id = rebound.target_scope;
                const mem_gop = try sym_table.scope_members.getOrPut(
                    sym_table.allocator,
                    rebound.target_scope.asInt(),
                );
                if (!mem_gop.found_existing) mem_gop.value_ptr.* = .empty;
                try mem_gop.value_ptr.append(sym_table.allocator, sym_idx);
                const new_key = packScopedSymbolKey(rebound.target_scope, sym_mut.name, sym_mut.namespace);
                if (!sym_table.scoped_map.contains(new_key)) {
                    try sym_table.scoped_map.put(sym_table.allocator, new_key, sym_idx);
                }
            }
            if (!rebound.trait_sym_idx.isNone() and sym_mut.kind == .fn_sym) {
                try sym_table.impl_method_trait.put(
                    sym_table.allocator,
                    @intCast(sym_i),
                    rebound.trait_sym_idx,
                );
            }
        }
    }

    // Rehome top-level `@constructor` `.fn_sym` declarations into a same-name nominal type's `target_scope` (`ADR-STD09-D`):
    if (enclosing_owner_def.isNone()) {
        const RehomedConstructor = struct {
            /// Top-level `@constructor` `.fn_sym` handle to move out of `enclosing_scope`.
            fn_idx: SymbolIndex,
            /// Destination `.nominal_type_scope` owned by the same-name nominal type.
            target_scope: ScopeId,
        };
        var rehomed_ctors: std.ArrayListUnmanaged(RehomedConstructor) = .empty;
        defer rehomed_ctors.deinit(sym_table.allocator);

        for (sym_table.getScopeMembers(enclosing_scope)) |cand_idx| {
            const cand_sym = sym_table.getSymbol(cand_idx).*;
            if (cand_sym.kind != .fn_sym or !cand_sym.extra_flags.is_constructor or
                cand_sym.sym_extra_flags.is_tuple_struct_ctor or
                !cand_sym.owner_def_id.isNone() or cand_sym.flags.is_imported)
            {
                continue;
            }
            const nom_idx = sym_table.lookupInScopeDirect(
                enclosing_scope,
                cand_sym.name,
                NamespaceMask.TYPE_ONLY,
            );
            if (nom_idx.isNone()) continue;
            const nom_sym = sym_table.getSymbol(nom_idx).*;
            if ((nom_sym.kind == .struct_sym or nom_sym.kind == .enum_sym or nom_sym.kind == .union_sym) and
                !nom_sym.target_scope.isNone())
            {
                try rehomed_ctors.append(sym_table.allocator, .{
                    .fn_idx = cand_idx,
                    .target_scope = nom_sym.target_scope,
                });
            }
        }

        if (rehomed_ctors.items.len > 0) {
            var emptied_groups: std.ArrayListUnmanaged(SymbolIndex) = .empty;
            defer emptied_groups.deinit(sym_table.allocator);

            // [1] Detach rehomed constructors from `enclosing_scope`'s `.value_ns` lookup table and overload sets:
            for (rehomed_ctors.items) |rehomed| {
                const fn_rec = sym_table.getSymbol(rehomed.fn_idx).*;
                const old_key = packScopedSymbolKey(enclosing_scope, fn_rec.name, .value_ns);
                if (sym_table.scoped_map.get(old_key)) |mapped_idx| {
                    if (mapped_idx == rehomed.fn_idx) {
                        _ = sym_table.scoped_map.remove(old_key);
                    } else if (sym_table.getSymbol(mapped_idx).kind == .overload_group_sym) {
                        const ov_idx = sym_table.getSymbol(mapped_idx).target_symbol.asInt();
                        if (ov_idx < sym_table.overload_sets.items.len) {
                            const members_ptr = &sym_table.overload_sets.items[ov_idx].members;
                            var write_i: usize = 0;
                            for (members_ptr.items) |ov_mem_idx| {
                                if (ov_mem_idx != rehomed.fn_idx) {
                                    members_ptr.items[write_i] = ov_mem_idx;
                                    write_i += 1;
                                }
                            }
                            members_ptr.items.len = write_i;
                            if (members_ptr.items.len == 0) {
                                _ = sym_table.scoped_map.remove(old_key);
                                try emptied_groups.append(sym_table.allocator, mapped_idx);
                            } else if (members_ptr.items.len == 1) {
                                try sym_table.scoped_map.put(
                                    sym_table.allocator,
                                    old_key,
                                    members_ptr.items[0],
                                );
                                try emptied_groups.append(sym_table.allocator, mapped_idx);
                            }
                        }
                    }
                }
            }

            // [2] Compact `enclosing_scope`'s `scope_members` slice in place:
            if (sym_table.scope_members.getPtr(enclosing_scope.asInt())) |enc_members| {
                var write_i: usize = 0;
                for (enc_members.items) |mem_idx| {
                    var should_remove = false;
                    for (rehomed_ctors.items) |rehomed| {
                        if (rehomed.fn_idx == mem_idx) {
                            should_remove = true;
                            break;
                        }
                    }
                    if (!should_remove) {
                        for (emptied_groups.items) |grp_idx| {
                            if (grp_idx == mem_idx) {
                                should_remove = true;
                                break;
                            }
                        }
                    }
                    if (!should_remove) {
                        enc_members.items[write_i] = mem_idx;
                        write_i += 1;
                    }
                }
                enc_members.items.len = write_i;
            }

            // [3] Register each rehomed constructor in `nom_sym.target_scope` (preserving `owner_def_id = .NONE` & `def_id`):
            for (rehomed_ctors.items) |rehomed| {
                sym_table.getSymbolMut(rehomed.fn_idx).scope_id = rehomed.target_scope;
                const fn_rec = sym_table.getSymbol(rehomed.fn_idx).*;
                const mem_gop = try sym_table.scope_members.getOrPut(
                    sym_table.allocator,
                    rehomed.target_scope.asInt(),
                );
                if (!mem_gop.found_existing) mem_gop.value_ptr.* = .empty;
                try mem_gop.value_ptr.append(sym_table.allocator, rehomed.fn_idx);

                const new_key = packScopedSymbolKey(rehomed.target_scope, fn_rec.name, .value_ns);
                if (sym_table.scoped_map.get(new_key)) |existing_idx| {
                    const existing = sym_table.getSymbol(existing_idx).*;
                    if (fn_rec.flags.is_overload and existing.flags.is_overload and
                        (existing.kind == .fn_sym or existing.kind == .overload_group_sym))
                    {
                        const merged_vis: Visibility = @fromBackingInt(
                            @max(@backingInt(existing.visibility), @backingInt(fn_rec.visibility)),
                        );
                        if (existing.kind == .overload_group_sym) {
                            const ov_idx = existing.target_symbol.asInt();
                            try sym_table.overload_sets.items[ov_idx].members.append(
                                sym_table.allocator,
                                rehomed.fn_idx,
                            );
                            sym_table.getSymbolMut(existing_idx).visibility = merged_vis;
                            sym_table.getSymbolMut(existing_idx).flags.is_pub = (merged_vis == .public);
                        } else {
                            const ov_set_idx: u32 = @intCast(sym_table.overload_sets.items.len);
                            var new_ov_set = OverloadSet{
                                .name = fn_rec.name,
                                .scope_id = rehomed.target_scope,
                            };
                            try new_ov_set.members.append(sym_table.allocator, existing_idx);
                            try new_ov_set.members.append(sym_table.allocator, rehomed.fn_idx);
                            try sym_table.overload_sets.append(sym_table.allocator, new_ov_set);

                            const group_sym_idx = try sym_table.appendSymbol(.{
                                .name = fn_rec.name,
                                .name_text = fn_rec.name_text,
                                .kind = .overload_group_sym,
                                .namespace = .value_ns,
                                .visibility = merged_vis,
                                .flags = .{
                                    .is_pub = (merged_vis == .public),
                                    .is_overload = true,
                                },
                                .scope_id = rehomed.target_scope,
                                .decl_span = existing.decl_span,
                                .target_symbol = SymbolIndex.fromInt(ov_set_idx),
                            });
                            try sym_table.scoped_map.put(sym_table.allocator, new_key, group_sym_idx);
                        }
                    } else if (!existing.has_cfg_attr and !fn_rec.has_cfg_attr) {
                        if (diagnostic_sink) |sink| {
                            try emitDuplicateDefinitionDiagnostic(
                                sink,
                                fn_rec.name_text,
                                fn_rec.decl_span,
                                existing.decl_span,
                                true,
                            );
                        }
                    }
                } else {
                    try sym_table.scoped_map.put(sym_table.allocator, new_key, rehomed.fn_idx);
                }
            }
        }
    }
}

/// Returns `true` if `sink` already contains a diagnostic with `code` overlapping `span`.
fn hasDiagnosticAtSpan(sink: *const DiagnosticSink, code: DiagnosticCode, span: Span) bool {
    for (sink.asSlice()) |existing| {
        if (existing.code == code and
            existing.primary_span.file_id == span.file_id and
            existing.primary_span.start_byte <= span.end_byte and
            span.start_byte <= existing.primary_span.end_byte)
        {
            return true;
        }
    }
    return false;
}

/// Emits deduplicated `E0403` for a malformed, blanket, or unknown `@allow(…)` attribute argument.
fn emitInvalidAllowAttrDiagnostic(
    sink: ?*DiagnosticSink,
    span: Span,
    message: []const u8,
    primary_label: []const u8,
    bad_lint_name: ?[]const u8,
) !void {
    const active_sink = sink orelse return;
    if (span.file_id.isNone()) return;
    if (hasDiagnosticAtSpan(active_sink, .e0403_unresolved_symbol, span)) return;

    const arena_alloc = active_sink.arena.asAllocator();
    const msg_owned = try arena_alloc.dupe(u8, message);
    const label_owned = try arena_alloc.dupe(u8, primary_label);
    const labels = [1]LabeledSpan{
        .{ .span = span, .label = label_owned, .style = .primary },
    };

    var best_suggestion: ?[]const u8 = null;
    if (bad_lint_name) |bad_name| {
        if (bad_name.len >= 2 and !std.mem.eql(u8, bad_name, "all") and !std.mem.eql(u8, bad_name, "warnings")) {
            var best_dist: u16 = 4;
            for (ALLOW_LINT_NAMES) |cand| {
                const dist = computeEditDistance(bad_name, cand);
                if (dist > 0 and dist < best_dist) {
                    best_dist = dist;
                    best_suggestion = cand;
                }
            }
        }
    }

    if (best_suggestion) |suggested| {
        const notes = [1][]const u8{
            try std.fmt.allocPrint(arena_alloc, "help: did you mean `{s}`?", .{suggested}),
        };
        _ = try active_sink.emit(.{
            .code = .e0403_unresolved_symbol,
            .severity = .err,
            .primary_span = span,
            .message = msg_owned,
            .labels = &labels,
            .notes = &notes,
        });
    } else {
        _ = try active_sink.emit(.{
            .code = .e0403_unresolved_symbol,
            .severity = .err,
            .primary_span = span,
            .message = msg_owned,
            .labels = &labels,
        });
    }
}

/// Decodes and interns an attribute string literal token `str_tok` into `interner` (`SymbolId.empty` when `interner == null`).
fn internDecodedAttrStringToken(
    source: []const u8,
    token_buffer: *const TokenBuffer,
    str_tok: TokenIndex,
    interner_opt: ?*StringInterner,
) !SymbolId {
    const str_interner = interner_opt orelse return .empty;
    const raw_str = extractTokenSlice(source, token_buffer, str_tok);
    if (raw_str.len == 0) return .empty;
    var stack_buf: [4096]u8 = undefined;
    var fba = std.heap.FixedBufferAllocator.init(&stack_buf);
    if (decodeDr24PlainStringAlloc(fba.allocator(), raw_str)) |cooked_stack| {
        return str_interner.intern(cooked_stack);
    } else |_| {}
    const backing = str_interner.backing_allocator;
    if (decodeDr24PlainStringAlloc(backing, raw_str)) |cooked_heap| {
        defer backing.free(cooked_heap);
        return str_interner.intern(cooked_heap);
    } else |_| {
        var unesc_buf: [256]u8 = undefined;
        return str_interner.intern(unquoteAttrStringLexeme(raw_str, &unesc_buf));
    }
}

/// Emits `W0403` into `sink` when `raw_sym_idx` unwraps to a `@deprecated` symbol and `is_suppressed` is `false`.
fn emitUseOrPathDeprecatedIfNeeded(
    sym_table: *const SymbolTable,
    interner: *const StringInterner,
    caller_scope: ScopeId,
    is_suppressed: bool,
    raw_sym_idx: SymbolIndex,
    ref_span: Span,
    diagnostic_sink: ?*DiagnosticSink,
) !void {
    if (is_suppressed or raw_sym_idx.isNone() or ref_span.file_id.isNone()) return;
    const sink = diagnostic_sink orelse return;
    if (sym_table.scope_arena.isInsideDeprecated(caller_scope)) return;

    const target_idx = if (sym_table.getDeprecatedMeta(raw_sym_idx) != null)
        raw_sym_idx
    else
        sym_table.unwrapAliasSymbolIdx(raw_sym_idx);
    const meta = sym_table.getDeprecatedMeta(target_idx) orelse return;
    if (!meta.is_deprecated) return;

    for (sink.asSlice()) |existing| {
        if (existing.code == .w0403_deprecated_symbol and
            existing.primary_span.file_id == ref_span.file_id and
            existing.primary_span.start_byte == ref_span.start_byte and
            existing.primary_span.end_byte == ref_span.end_byte)
        {
            return;
        }
    }
    try emitDeprecatedSymbolWarning(sink, interner, sym_table.getSymbol(target_idx), meta, ref_span, null);
}

// ------------------------------------- PUBLIC API --------------------------------------

// ------------------------ Scope Arena -------------------------

/// Contiguous Structure-of-Arrays lexical and module scope arena indexed by `ScopeId`.
pub const ScopeArena = struct {
    /// Backing allocator for the SoA scope columns.
    allocator: std.mem.Allocator,
    /// SoA storage of `ScopeRecord` items.
    scopes: std.MultiArrayList(ScopeRecord) = .empty,

    /// Initializes an empty `ScopeArena` bound to `allocator`.
    pub fn init(allocator: std.mem.Allocator) ScopeArena {
        return .{ .allocator = allocator };
    }

    /// Releases all scope storage.
    pub fn deinit(self: *ScopeArena) void {
        self.scopes.deinit(self.allocator);
        self.* = undefined;
    }

    /// Clears all scopes while retaining allocated capacity.
    pub fn resetRetainingCapacity(self: *ScopeArena) void {
        self.scopes.shrinkRetainingCapacity(0);
    }

    /// Allocates a new `ScopeRecord` and returns its `ScopeId`, inheriting flags, `pkg_id`, and module links.
    pub fn allocScope(
        self: *ScopeArena,
        kind: ScopeKind,
        parent: ScopeId,
        owner_def_id: DefId,
        file_id: FileId,
        extra_flags: ScopeFlags,
    ) !ScopeId {
        var merged_flags = extra_flags;
        var merged_allow = AllowLintMask{};
        var enclosing_mod: ScopeId = .none;
        var parent_mod: ScopeId = .none;
        var inherited_pkg: PackageId = .root;
        var depth: u16 = 0;

        if (!parent.isNone() and parent.asInt() < self.scopes.len) {
            const parent_rec = self.scopes.get(parent.asInt());
            if (parent_rec.depth >= MAX_SCOPE_DEPTH) return error.ScopeDepthExceeded;
            depth = parent_rec.depth + 1;
            merged_flags.is_unsafe_context = merged_flags.is_unsafe_context or parent_rec.flags.is_unsafe_context;
            merged_flags.is_async_context = merged_flags.is_async_context or parent_rec.flags.is_async_context;
            merged_flags.is_comptime_context = merged_flags.is_comptime_context or parent_rec.flags.is_comptime_context;
            merged_flags.is_inside_loop = merged_flags.is_inside_loop or
                parent_rec.flags.is_inside_loop or
                (kind == .loop_scope);
            merged_flags.is_inside_fallible_fn = merged_flags.is_inside_fallible_fn or
                parent_rec.flags.is_inside_fallible_fn;
            merged_flags.is_inside_subscript = merged_flags.is_inside_subscript or
                parent_rec.flags.is_inside_subscript;
            merged_flags.is_inside_deprecated = merged_flags.is_inside_deprecated or
                parent_rec.flags.is_inside_deprecated;
            merged_allow = parent_rec.allow_mask;
            if (parent_rec.kind != .global_prelude) {
                inherited_pkg = parent_rec.pkg_id;
            }
            if (kind == .module_scope) {
                enclosing_mod = ScopeId.fromInt(@intCast(self.scopes.len));
                if (!parent_rec.enclosing_module.isNone() and parent_rec.kind != .global_prelude) {
                    parent_mod = parent_rec.enclosing_module;
                }
            } else {
                enclosing_mod = parent_rec.enclosing_module;
                parent_mod = parent_rec.parent_module;
            }
        } else if (kind == .module_scope) {
            enclosing_mod = ScopeId.fromInt(@intCast(self.scopes.len));
        }

        const new_id = ScopeId.fromInt(@intCast(self.scopes.len));
        try self.scopes.append(self.allocator, .{
            .kind = kind,
            .flags = merged_flags,
            .allow_mask = merged_allow,
            .parent = parent,
            .enclosing_module = enclosing_mod,
            .parent_module = parent_mod,
            .pkg_id = inherited_pkg,
            .owner_def_id = owner_def_id,
            .owner_symbol = .none,
            .file_id = file_id,
            .depth = depth,
        });
        return new_id;
    }

    /// Records `owner_sym` as the direct owning container symbol of `scope_id`.
    pub fn setScopeOwnerSymbol(self: *ScopeArena, scope_id: ScopeId, owner_sym: SymbolIndex) void {
        if (scope_id.isNone() or owner_sym.isNone() or scope_id.asInt() >= self.scopes.len) return;
        self.scopes.items(.owner_symbol)[scope_id.asInt()] = owner_sym;
    }

    /// ORs `mask` into `scope_id`'s `allow_mask` when `scope_id` is valid.
    pub fn addAllowMask(self: *ScopeArena, scope_id: ScopeId, mask: AllowLintMask) void {
        if (mask.isEmpty() or scope_id.isNone() or scope_id.asInt() >= self.scopes.len) return;
        const allow_col = self.scopes.items(.allow_mask);
        allow_col[scope_id.asInt()] = allow_col[scope_id.asInt()].merge(mask);
    }

    /// Returns the inherited `AllowLintMask` active in `scope_id` (walking `parent` dynamically for late additions).
    pub fn getAllowMask(self: *const ScopeArena, scope_id: ScopeId) AllowLintMask {
        var combined = AllowLintMask{};
        var cursor = scope_id;
        var steps: usize = 0;
        while (!cursor.isNone() and cursor.asInt() < self.scopes.len and steps <= MAX_SCOPE_DEPTH) : (steps += 1) {
            const rec = self.scopes.get(cursor.asInt());
            combined = combined.merge(rec.allow_mask);
            cursor = rec.parent;
        }
        return combined;
    }

    /// Marks `scope_id` as residing inside a `@deprecated` item (`W0403` self-exemption).
    pub fn setInsideDeprecated(self: *ScopeArena, scope_id: ScopeId) void {
        if (scope_id.isNone() or scope_id.asInt() >= self.scopes.len) return;
        self.scopes.items(.flags)[scope_id.asInt()].is_inside_deprecated = true;
    }

    /// Returns `true` if `scope_id` or any lexical ancestor scope is marked `is_inside_deprecated`.
    pub fn isInsideDeprecated(self: *const ScopeArena, scope_id: ScopeId) bool {
        var cursor = scope_id;
        var steps: usize = 0;
        while (!cursor.isNone() and cursor.asInt() < self.scopes.len and steps <= MAX_SCOPE_DEPTH) : (steps += 1) {
            const rec = self.scopes.get(cursor.asInt());
            if (rec.flags.is_inside_deprecated) return true;
            cursor = rec.parent;
        }
        return false;
    }

    /// Retrieves the `ScopeRecord` for `scope_id` in $O(1)$ time.
    pub inline fn getScope(self: *const ScopeArena, scope_id: ScopeId) ScopeRecord {
        std.debug.assert(!scope_id.isNone() and scope_id.asInt() < self.scopes.len);
        return self.scopes.get(scope_id.asInt());
    }

    /// Updates `parent_module` on `mod_scope` when binding an external `mod child;` file scope.
    pub fn setParentModule(self: *ScopeArena, mod_scope: ScopeId, parent_mod_scope: ScopeId) void {
        if (mod_scope.isNone() or mod_scope.asInt() >= self.scopes.len) return;
        if (mod_scope == parent_mod_scope) return;
        self.scopes.items(.parent_module)[mod_scope.asInt()] = parent_mod_scope;
    }

    /// Updates `pkg_id` on `scope_id` and any scopes already allocated in the same `file_id`.
    pub fn setScopePackageId(self: *ScopeArena, scope_id: ScopeId, pkg_id: PackageId) void {
        if (scope_id.isNone() or scope_id.asInt() >= self.scopes.len) return;
        if (self.scopes.items(.pkg_id)[scope_id.asInt()] == pkg_id) return;
        const target_file = self.scopes.items(.file_id)[scope_id.asInt()];
        self.scopes.items(.pkg_id)[scope_id.asInt()] = pkg_id;
        if (!target_file.isNone()) {
            const file_col = self.scopes.items(.file_id);
            const pkg_col = self.scopes.items(.pkg_id);
            var i: usize = 1;
            while (i < self.scopes.len) : (i += 1) {
                if (file_col[i] == target_file) pkg_col[i] = pkg_id;
            }
        }
    }

    /// Resolves the immediate parent `.module_scope` of `mod_scope` (`.none` at a package root).
    pub fn findImmediateParentModule(self: *const ScopeArena, mod_scope: ScopeId) ScopeId {
        if (mod_scope.isNone() or mod_scope.asInt() >= self.scopes.len) return .none;
        const rec = self.scopes.get(mod_scope.asInt());
        if (!rec.parent_module.isNone() and rec.parent_module.asInt() != 0) {
            return rec.parent_module;
        }
        if (!rec.parent.isNone() and rec.parent.asInt() < self.scopes.len) {
            const parent_rec = self.scopes.get(rec.parent.asInt());
            if (parent_rec.kind != .global_prelude and !parent_rec.enclosing_module.isNone() and
                parent_rec.enclosing_module != mod_scope)
            {
                return parent_rec.enclosing_module;
            }
        }
        return .none;
    }

    /// Returns `true` if `inner_scope` is located inside (or is identical to) `target_module_scope`.
    pub fn isWithinModule(
        self: *const ScopeArena,
        inner_scope: ScopeId,
        target_module_scope: ScopeId,
    ) bool {
        if (target_module_scope.isNone() or target_module_scope.asInt() == 0) return true;
        var cursor = inner_scope;
        var steps: usize = 0;
        while (!cursor.isNone() and cursor.asInt() < self.scopes.len and steps <= MAX_SCOPE_DEPTH) : (steps += 1) {
            if (cursor == target_module_scope) return true;
            const rec = self.scopes.get(cursor.asInt());
            if (rec.enclosing_module == target_module_scope) return true;
            if (rec.kind == .module_scope and
                (rec.parent.isNone() or rec.parent.asInt() == 0) and
                !rec.parent_module.isNone() and
                rec.parent_module != cursor)
            {
                cursor = rec.parent_module;
            } else {
                cursor = rec.parent;
            }
        }
        return false;
    }

    /// Returns the total number of allocated scopes.
    pub inline fn countScopes(self: *const ScopeArena) usize {
        return self.scopes.len;
    }
};

// ------------------------ Symbol Table ------------------------

/// Metadata for a resolved `use` leaf specifier (`W0404` `unused-import` & `W0217` barrel check).
pub const UseLeafBindingRecord = struct {
    /// Owning source file of the `use` declaration.
    file_id: FileId,
    /// Owning `DefId` of the enclosing `use` item when top-level.
    def_id: DefId = .NONE,
    /// Lexical or module scope into which the import was bound.
    scope_id: ScopeId,
    /// Enclosing `.use_item` CST node.
    use_item_cst: CstNodeIndex,
    /// Specific leaf `.use_symbol_tree` / `.use_tree` CST node (or `.use_module_spec` for module alias).
    leaf_tree_cst: CstNodeIndex,
    /// Exact source span highlighted when this specifier is unused.
    report_span: Span,
    /// Created `.use_alias_sym` or `.module_sym` (`SymbolIndex.none` for `is_glob` / `as _`).
    alias_sym: SymbolIndex = .none,
    /// Unwrapped defining `SymbolIndex` for `W0217` intra-package barrel detour detection.
    target_sym: SymbolIndex = .none,
    /// Bound local identifier (`SymbolId.none` for `is_glob` / `as _`).
    bound_name: SymbolId = .none,
    /// Direct target `FileId` referenced by the `use` module specifier (`W0217`).
    imported_fid: FileId = .none,
    /// True defining `FileId` of `target_sym` after unwrapping `[Vis] use` re-exports (`W0217`).
    defining_fid: FileId = .none,
    /// Effective visibility of the `use` binding (`W0404` & `W0217` apply only when `.private`).
    visibility: Visibility = .private,
    /// Target module scope when `is_glob == true` (checked against `inactive_cfg_idents`).
    glob_target_scope: ScopeId = .none,
    /// `true` when this leaf is a wildcard import.
    is_glob: bool = false,
    /// `true` when explicitly bound to `_` (`use pkg/trait_mod.Trait as _;`), preserving it during pruning.
    is_exempt_underscore: bool = false,
};

/// Evaluation context passed via `ParserOptions.file_cfg_eval_ctx` for `11`-token `@cfg(…);` Early Cutoff.
pub const FileCfgEvalContext = struct {
    /// Active target and feature `@cfg` evaluation environment for the file's package.
    cfg_env: CfgEnv,
    /// Source file handle being parsed.
    file_id: FileId = .none,
    /// Optional diagnostic sink receiving `@cfg` predicate syntax/feature errors.
    diagnostic_sink: ?*DiagnosticSink = null,
};

/// Classification of a `DR-30` `/` module specifier inside a header `.use_item`.
pub const ModuleSpecKind = enum(u8) {
    /// Relative current-directory path (`./pass1`, `./sub/helper`).
    relative_current = 0,
    /// Relative parent-directory climb (`../ir`, `../../common/types`).
    relative_parent = 1,
    /// Root-anchored package/stdlib path (`cx/fs`, `pkg/mir/ir`, `http_dep/client`, `cx`, `pkg`).
    rooted_path = 2,
    /// Inline quoted package specifier (`"github.com/org/pkg@1.2.0[/sub]"`).
    inline_package_string = 3,
};

/// Maximum slash-separated segment depth supported in a `DR-30` header `use` module specifier.
pub const MAX_USE_PATH_SEGMENTS: usize = 32;

/// Zero-allocation structural view over a `DR-30` dual-axis header `.use_item` CST node.
pub const HeaderUseSpecView = struct {
    /// Source buffer backing `segments`.
    source: []const u8 = "",
    /// Token buffer backing `segments`.
    token_buffer: ?*const TokenBuffer = null,
    /// Enclosing `.use_item` CST node index.
    use_item_cst: CstNodeIndex = .none,
    /// `.use_module_spec` CST node index (or `.use_tree` fallback on unmigrated recovery trees).
    module_spec_cst: CstNodeIndex = .none,
    /// Optional `.use_symbol_tree` (or `.use_tree`) CST node index following `.`.
    symbol_tree_cst: CstNodeIndex = .none,
    /// Bounding source span of the module specifier tokens.
    spec_span: Span = Span.ZERO,
    /// Bounding source span of the entire `.use_item`.
    decl_span: Span = Span.ZERO,
    /// Module specifier category (`./`, `../`, rooted, or inline `"…"` string).
    kind: ModuleSpecKind = .rooted_path,
    /// Number of leading `../` parent-directory hops when `kind == .relative_parent`.
    up_hops: u8 = 0,
    /// Slash-separated module segment tokens (`len == segment_count`).
    segments: [MAX_USE_PATH_SEGMENTS]TokenIndex = @splat(.none),
    /// Active count of tokens in `segments`.
    segment_count: u8 = 0,
    /// Quoted `.string_lit` token when `kind == .inline_package_string`.
    string_spec_token: TokenIndex = .none,
    /// Borrowed unquoted slice of `string_spec_token` (`""` otherwise).
    unquoted_string_spec: []const u8 = "",
    /// Optional module-level `as (<ident> | "_")` token before `&`, `.`, or `;`.
    mod_alias_token: TokenIndex = .none,
    /// Optional `&` (`TokenKind.amp`) connector token before `.SymbolTree` (`ADR-33A`).
    amp_token: TokenIndex = .none,
    /// Optional `.` (`TokenKind.dot`) projection token introducing `SymbolTree`.
    dot_token: TokenIndex = .none,
    /// Visibility modifier attached to the `.use_item`.
    visibility: Visibility = .private,
    /// `true` when the `.use_item` carries a leading `@cfg(…)` attribute.
    has_cfg_attr: bool = false,
    /// `true` when legacy dotted module path (`use a.b;`) without `.use_module_spec` was recovered.
    is_legacy_use_tree: bool = false,

    /// Returns `true` when `&` (`amp_token`) connects a dual module-and-symbol `use` statement (`ADR-33A`).
    pub inline fn hasDualAmp(self: *const HeaderUseSpecView) bool {
        return !self.amp_token.isNone();
    }

    /// Returns `true` when this `use` statement binds the default leaf module name (unaliased module-only or unaliased `& .` dual).
    pub inline fn bindsDefaultModule(self: *const HeaderUseSpecView) bool {
        return self.mod_alias_token.isNone() and (self.symbol_tree_cst.isNone() or self.hasDualAmp());
    }

    /// Returns the active slice of slash-separated module path segment tokens.
    pub inline fn asSegmentTokens(self: *const HeaderUseSpecView) []const TokenIndex {
        return self.segments[0..self.segment_count];
    }

    /// Returns the UTF-8 source lexeme slice for the `idx`-th module segment token.
    pub inline fn segmentSlice(self: *const HeaderUseSpecView, idx: usize) []const u8 {
        if (idx >= self.segment_count) return "";
        const buf_ptr = self.token_buffer orelse return "";
        return extractTokenSlice(self.source, buf_ptr, self.segments[idx]);
    }
};

/// Access verdict returned by `SymbolTable.classifyModuleImportAccess` (`DR-30` `ADR-30C`–`30D`, `E0025`).
pub const ModuleImportAccessVerdict = enum(u8) {
    /// `caller_fid` is permitted to import `target_fid`.
    allowed = 0,
    /// `target_fid` resides under `**/internal/**` and `caller_fid` is outside its owning directory subtree.
    jailed_internal = 1,
    /// Cross-package `target_fid` is excluded by `target_pkg`'s `[package].exports` globs.
    excluded_by_exports = 2,
    /// Cross-package `target_fid` exports zero `Visibility.public` (`pub`) items.
    zero_pub_external = 3,
};

/// Unresolved cross-file `[Vis] use` edge recorded during fixed-point iteration to detect `E0024` cycles.
pub const UnresolvedUseEdge = struct {
    /// Importing file handle.
    caller_fid: FileId,
    /// Local or re-exported binding identifier in `caller_fid`.
    bound_sym: SymbolId,
    /// Target imported file handle.
    target_fid: FileId,
    /// Requested symbol identifier inside `target_fid`.
    wanted_sym: SymbolId,
};

/// Cached `InternPool` `TypeId`s for the 10 built-in `cx.meta` reflection & string-builder types (`ADR-26C`).
pub const ReflectionMirrorTypeIds = struct {
    /// Cached `cx.meta.MetaTypeId` `TypeId` (canonical `ADR-26C` handle).
    meta_type_id_ty: mem_foundation.TypeId = .err_ty,
    /// Compatibility alias for `meta_type_id_ty`.
    meta_id_ty: mem_foundation.TypeId = .err_ty,
    /// Cached `cx.meta.PrimKind` `TypeId`.
    prim_kind_ty: mem_foundation.TypeId = .err_ty,
    /// Cached `cx.meta.VariantKind` `TypeId`.
    variant_kind_ty: mem_foundation.TypeId = .err_ty,
    /// Cached `cx.meta.FieldInfo` `TypeId`.
    field_info_ty: mem_foundation.TypeId = .err_ty,
    /// Cached `cx.meta.StructInfo` `TypeId`.
    struct_info_ty: mem_foundation.TypeId = .err_ty,
    /// Cached `cx.meta.VariantInfo` `TypeId`.
    variant_info_ty: mem_foundation.TypeId = .err_ty,
    /// Cached `cx.meta.EnumInfo` `TypeId`.
    enum_info_ty: mem_foundation.TypeId = .err_ty,
    /// Cached `cx.meta.TypeKind` `TypeId`.
    type_kind_ty: mem_foundation.TypeId = .err_ty,
    /// Cached `cx.meta.TypeInfo` `TypeId`.
    type_info_ty: mem_foundation.TypeId = .err_ty,
    /// Cached `cx.meta.ComptimeStrBuilder` `TypeId`.
    comptime_str_builder_ty: mem_foundation.TypeId = .err_ty,

    /// Discriminant for $O(1)$ reflection mirror type lookup in `ReflectionMirrorTypeIds.byName`.
    const MirrorKind = enum(u8) {
        /// `cx.meta.ComptimeStrBuilder`
        comptime_str_builder,
        /// `cx.meta.EnumInfo`
        enum_info,
        /// `cx.meta.FieldInfo`
        field_info,
        /// `cx.meta.MetaTypeId` (or bootstrap `MetaId`)
        meta_type_id,
        /// `cx.meta.PrimKind`
        prim_kind,
        /// `cx.meta.StructInfo`
        struct_info,
        /// `cx.meta.TypeInfo`
        type_info,
        /// `cx.meta.TypeKind`
        type_kind,
        /// `cx.meta.VariantInfo`
        variant_info,
        /// `cx.meta.VariantKind`
        variant_kind,
    };

    /// Static $O(1)$ lookup table mapping reflection mirror type names to `MirrorKind`.
    const MIRROR_KIND_MAP = std.StaticStringMap(MirrorKind).initComptime(.{
        .{ "ComptimeStrBuilder", .comptime_str_builder },
        .{ "EnumInfo", .enum_info },
        .{ "FieldInfo", .field_info },
        .{ "MetaId", .meta_type_id },
        .{ "MetaTypeId", .meta_type_id },
        .{ "PrimKind", .prim_kind },
        .{ "StructInfo", .struct_info },
        .{ "TypeInfo", .type_info },
        .{ "TypeKind", .type_kind },
        .{ "VariantInfo", .variant_info },
        .{ "VariantKind", .variant_kind },
    });

    /// Looks up one of the 10 reflection mirror `TypeId`s by name, returning `.err_ty` when unpopulated.
    pub fn byName(self: ReflectionMirrorTypeIds, name: []const u8) mem_foundation.TypeId {
        const mirror_kind = MIRROR_KIND_MAP.get(name) orelse return .err_ty;
        return switch (mirror_kind) {
            .comptime_str_builder => self.comptime_str_builder_ty,
            .enum_info => self.enum_info_ty,
            .field_info => self.field_info_ty,
            .meta_type_id => if (!self.meta_type_id_ty.isError()) self.meta_type_id_ty else self.meta_id_ty,
            .prim_kind => self.prim_kind_ty,
            .struct_info => self.struct_info_ty,
            .type_info => self.type_info_ty,
            .type_kind => self.type_kind_ty,
            .variant_info => self.variant_info_ty,
            .variant_kind => self.variant_kind_ty,
        };
    }
};

/// Unified symbol table owning `ScopeArena`, `SymbolRecord` storage, `OverloadSet`s, and module maps.
pub const SymbolTable = struct {
    /// Backing allocator for symbol records, scope maps, and overload sets.
    allocator: std.mem.Allocator,
    /// Lexical and module scope hierarchy arena.
    scope_arena: ScopeArena,
    /// Flat array of all resolved `SymbolRecord` items indexed by `SymbolIndex`.
    symbols: std.ArrayListUnmanaged(SymbolRecord) = .empty,
    /// $O(1)$ lookup map from `packScopedSymbolKey(scope_id, name, namespace)` to `SymbolIndex`.
    scoped_map: std.AutoHashMapUnmanaged(u64, SymbolIndex) = .empty,
    /// Per-scope symbol lists for deterministic iteration, glob `use *`, and unused-binding checks.
    scope_members: std.AutoHashMapUnmanaged(u32, std.ArrayListUnmanaged(SymbolIndex)) = .empty,
    /// Explicit `@overload` function and `subscript` groups indexed by `SymbolRecord.target_symbol.asInt()`.
    overload_sets: std.ArrayListUnmanaged(OverloadSet) = .empty,
    /// Maps `FileId.asInt()` to its root `.module_scope` `ScopeId`.
    file_module_scopes: std.AutoHashMapUnmanaged(u32, ScopeId) = .empty,
    /// Maps `FileId.asInt()` to its owning `PackageId` (`PackageId.root` by default).
    file_package_ids: std.AutoHashMapUnmanaged(u32, PackageId) = .empty,
    /// Maps `PackageId` to its root `.module_scope` `ScopeId` (`src/root.cx` or `src/main.cx`).
    package_root_scopes: std.AutoHashMapUnmanaged(PackageId, ScopeId) = .empty,
    /// Maps `(caller_pkg, alias_sym)` (`PkgDepKey`) to the declared dependency's root `.module_scope`.
    package_dep_scopes: std.AutoHashMapUnmanaged(PkgDepKey, ScopeId) = .empty,
    /// Set of `PackageId`s whose dependency tables are explicitly configured (disables flat `named_module_scopes`).
    configured_pkg_deps: std.AutoHashMapUnmanaged(PackageId, void) = .empty,
    /// `true` when a multi-package graph is mounted, preventing sibling `mod` items from clobbering `named_module_scopes`.
    is_flat_named_module_scopes_suppressed: bool = false,
    /// Set of `(pkg_id, feature_sym)` entries declared in `[features]` of each package's `corex.toml` (`E0435`).
    package_declared_features: std.AutoHashMapUnmanaged(PkgFeatureKey, void) = .empty,
    /// Set of `(pkg_id, feature_sym)` entries enabled by unified MVS/PubGrub feature resolution.
    package_enabled_features: std.AutoHashMapUnmanaged(PkgFeatureKey, void) = .empty,
    /// Set of `PackageId`s that registered an explicit `[features]` manifest table (enables per-pkg `E0435`).
    has_package_feature_manifest: std.AutoHashMapUnmanaged(PackageId, void) = .empty,
    /// Maps `PackageId` to its canonical `kebab-case` package name `SymbolId` (`E0012`).
    package_canonical_names: std.AutoHashMapUnmanaged(PackageId, SymbolId) = .empty,
    /// Maps `PackageId` to its interned SemVer label `StringId` (`E0012` & multi-pkg mangling).
    package_version_labels: std.AutoHashMapUnmanaged(PackageId, mem_foundation.StringId) = .empty,
    /// Full per-`PackageId` identity metadata (`canonical_name`, `version_text`, `display_alias`, `root_file_id`).
    package_metas: std.AutoHashMapUnmanaged(PackageId, PackageIdentityMeta) = .empty,
    /// Borrowed reference to the session `StringInterner` for $O(1)$ read-only feature/package lookups.
    interner_ref: ?*const StringInterner = null,
    /// Maps module `SymbolId.asInt()` to its root `.module_scope` `ScopeId` for cross-file `mod` / `use`.
    named_module_scopes: std.AutoHashMapUnmanaged(u32, ScopeId) = .empty,
    /// Maps `(file_id << 32) | mod_name_sym` to the bound external file's root `.module_scope` `ScopeId`.
    external_module_scopes: std.AutoHashMapUnmanaged(u64, ScopeId) = .empty,
    /// Maps `DefId.asInt()` to its primary `SymbolIndex`.
    def_to_symbol: std.AutoHashMapUnmanaged(u32, SymbolIndex) = .empty,
    /// Maps owning `DefId.asInt()` (`impl` or `@derive` nominal) to its ordered member `SymbolIndex` list.
    owner_def_members: std.AutoHashMapUnmanaged(u32, std.ArrayListUnmanaged(SymbolIndex)) = .empty,
    /// Maps nominal `TypeId.toU32()` to its defining `SymbolIndex` for field/variant/method lookup.
    type_to_symbol: std.AutoHashMapUnmanaged(u32, SymbolIndex) = .empty,
    /// Maps `.trait_scope` `ScopeId.asInt()` to its owning `.trait_sym` `SymbolIndex` in $O(1)$.
    trait_scope_to_symbol: std.AutoHashMapUnmanaged(u32, SymbolIndex) = .empty,
    /// Maps `.trait_sym` `SymbolIndex.asInt()` to its resolved `: SuperTrait` header constraint `TypeId`.
    trait_super_bounds: std.AutoHashMapUnmanaged(u32, mem_foundation.TypeId) = .empty,
    /// Registered `@from` (`FromError`) `(source_err_ty, target_err_ty)` pairs for `?` upcasting (`DR-07`).
    from_error_pairs: std.AutoHashMapUnmanaged(u64, void) = .empty,
    /// Maps `(source_err_ty, target_err_ty)` to the conversion `fn` or `impl` `DefId` when backed by `@from`.
    from_error_fn_defs: std.AutoHashMapUnmanaged(u64, DefId) = .empty,
    /// Maps `(source_err_ty, target_err_ty)` to the conversion `fn` or `impl` method `SymbolIndex`.
    from_error_fn_syms: std.AutoHashMapUnmanaged(u64, SymbolIndex) = .empty,
    /// Registered `(target_ty, trait_sym_idx)` pairs from `impl Trait for Type` and `@derive(Trait)`.
    trait_impl_pairs: std.AutoHashMapUnmanaged(u64, void) = .empty,
    /// $O(1)$ index of `(target_ty, trait_name_sym_id)` pairs for built-in / `.std_core` trait `impl`s.
    std_trait_name_impl_pairs: std.AutoHashMapUnmanaged(u64, void) = .empty,
    /// $O(1)$ set of `target_ty.toU32()` keys with an explicit `Drop` or `AutoDrop` trait `impl`.
    drop_trait_impl_types: std.AutoHashMapUnmanaged(u32, void) = .empty,
    /// Registered `(target_ty, instantiated_trait_ty)` pairs for concrete generic trait implementations (`Handler[u8]`).
    trait_type_impl_pairs: std.AutoHashMapUnmanaged(u64, void) = .empty,
    /// Registered `(base_target_ty, trait_sym_idx)` pairs for parameterized generic trait implementations.
    generic_trait_blanket_pairs: std.AutoHashMapUnmanaged(u64, void) = .empty,
    /// Maps an `impl Trait for Type` method `SymbolIndex.asInt()` to its implemented `trait_sym` `SymbolIndex`.
    impl_method_trait: std.AutoHashMapUnmanaged(u32, SymbolIndex) = .empty,
    /// Maps an `impl` member `SymbolIndex.asInt()` to its target type AST `NodeIndex` (`ADR-26B` multi-target `impl`).
    impl_member_target_node: std.AutoHashMapUnmanaged(u32, NodeIndex) = .empty,
    /// Maps an `impl` member `SymbolIndex.asInt()` to its 0-based target ordinal `0..K` (`ADR-26B` multi-target `impl`).
    impl_member_target_ord: std.AutoHashMapUnmanaged(u32, u16) = .empty,
    /// Maps `FileId.asInt()` to its interned package-relative POSIX path (`"lib.cx"`, `"http/parser.cx"`).
    file_mod_rel_paths: std.AutoHashMapUnmanaged(u32, SymbolId) = .empty,
    /// Maps `FileId.asInt()` to its interned `DR-30` logical module stem (`""` for `lib.cx`/`main.cx`, `"http/parser"`).
    file_mod_stems: std.AutoHashMapUnmanaged(u32, SymbolId) = .empty,
    /// Maps `(caller_fid << 32) | use_item_cst` to the VFS-mounted target `FileId` for `DR-30` `use` resolution.
    use_spec_target_files: std.AutoHashMapUnmanaged(u64, FileId) = .empty,
    /// Maps `PackageId` to its explicit `[package].exports` compiled glob patterns (`ADR-30D`).
    package_export_globs: std.AutoHashMapUnmanaged(PackageId, []const pkg_manifest.CompiledGlob64) = .empty,
    /// Transient unresolved `[Vis] use` edges tracked across fixed-point rounds for `E0024` cycle detection.
    unresolved_use_edges: std.ArrayListUnmanaged(UnresolvedUseEdge) = .empty,
    /// Maps a function `SymbolIndex.asInt()` to its owned slice of `FnParamSpec` metadata (`SE-07`, `SE-11`).
    fn_param_specs: std.AutoHashMapUnmanaged(u32, []FnParamSpec) = .empty,
    /// Maps a generic item `SymbolIndex.asInt()` to its owned slice of `GenericParamSpec` metadata (`SE-10`).
    generic_param_specs: std.AutoHashMapUnmanaged(u32, []GenericParamSpec) = .empty,
    /// Sparse map of `extern` function/static FFI linkage and SAST contract metadata (`DR-10` §2.3).
    ffi_contracts: std.AutoHashMapUnmanaged(SymbolIndex, FfiFnContract) = .empty,
    /// Sparse map of `@deprecated` and `@fix_inline` metadata keyed by `SymbolIndex` (`DR-14` §2.2).
    deprecated_symbols: std.AutoHashMapUnmanaged(SymbolIndex, DeprecatedMeta) = .empty,
    /// Sparse map of per-declaration `@allow(…)` masks keyed by `SymbolIndex`.
    symbol_allow_masks: std.AutoHashMapUnmanaged(SymbolIndex, AllowLintMask) = .empty,
    /// Pre-registered or cached `(PackageId, StringId)` -> synthetic `@c_import` module `SymbolIndex` handles.
    c_import_modules: std.AutoHashMapUnmanaged(u64, SymbolIndex) = .empty,
    /// Optional on-demand loader invoked when `@c_import("header.h")` misses `c_import_modules`.
    c_import_loader: ?CImportModuleLoader = null,
    /// Deferred `use` imports queued during Pass 1 for Pass 2 cross-module resolution.
    pending_imports: std.ArrayListUnmanaged(PendingUseImport) = .empty,
    /// Global prelude `ScopeId` (`ScopeId.fromInt(0)`).
    prelude_scope: ScopeId = .none,
    /// Lazily populated `cx.meta` reflection module `ScopeId` (`DR-05` §3.3 & `DR-21` `ADR-21B`).
    cx_meta_scope: ScopeId = .none,
    /// Cached `TypeId`s of the 8 built-in `cx.meta` reflection mirror types (`STD-04`).
    reflection_mirror_types: ReflectionMirrorTypeIds = .{},
    /// Lazily resolved or synthesized `cx` unified standard library root `ScopeId` (`DR-21` `ADR-21B`).
    cx_root_scope: ScopeId = .none,
    /// Root module `ScopeId` of `stdlib/cx/mod.cx` supplying `cx` prelude exports to non-`core` files (`STD-01`).
    cx_prelude_scope: ScopeId = .none,
    /// Set of `FileId.asInt()` handles belonging to internal `core/` kernel sources (exempt from `cx_prelude_scope`).
    core_kernel_files: std.AutoHashMapUnmanaged(u32, void) = .empty,
    /// Inherent member `ScopeId` table indexed by static `TypeId` (`0..63`, e.g., `str` `16`, `SourceLoc` `45`, `FmtSpec` `46`).
    prim_inherent_scopes: [mem_foundation.TypeId.first_dynamic.toU32()]ScopeId = @splat(.none),
    /// Inherent member `ScopeId` populated by `stdlib` `impl[T] [T]` blocks (`SW-041`).
    generic_slice_inherent_scope: ScopeId = .none,
    /// Inherent member `ScopeId` populated by `stdlib` `impl [u8]` blocks (`SW-041`).
    u8_slice_inherent_scope: ScopeId = .none,
    /// Lazily resolved or synthesized `cx.sync.atomic` / `cx.atomic` module `ScopeId`.
    cx_atomic_scope: ScopeId = .none,
    /// Active binary entrypoint `FileId` during codegen `main` wrapper emission (`.none` when unset).
    active_entry_file_id: FileId = .none,
    /// `true` when compiling internal `core/` sources (`--internal-core` or `Durability.high`), suppressing `E0218`.
    is_internal_core: bool = false,
    /// `true` when `test "…"` and `bench "…"` items are active (`SE-16`); `false` skips them in $O(1)$.
    is_including_tests: bool = true,
    /// `true` in `corex lsp`/`fmt`/`upgrade` so inactive file-top `@cfg(…);` files retain local item symbols for IDE navigation.
    is_ide_lossless_mode: bool = false,
    /// Active `@cfg(expr)` target and build-mode evaluation context for `use` imports (`SE-18`).
    cfg_env: CfgEnv = .{},
    /// Interned `"ExpectAttr"` `SymbolId` for zero-shift built-in `@expect(…)` resolution (`DR-25`).
    expect_attr_name_id: SymbolId = .none,
    /// Per-leaf private `use` specifier bindings tracked for `W0404` (`unused-import`).
    use_leaf_records: std.ArrayListUnmanaged(UseLeafBindingRecord) = .empty,
    /// Maps `(scope_id << 32) | canonical_trait_sym_idx` to the `.use_alias_sym` importing that trait (`W0404`).
    trait_alias_by_scope_and_target: std.AutoHashMapUnmanaged(u64, SymbolIndex) = .empty,
    /// Active package `LintSettings` (`allowed_confusables`, etc.) consulted by `W0103` during scope checks.
    active_lint_settings: lint_filter.LintSettings = .{},

    /// Initializes a new `SymbolTable` and pre-populates the global prelude scope (`ScopeId` `0`).
    pub fn init(allocator: std.mem.Allocator, interner: *StringInterner) !SymbolTable {
        var self = SymbolTable{
            .allocator = allocator,
            .scope_arena = ScopeArena.init(allocator),
            .interner_ref = interner,
        };
        errdefer self.deinit();
        try self.populateGlobalPrelude(interner);
        return self;
    }

    /// Releases all owned symbol tables, overload sets, and scope arenas.
    pub fn deinit(self: *SymbolTable) void {
        for (self.overload_sets.items) |*ov_set| {
            ov_set.deinit(self.allocator);
        }
        self.overload_sets.deinit(self.allocator);

        var member_iter = self.scope_members.valueIterator();
        while (member_iter.next()) |list_ptr| {
            list_ptr.deinit(self.allocator);
        }
        self.scope_members.deinit(self.allocator);

        var owner_mem_iter = self.owner_def_members.valueIterator();
        while (owner_mem_iter.next()) |list_ptr| {
            list_ptr.deinit(self.allocator);
        }
        self.owner_def_members.deinit(self.allocator);

        var param_spec_iter = self.fn_param_specs.valueIterator();
        while (param_spec_iter.next()) |spec_slice_ptr| {
            self.allocator.free(spec_slice_ptr.*);
        }
        self.fn_param_specs.deinit(self.allocator);

        var generic_spec_iter = self.generic_param_specs.valueIterator();
        while (generic_spec_iter.next()) |spec_slice_ptr| {
            self.allocator.free(spec_slice_ptr.*);
        }
        self.generic_param_specs.deinit(self.allocator);

        var ffi_contract_iter = self.ffi_contracts.valueIterator();
        while (ffi_contract_iter.next()) |contract_ptr| {
            if (contract_ptr.param_contracts.len > 0) {
                self.allocator.free(contract_ptr.param_contracts);
            }
        }
        self.ffi_contracts.deinit(self.allocator);
        self.deprecated_symbols.deinit(self.allocator);
        self.symbol_allow_masks.deinit(self.allocator);
        self.c_import_modules.deinit(self.allocator);

        self.symbols.deinit(self.allocator);
        self.scoped_map.deinit(self.allocator);
        self.file_module_scopes.deinit(self.allocator);
        self.file_package_ids.deinit(self.allocator);
        self.core_kernel_files.deinit(self.allocator);
        self.package_root_scopes.deinit(self.allocator);
        self.package_dep_scopes.deinit(self.allocator);
        self.configured_pkg_deps.deinit(self.allocator);
        self.package_declared_features.deinit(self.allocator);
        self.package_enabled_features.deinit(self.allocator);
        self.has_package_feature_manifest.deinit(self.allocator);
        self.package_canonical_names.deinit(self.allocator);
        self.package_version_labels.deinit(self.allocator);
        self.package_metas.deinit(self.allocator);
        self.named_module_scopes.deinit(self.allocator);
        self.external_module_scopes.deinit(self.allocator);
        self.def_to_symbol.deinit(self.allocator);
        self.type_to_symbol.deinit(self.allocator);
        self.trait_scope_to_symbol.deinit(self.allocator);
        self.trait_super_bounds.deinit(self.allocator);
        self.from_error_pairs.deinit(self.allocator);
        self.from_error_fn_defs.deinit(self.allocator);
        self.from_error_fn_syms.deinit(self.allocator);
        self.trait_impl_pairs.deinit(self.allocator);
        self.std_trait_name_impl_pairs.deinit(self.allocator);
        self.drop_trait_impl_types.deinit(self.allocator);
        self.trait_type_impl_pairs.deinit(self.allocator);
        self.generic_trait_blanket_pairs.deinit(self.allocator);
        self.impl_method_trait.deinit(self.allocator);
        self.impl_member_target_node.deinit(self.allocator);
        self.impl_member_target_ord.deinit(self.allocator);
        self.file_mod_rel_paths.deinit(self.allocator);
        self.file_mod_stems.deinit(self.allocator);
        self.use_spec_target_files.deinit(self.allocator);
        self.package_export_globs.deinit(self.allocator);
        self.unresolved_use_edges.deinit(self.allocator);
        self.pending_imports.deinit(self.allocator);
        self.use_leaf_records.deinit(self.allocator);
        self.trait_alias_by_scope_and_target.deinit(self.allocator);
        self.scope_arena.deinit();
        self.* = undefined;
    }

    /// Resets the symbol table and re-initializes the global prelude while retaining allocated capacity.
    pub fn reset(self: *SymbolTable, interner: *StringInterner) !void {
        for (self.overload_sets.items) |*ov_set| {
            ov_set.deinit(self.allocator);
        }
        self.overload_sets.clearRetainingCapacity();

        var member_iter = self.scope_members.valueIterator();
        while (member_iter.next()) |list_ptr| {
            list_ptr.clearRetainingCapacity();
        }

        var owner_mem_reset_iter = self.owner_def_members.valueIterator();
        while (owner_mem_reset_iter.next()) |list_ptr| {
            list_ptr.clearRetainingCapacity();
        }

        var param_spec_iter = self.fn_param_specs.valueIterator();
        while (param_spec_iter.next()) |spec_slice_ptr| {
            self.allocator.free(spec_slice_ptr.*);
        }
        self.fn_param_specs.clearRetainingCapacity();

        var generic_spec_iter = self.generic_param_specs.valueIterator();
        while (generic_spec_iter.next()) |spec_slice_ptr| {
            self.allocator.free(spec_slice_ptr.*);
        }
        self.generic_param_specs.clearRetainingCapacity();

        var ffi_reset_iter = self.ffi_contracts.valueIterator();
        while (ffi_reset_iter.next()) |contract_ptr| {
            if (contract_ptr.param_contracts.len > 0) {
                self.allocator.free(contract_ptr.param_contracts);
            }
        }
        self.ffi_contracts.clearRetainingCapacity();
        self.deprecated_symbols.clearRetainingCapacity();
        self.symbol_allow_masks.clearRetainingCapacity();
        self.c_import_modules.clearRetainingCapacity();
        self.c_import_loader = null;

        self.symbols.clearRetainingCapacity();
        self.scoped_map.clearRetainingCapacity();
        self.file_module_scopes.clearRetainingCapacity();
        self.file_package_ids.clearRetainingCapacity();
        self.core_kernel_files.clearRetainingCapacity();
        self.package_root_scopes.clearRetainingCapacity();
        self.package_dep_scopes.clearRetainingCapacity();
        self.configured_pkg_deps.clearRetainingCapacity();
        self.is_flat_named_module_scopes_suppressed = false;
        self.package_declared_features.clearRetainingCapacity();
        self.package_enabled_features.clearRetainingCapacity();
        self.has_package_feature_manifest.clearRetainingCapacity();
        self.package_canonical_names.clearRetainingCapacity();
        self.package_version_labels.clearRetainingCapacity();
        self.package_metas.clearRetainingCapacity();
        self.interner_ref = interner;
        self.named_module_scopes.clearRetainingCapacity();
        self.external_module_scopes.clearRetainingCapacity();
        self.def_to_symbol.clearRetainingCapacity();
        self.type_to_symbol.clearRetainingCapacity();
        self.trait_scope_to_symbol.clearRetainingCapacity();
        self.trait_super_bounds.clearRetainingCapacity();
        self.from_error_pairs.clearRetainingCapacity();
        self.from_error_fn_defs.clearRetainingCapacity();
        self.from_error_fn_syms.clearRetainingCapacity();
        self.trait_impl_pairs.clearRetainingCapacity();
        self.std_trait_name_impl_pairs.clearRetainingCapacity();
        self.drop_trait_impl_types.clearRetainingCapacity();
        self.trait_type_impl_pairs.clearRetainingCapacity();
        self.generic_trait_blanket_pairs.clearRetainingCapacity();
        self.impl_method_trait.clearRetainingCapacity();
        self.impl_member_target_node.clearRetainingCapacity();
        self.impl_member_target_ord.clearRetainingCapacity();
        self.file_mod_rel_paths.clearRetainingCapacity();
        self.file_mod_stems.clearRetainingCapacity();
        self.use_spec_target_files.clearRetainingCapacity();
        self.package_export_globs.clearRetainingCapacity();
        self.unresolved_use_edges.clearRetainingCapacity();
        self.pending_imports.clearRetainingCapacity();
        self.use_leaf_records.clearRetainingCapacity();
        self.trait_alias_by_scope_and_target.clearRetainingCapacity();
        self.scope_arena.resetRetainingCapacity();
        self.cx_meta_scope = .none;
        self.reflection_mirror_types = .{};
        self.cx_root_scope = .none;
        self.cx_prelude_scope = .none;
        self.prim_inherent_scopes = @splat(.none);
        self.generic_slice_inherent_scope = .none;
        self.u8_slice_inherent_scope = .none;
        self.cx_atomic_scope = .none;
        self.active_entry_file_id = .none;
        self.is_internal_core = false;
        self.is_including_tests = true;
        self.cfg_env = .{};
        try self.populateGlobalPrelude(interner);
    }

    /// Associates `file_id` with `pkg_id` for `pub(pkg)` visibility verification (`ADR-22E`).
    pub fn setFilePackageId(self: *SymbolTable, file_id: FileId, pkg_id: PackageId) !void {
        if (file_id.isNone()) return;
        try self.file_package_ids.put(self.allocator, file_id.asInt(), pkg_id);
        if (self.file_module_scopes.get(file_id.asInt())) |mod_scope| {
            self.scope_arena.setScopePackageId(mod_scope, pkg_id);
        }
    }

    /// Returns the `PackageId` assigned to `file_id` (`.root` when unassigned).
    pub fn getFilePackageId(self: *const SymbolTable, file_id: FileId) PackageId {
        if (file_id.isNone()) return .root;
        return self.file_package_ids.get(file_id.asInt()) orelse .root;
    }

    /// Registers `mod_rel` (package-relative POSIX path, e.g., `"lib.cx"`, `"http/parser.cx"`) and its `DR-30` stem for `file_id`.
    pub fn setFileModRelPath(
        self: *SymbolTable,
        interner: *StringInterner,
        file_id: FileId,
        mod_rel: []const u8,
    ) !void {
        self.interner_ref = interner;
        if (file_id.isNone()) return;
        const rel_sym = try interner.intern(mod_rel);
        const stem_slice = computeModStemFromRelPath(mod_rel);
        const stem_sym = if (stem_slice.len > 0) try interner.intern(stem_slice) else SymbolId.empty;
        try self.file_mod_rel_paths.put(self.allocator, file_id.asInt(), rel_sym);
        try self.file_mod_stems.put(self.allocator, file_id.asInt(), stem_sym);
    }

    /// Returns the registered package-relative POSIX path for `file_id`, or `""` when unregistered.
    pub fn getFileModRelPath(self: *const SymbolTable, file_id: FileId) []const u8 {
        if (file_id.isNone()) return "";
        const interner = self.interner_ref orelse return "";
        const rel_sym = self.file_mod_rel_paths.get(file_id.asInt()) orelse return "";
        if (rel_sym.isNone() or rel_sym == .empty) return "";
        return interner.get(rel_sym);
    }

    /// Returns the `DR-30` logical module stem for `file_id` (`""` for package root or unregistered files).
    pub fn getFileModStem(self: *const SymbolTable, file_id: FileId) []const u8 {
        if (file_id.isNone()) return "";
        const interner = self.interner_ref orelse return "";
        const stem_sym = self.file_mod_stems.get(file_id.asInt()) orelse return "";
        if (stem_sym.isNone() or stem_sym == .empty) return "";
        return interner.get(stem_sym);
    }

    /// Records the VFS-resolved `target_fid` for `(caller_fid, use_item_cst)`.
    pub fn bindUseItemTargetFile(
        self: *SymbolTable,
        caller_fid: FileId,
        use_item_cst: CstNodeIndex,
        target_fid: FileId,
    ) !void {
        if (caller_fid.isNone() or use_item_cst.isNone() or target_fid.isNone()) return;
        try self.use_spec_target_files.put(
            self.allocator,
            packUseSpecTargetKey(caller_fid, use_item_cst),
            target_fid,
        );
    }

    /// Looks up the VFS-resolved `target_fid` bound to `(caller_fid, use_item_cst)`, or `null` if unmounted.
    pub fn lookupUseItemTargetFile(
        self: *const SymbolTable,
        caller_fid: FileId,
        use_item_cst: CstNodeIndex,
    ) ?FileId {
        if (caller_fid.isNone() or use_item_cst.isNone()) return null;
        return self.use_spec_target_files.get(packUseSpecTargetKey(caller_fid, use_item_cst));
    }

    /// Configures or clears `[package].exports` compiled glob patterns for `pkg_id`.
    pub fn setPackageExportPatterns(
        self: *SymbolTable,
        pkg_id: PackageId,
        opt_globs: ?[]const pkg_manifest.CompiledGlob64,
    ) !void {
        if (opt_globs) |globs| {
            try self.package_export_globs.put(self.allocator, pkg_id, globs);
        } else {
            _ = self.package_export_globs.remove(pkg_id);
        }
    }

    /// Returns `true` when `target_fid`'s module scope exports at least one `Visibility.public` (`pub`) item.
    pub fn isFileExportingAnyPublicItem(self: *const SymbolTable, target_fid: FileId) bool {
        if (target_fid.isNone()) return true;
        const mod_scope = self.file_module_scopes.get(target_fid.asInt()) orelse return true;
        if (mod_scope.isNone()) return true;
        for (self.getScopeMembers(mod_scope)) |mem_idx| {
            const mem_sym = self.getSymbol(mem_idx);
            if (mem_sym.flags.is_builtin) continue;
            if (mem_sym.visibility == .public) return true;
        }
        return false;
    }

    /// Evaluates `DR-30` `**/internal/**` jailing, `[package].exports`, and `0`-`pub` cross-package import rules (`E0025`).
    pub fn classifyModuleImportAccess(
        self: *const SymbolTable,
        caller_fid: FileId,
        target_fid: FileId,
    ) ModuleImportAccessVerdict {
        if (caller_fid.isNone() or target_fid.isNone() or caller_fid == target_fid) return .allowed;
        const caller_pkg = self.getFilePackageId(caller_fid);
        const target_pkg = self.getFilePackageId(target_fid);
        const target_stem = self.getFileModStem(target_fid);

        // [1] `**/internal/**` directory jailing (`ADR-30C`–`30D`):
        if (findInternalJailOwnerPrefix(target_stem)) |owner_prefix| {
            if (caller_pkg != target_pkg) return .jailed_internal;
            const caller_stem = self.getFileModStem(caller_fid);
            if (!isModuleStemPrefix(owner_prefix, caller_stem)) return .jailed_internal;
        }

        // [2] Cross-package `[package].exports` & `0`-`pub` module ban (`ADR-30D`):
        if (caller_pkg != target_pkg) {
            if (self.package_export_globs.get(target_pkg)) |export_globs| {
                var is_matched = false;
                const rel_path = self.getFileModRelPath(target_fid);
                for (export_globs) |glob| {
                    if (glob.matchesPath(target_stem) or
                        (rel_path.len > 0 and glob.matchesPath(rel_path)))
                    {
                        is_matched = true;
                        break;
                    }
                }
                if (!is_matched) return .excluded_by_exports;
            }
            if (!self.isFileExportingAnyPublicItem(target_fid)) {
                return .zero_pub_external;
            }
        }
        return .allowed;
    }

    /// Returns `true` iff `caller_fid` is permitted to `use` `target_fid` under `DR-30` jailing and export rules.
    pub fn canImportModule(self: *const SymbolTable, caller_fid: FileId, target_fid: FileId) bool {
        return self.classifyModuleImportAccess(caller_fid, target_fid) == .allowed;
    }

    /// Resolves the enclosing `ScopeId` holding owner generic parameters (`T`, `const N`) for `fn_sym_idx`.
    ///
    /// Handles shared inherent target scopes (`generic_slice_inherent_scope`, `prim_inherent_scopes`)
    /// where per-`impl` generic parameters live on an ancestor `.impl_scope` above `fn_sym.target_scope`.
    pub fn resolveEffectiveOwnerTypeParamScope(
        self: *const SymbolTable,
        fn_sym_idx: SymbolIndex,
    ) ScopeId {
        if (fn_sym_idx.isNone() or fn_sym_idx.asInt() >= self.symbols.items.len) return .none;
        const fn_sym = self.getSymbol(fn_sym_idx).*;
        if (!fn_sym.scope_id.isNone()) {
            const direct_kind = self.scope_arena.getScope(fn_sym.scope_id).kind;
            if (direct_kind == .nominal_type_scope or
                direct_kind == .trait_scope or
                direct_kind == .impl_scope)
            {
                for (self.getScopeMembers(fn_sym.scope_id)) |mem_idx| {
                    const mem_sym = self.getSymbol(mem_idx).*;
                    if ((mem_sym.kind == .type_param_sym and !mem_sym.type_id.isError()) or
                        (mem_sym.kind == .const_param_sym and !mem_sym.name.isNone()))
                    {
                        return fn_sym.scope_id;
                    }
                }
            }
        }
        if (!fn_sym.target_scope.isNone()) {
            var cur_scope = self.scope_arena.getScope(fn_sym.target_scope).parent;
            var hop: u32 = 0;
            while (!cur_scope.isNone() and hop < 8) : (hop += 1) {
                const sc_rec = self.scope_arena.getScope(cur_scope);
                if (sc_rec.kind != .impl_scope and cur_scope != self.generic_slice_inherent_scope) {
                    break;
                }
                for (self.getScopeMembers(cur_scope)) |mem_idx| {
                    const mem_sym = self.getSymbol(mem_idx).*;
                    if ((mem_sym.kind == .type_param_sym and !mem_sym.type_id.isError()) or
                        (mem_sym.kind == .const_param_sym and !mem_sym.name.isNone()))
                    {
                        return cur_scope;
                    }
                }
                cur_scope = sc_rec.parent;
            }
        }
        return fn_sym.scope_id;
    }

    /// Evaluates whether `vis` declared in `(def_fid, def_mod_scope, def_pkg_id)` is accessible from `(caller_fid, caller_scope, caller_pkg_id)`.
    pub fn isVisibilityAllowedForFile(
        self: *const SymbolTable,
        vis: Visibility,
        def_fid: FileId,
        def_mod_scope: ScopeId,
        def_pkg_id: PackageId,
        caller_fid: FileId,
        caller_scope: ScopeId,
        caller_pkg_id: PackageId,
    ) bool {
        const is_inline_mod = !def_fid.isNone() and !def_mod_scope.isNone() and
            (self.file_module_scopes.get(def_fid.asInt()) orelse def_mod_scope) != def_mod_scope;
        return switch (vis) {
            .public => true,
            .pub_pkg => def_pkg_id == caller_pkg_id or
                def_mod_scope.isNone() or
                self.scope_arena.isWithinModule(caller_scope, def_mod_scope),
            .pub_super => {
                if (def_pkg_id != caller_pkg_id) return false;
                if (!def_fid.isNone() and !caller_fid.isNone()) {
                    if (self.isCoreKernelFile(def_fid) != self.isCoreKernelFile(caller_fid)) return false;
                }
                if (is_inline_mod) {
                    return def_fid == caller_fid and
                        Visibility.pub_super.isVisibleFrom(
                            def_mod_scope,
                            def_pkg_id,
                            caller_scope,
                            caller_pkg_id,
                            &self.scope_arena,
                        );
                }
                if (!def_fid.isNone() and !caller_fid.isNone() and
                    (self.file_mod_stems.contains(def_fid.asInt()) or self.file_mod_stems.contains(caller_fid.asInt())))
                {
                    return isModuleStemPrefix(
                        computeSuperPrefix(self.getFileModStem(def_fid)),
                        self.getFileModStem(caller_fid),
                    );
                }
                return Visibility.pub_super.isVisibleFrom(
                    def_mod_scope,
                    def_pkg_id,
                    caller_scope,
                    caller_pkg_id,
                    &self.scope_arena,
                );
            },
            .private => {
                if (def_pkg_id != caller_pkg_id) return false;
                if (is_inline_mod) {
                    return def_fid == caller_fid and
                        self.scope_arena.isWithinModule(caller_scope, def_mod_scope);
                }
                if (!def_fid.isNone() and !caller_fid.isNone() and
                    (self.file_mod_stems.contains(def_fid.asInt()) or self.file_mod_stems.contains(caller_fid.asInt())))
                {
                    return def_fid == caller_fid;
                }
                return def_mod_scope.isNone() or self.scope_arena.isWithinModule(caller_scope, def_mod_scope);
            },
        };
    }

    /// Resolves the defining `(file_id, mod_scope, pkg_id)` of `sym` across shared or cross-file nominal scopes.
    inline fn resolveSymbolDefiningContext(
        self: *const SymbolTable,
        sym: *const SymbolRecord,
    ) struct {
        file_id: FileId,
        mod_scope: ScopeId,
        pkg_id: PackageId,
    } {
        const decl_scope = self.scope_arena.getScope(sym.scope_id);
        const def_fid: FileId = if (!sym.decl_span.file_id.isNone())
            sym.decl_span.file_id
        else
            decl_scope.file_id;
        if (!def_fid.isNone() and decl_scope.file_id != def_fid) {
            return .{
                .file_id = def_fid,
                .mod_scope = self.file_module_scopes.get(def_fid.asInt()) orelse decl_scope.enclosing_module,
                .pkg_id = self.getFilePackageId(def_fid),
            };
        }
        return .{
            .file_id = def_fid,
            .mod_scope = decl_scope.enclosing_module,
            .pkg_id = decl_scope.pkg_id,
        };
    }

    /// Returns `true` iff `caller_fid` can both import `sym_idx`'s defining module and access `sym_idx` (`W0217` & LSP auto-import).
    pub fn canAccessSymbolFromFile(
        self: *const SymbolTable,
        caller_fid: FileId,
        sym_idx: SymbolIndex,
    ) bool {
        if (caller_fid.isNone() or sym_idx.isNone() or sym_idx.asInt() >= self.symbols.items.len) return false;
        const resolved_idx = self.unwrapAliasSymbolIdx(sym_idx);
        if (resolved_idx.isNone() or resolved_idx.asInt() >= self.symbols.items.len) return false;
        const target_sym = self.getSymbol(resolved_idx);
        if (target_sym.flags.is_builtin) return true;
        if (target_sym.scope_id.isNone() or target_sym.scope_id.asInt() >= self.scope_arena.countScopes()) return false;

        const def_ctx = self.resolveSymbolDefiningContext(target_sym);
        if (!def_ctx.file_id.isNone() and !self.canImportModule(caller_fid, def_ctx.file_id)) return false;

        const caller_scope = self.file_module_scopes.get(caller_fid.asInt()) orelse ScopeId.none;
        const caller_pkg = self.getFilePackageId(caller_fid);
        return self.isVisibilityAllowedForFile(
            target_sym.visibility,
            def_ctx.file_id,
            def_ctx.mod_scope,
            def_ctx.pkg_id,
            caller_fid,
            caller_scope,
            caller_pkg,
        );
    }

    /// Returns `true` when `sym_idx` (after unwrapping `use` aliases) is a built-in or declared in `PackageId.std_core`.
    pub fn isStdCoreOrBuiltinSymbol(self: *const SymbolTable, sym_idx: SymbolIndex) bool {
        if (sym_idx.isNone() or sym_idx.asInt() >= self.symbols.items.len) return false;
        const resolved_idx = self.unwrapAliasSymbolIdx(sym_idx);
        if (resolved_idx.isNone() or resolved_idx.asInt() >= self.symbols.items.len) return false;
        const sym = self.getSymbol(resolved_idx).*;
        return sym.flags.is_builtin or self.getFilePackageId(sym.decl_span.file_id) == .std_core;
    }

    /// Returns `true` iff nominal field `member_sym_idx` on `owner_sym_idx` is accessible from `caller_fid` (`ADR-31A` / `ADR-31C`).
    pub fn isMemberVisibleFromFile(
        self: *const SymbolTable,
        owner_sym_idx: SymbolIndex,
        member_sym_idx: SymbolIndex,
        caller_fid: FileId,
    ) bool {
        if (caller_fid.isNone() or member_sym_idx.isNone() or member_sym_idx.asInt() >= self.symbols.items.len) {
            return true;
        }
        const mem_sym = self.getSymbol(member_sym_idx).*;
        if (mem_sym.visibility == .public) return true;
        if (mem_sym.flags.is_builtin) {
            if (mem_sym.visibility == .pub_pkg) {
                return self.getFilePackageId(caller_fid) == .std_core;
            }
            return false;
        }
        const owner_rec = if (!owner_sym_idx.isNone() and owner_sym_idx.asInt() < self.symbols.items.len)
            self.getSymbol(owner_sym_idx).*
        else
            mem_sym;
        const decl_scope_id = if (!mem_sym.scope_id.isNone()) mem_sym.scope_id else owner_rec.scope_id;
        if (decl_scope_id.isNone() or decl_scope_id.asInt() >= self.scope_arena.countScopes()) return true;
        const decl_scope = self.scope_arena.getScope(decl_scope_id);
        const def_fid: FileId = if (!owner_rec.decl_span.file_id.isNone())
            owner_rec.decl_span.file_id
        else if (!decl_scope.file_id.isNone())
            decl_scope.file_id
        else
            mem_sym.decl_span.file_id;
        const caller_scope = self.file_module_scopes.get(caller_fid.asInt()) orelse ScopeId.none;
        const caller_pkg = if (!caller_scope.isNone() and caller_scope.asInt() < self.scope_arena.countScopes())
            self.scope_arena.getScope(caller_scope).pkg_id
        else
            self.getFilePackageId(caller_fid);
        return self.isVisibilityAllowedForFile(
            mem_sym.visibility,
            def_fid,
            decl_scope.enclosing_module,
            decl_scope.pkg_id,
            caller_fid,
            caller_scope,
            caller_pkg,
        );
    }

    /// Marks `file_id` as an internal `core/` kernel source file (exempt from `cx_prelude_scope`).
    pub fn markCoreKernelFile(self: *SymbolTable, file_id: FileId) !void {
        if (file_id.isNone()) return;
        try self.core_kernel_files.put(self.allocator, file_id.asInt(), {});
    }

    /// Returns `true` if `file_id` belongs to the internal `core/` kernel source tree.
    pub inline fn isCoreKernelFile(self: *const SymbolTable, file_id: FileId) bool {
        if (file_id.isNone()) return false;
        return self.core_kernel_files.contains(file_id.asInt());
    }

    /// Returns `true` if `file_id` is permitted to import `core.*` directly (`false` for all `PackageId >= 2`).
    pub fn isCoreAllowedForFile(self: *const SymbolTable, file_id: FileId) bool {
        const pkg_id = self.getFilePackageId(file_id);
        if (pkg_id == .std_core) return true;
        if (pkg_id != .root) return false;
        return self.is_internal_core;
    }

    /// Registers `root_scope` as the package-root `.module_scope` for `pkg_id` (`use pkg.…`).
    pub fn setPackageRootScope(self: *SymbolTable, pkg_id: PackageId, root_scope: ScopeId) !void {
        if (root_scope.isNone()) return;
        try self.package_root_scopes.put(self.allocator, pkg_id, root_scope);
        self.scope_arena.setScopePackageId(root_scope, pkg_id);
    }

    /// Returns the registered package-root `ScopeId` for `pkg_id`, or `null` when unregistered.
    pub fn lookupPackageRootScope(self: *const SymbolTable, pkg_id: PackageId) ?ScopeId {
        if (self.package_root_scopes.get(pkg_id)) |root_scope| {
            if (!root_scope.isNone()) return root_scope;
        }
        return null;
    }

    /// Resolves the package-root `ScopeId` for `caller_file_id` (falling back to `file_module_scopes` or `fallback_scope`).
    pub fn resolveCallerPackageRootScope(
        self: *const SymbolTable,
        caller_file_id: FileId,
        fallback_scope: ScopeId,
    ) ScopeId {
        if (self.lookupPackageRootScope(self.getFilePackageId(caller_file_id))) |pkg_root| {
            return pkg_root;
        }
        if (!caller_file_id.isNone()) {
            if (self.file_module_scopes.get(caller_file_id.asInt())) |file_scope| {
                if (!file_scope.isNone()) return file_scope;
            }
        }
        return fallback_scope;
    }

    /// Binds `(caller_pkg_id, alias_sym)` to `target_root_scope` and marks `caller_pkg_id` dependency-isolated.
    pub fn bindPackageDepScope(
        self: *SymbolTable,
        caller_pkg_id: PackageId,
        alias_sym: SymbolId,
        target_root_scope: ScopeId,
    ) !void {
        try self.configured_pkg_deps.put(self.allocator, caller_pkg_id, {});
        if (!target_root_scope.isNone()) {
            try self.package_dep_scopes.put(
                self.allocator,
                .{ .caller_pkg = caller_pkg_id, .alias_sym = alias_sym },
                target_root_scope,
            );
        }
    }

    /// Marks `caller_pkg_id` as having an explicit dependency table (even when empty, disabling `named_module_scopes`).
    pub fn markPackageDepsConfigured(self: *SymbolTable, caller_pkg_id: PackageId) !void {
        try self.configured_pkg_deps.put(self.allocator, caller_pkg_id, {});
    }

    /// Looks up a declared external dependency root `ScopeId` for `(caller_file_id, alias_sym)`.
    pub fn lookupExternalPackageScope(
        self: *const SymbolTable,
        caller_file_id: FileId,
        alias_sym: SymbolId,
    ) ?ScopeId {
        const caller_pkg = self.getFilePackageId(caller_file_id);
        if (self.package_dep_scopes.get(.{ .caller_pkg = caller_pkg, .alias_sym = alias_sym })) |dep_scope| {
            if (!dep_scope.isNone()) return dep_scope;
        }
        if (self.configured_pkg_deps.contains(caller_pkg) or self.is_flat_named_module_scopes_suppressed) {
            return null;
        }
        if (self.named_module_scopes.get(alias_sym.asInt())) |legacy_scope| {
            if (!legacy_scope.isNone()) return legacy_scope;
        }
        return null;
    }

    /// Registers canonical package name and version label handles for `pkg_id` (`E0012` & mangling).
    pub fn setPackageOriginMetadata(
        self: *SymbolTable,
        interner: *const StringInterner,
        pkg_id: PackageId,
        canonical_name_sym: SymbolId,
        version_label_id: mem_foundation.StringId,
    ) !void {
        self.interner_ref = interner;
        try self.package_canonical_names.put(self.allocator, pkg_id, canonical_name_sym);
        try self.package_version_labels.put(self.allocator, pkg_id, version_label_id);
        const canon_slice = interner.get(canonical_name_sym);
        const ver_slice = interner.get(version_label_id);
        if (self.package_metas.getPtr(pkg_id)) |existing_meta| {
            existing_meta.canonical_name_sym = canonical_name_sym;
            existing_meta.canonical_name = canon_slice;
            existing_meta.version_text = ver_slice;
        } else {
            try self.package_metas.put(self.allocator, pkg_id, .{
                .pkg_id = pkg_id,
                .canonical_name_sym = canonical_name_sym,
                .canonical_name = canon_slice,
                .version_text = ver_slice,
            });
        }
    }

    /// Registers complete `PackageIdentityMeta` for `pkg_id`, synchronizing `package_canonical_names` and `package_version_labels`.
    pub fn setPackageIdentityMeta(
        self: *SymbolTable,
        interner: *StringInterner,
        pkg_id: PackageId,
        canonical_name: []const u8,
        version_text: []const u8,
        display_alias: []const u8,
        root_file_id: FileId,
    ) !void {
        self.interner_ref = interner;
        const canon_sym = try interner.intern(canonical_name);
        const ver_id = try interner.intern(version_text);
        const alias_id = if (display_alias.len > 0) try interner.intern(display_alias) else .empty;
        try self.package_canonical_names.put(self.allocator, pkg_id, canon_sym);
        try self.package_version_labels.put(self.allocator, pkg_id, ver_id);
        try self.package_metas.put(self.allocator, pkg_id, .{
            .pkg_id = pkg_id,
            .canonical_name_sym = canon_sym,
            .canonical_name = interner.get(canon_sym),
            .version_text = interner.get(ver_id),
            .display_alias = if (alias_id != .empty) interner.get(alias_id) else "",
            .root_file_id = root_file_id,
        });
    }

    /// Marks `pkg_id` as owning an explicit `[features]` manifest table so undeclared `@cfg` features emit `E0435`.
    pub fn registerPackageFeatureManifest(self: *SymbolTable, pkg_id: PackageId) !void {
        try self.has_package_feature_manifest.put(self.allocator, pkg_id, {});
    }

    /// Declares a valid `[features]` key `feature_sym` on `pkg_id` (and marks `has_package_feature_manifest`).
    pub fn declarePackageFeature(
        self: *SymbolTable,
        pkg_id: PackageId,
        feature_sym: SymbolId,
    ) !void {
        try self.has_package_feature_manifest.put(self.allocator, pkg_id, {});
        try self.package_declared_features.put(
            self.allocator,
            .{ .pkg_id = pkg_id, .feature_sym = feature_sym },
            {},
        );
    }

    /// Activates `feature_sym` on `pkg_id` for `@cfg(cfg.feature.<name>)` evaluation.
    pub fn enablePackageFeature(
        self: *SymbolTable,
        pkg_id: PackageId,
        feature_sym: SymbolId,
    ) !void {
        try self.package_enabled_features.put(
            self.allocator,
            .{ .pkg_id = pkg_id, .feature_sym = feature_sym },
            {},
        );
    }

    /// Returns `true` if `feat_name` is declared in `pkg_id`'s `[features]` table (`O(1)` read-only lookup).
    pub fn isPackageFeatureDeclared(
        self: *const SymbolTable,
        pkg_id: PackageId,
        feat_name: []const u8,
    ) bool {
        const str_interner = self.interner_ref orelse return false;
        const feat_sym = str_interner.lookup(feat_name) orelse return false;
        return self.package_declared_features.contains(.{ .pkg_id = pkg_id, .feature_sym = feat_sym });
    }

    /// Returns `true` if `feat_name` is enabled on `pkg_id` (`O(1)` read-only lookup).
    pub fn isPackageFeatureEnabled(
        self: *const SymbolTable,
        pkg_id: PackageId,
        feat_name: []const u8,
    ) bool {
        const str_interner = self.interner_ref orelse return false;
        const feat_sym = str_interner.lookup(feat_name) orelse return false;
        return self.package_enabled_features.contains(.{ .pkg_id = pkg_id, .feature_sym = feat_sym });
    }

    /// Returns a `CfgEnv` scoped to `file_id`'s `PackageId` (pruning `test` mode on `PackageId >= 2`).
    pub fn resolveCfgEnvForFile(self: *const SymbolTable, file_id: FileId) CfgEnv {
        var file_cfg = self.cfg_env;
        const prev_owner_pkg = file_cfg.owner_pkg_id;
        const pkg_id = self.getFilePackageId(file_id);
        file_cfg.owner_pkg_id = pkg_id;
        file_cfg.sym_table_features = self;
        if (pkg_id != .root and !(pkg_id == .std_core and prev_owner_pkg == .std_core and self.is_including_tests)) {
            file_cfg.is_test_mode = false;
        }
        return file_cfg;
    }

    /// Stores a duplicated `FnParamSpec` slice for `fn_sym_idx`, preserving CST zone flags across re-binds.
    pub fn setFnParamSpecs(
        self: *SymbolTable,
        fn_sym_idx: SymbolIndex,
        specs: []const FnParamSpec,
    ) !void {
        if (fn_sym_idx.isNone()) return;
        const prev_opt = self.fn_param_specs.get(fn_sym_idx.asInt());
        const has_trailing_variadic = if (prev_opt) |prev|
            (prev.len == specs.len + 1 and prev[specs.len].is_variadic)
        else
            false;
        const alloc_len = if (has_trailing_variadic) specs.len + 1 else specs.len;
        const owned = try self.allocator.alloc(FnParamSpec, alloc_len);
        errdefer self.allocator.free(owned);
        @memcpy(owned[0..specs.len], specs);
        if (prev_opt) |prev| {
            if (prev.len == specs.len or has_trailing_variadic) {
                var i: usize = 0;
                while (i < specs.len) : (i += 1) {
                    if (owned[i].name == prev[i].name) {
                        owned[i].is_positional_only = owned[i].is_positional_only or prev[i].is_positional_only;
                        owned[i].is_keyword_only = owned[i].is_keyword_only or prev[i].is_keyword_only;
                        owned[i].is_variadic = owned[i].is_variadic or prev[i].is_variadic;
                        owned[i].is_local_var = owned[i].is_local_var or prev[i].is_local_var;
                        owned[i].is_builder = owned[i].is_builder or prev[i].is_builder;
                        owned[i].is_caller_location_default = owned[i].is_caller_location_default or
                            prev[i].is_caller_location_default;
                    }
                }
            }
            if (has_trailing_variadic) {
                owned[specs.len] = prev[specs.len];
            }
        }
        if (try self.fn_param_specs.fetchPut(self.allocator, fn_sym_idx.asInt(), owned)) |prev_kv| {
            self.allocator.free(prev_kv.value);
        }
    }

    /// Retrieves the `FnParamSpec` slice recorded for `fn_sym_idx`, or `&.{}` if none is registered.
    pub fn getFnParamSpecs(self: *const SymbolTable, fn_sym_idx: SymbolIndex) []const FnParamSpec {
        if (fn_sym_idx.isNone()) return &.{};
        return self.fn_param_specs.get(fn_sym_idx.asInt()) orelse &.{};
    }

    /// Retrieves the mutable `FnParamSpec` slice recorded for `fn_sym_idx`, or `&.{}` if none is registered.
    pub fn getFnParamSpecsMut(self: *SymbolTable, fn_sym_idx: SymbolIndex) []FnParamSpec {
        if (fn_sym_idx.isNone()) return &.{};
        return self.fn_param_specs.get(fn_sym_idx.asInt()) orelse &.{};
    }

    /// Stores a duplicated `GenericParamSpec` slice for `sym_idx` (`SE-10` generic parameter defaults).
    pub fn setGenericParamSpecs(
        self: *SymbolTable,
        sym_idx: SymbolIndex,
        specs: []const GenericParamSpec,
    ) !void {
        if (sym_idx.isNone()) return;
        const owned = try self.allocator.dupe(GenericParamSpec, specs);
        errdefer self.allocator.free(owned);
        if (try self.generic_param_specs.fetchPut(self.allocator, sym_idx.asInt(), owned)) |prev_kv| {
            self.allocator.free(prev_kv.value);
        }
    }

    /// Retrieves the `GenericParamSpec` slice recorded for `sym_idx`, or `&.{}` if none is registered.
    pub fn getGenericParamSpecs(self: *const SymbolTable, sym_idx: SymbolIndex) []const GenericParamSpec {
        if (sym_idx.isNone()) return &.{};
        return self.generic_param_specs.get(sym_idx.asInt()) orelse &.{};
    }

    /// Retrieves the mutable `GenericParamSpec` slice recorded for `sym_idx`, or `&.{}` if none is registered.
    pub fn getGenericParamSpecsMut(self: *SymbolTable, sym_idx: SymbolIndex) []GenericParamSpec {
        if (sym_idx.isNone()) return &.{};
        return self.generic_param_specs.get(sym_idx.asInt()) orelse &.{};
    }

    /// Stores `contract` (duplicating `param_contracts` when non-empty) in `ffi_contracts` for `sym_idx`.
    pub fn setFfiContract(
        self: *SymbolTable,
        sym_idx: SymbolIndex,
        contract: FfiFnContract,
        param_contracts: []const FfiParamContract,
    ) !void {
        if (sym_idx.isNone()) return;
        const owned_params: []FfiParamContract = if (param_contracts.len > 0)
            try self.allocator.dupe(FfiParamContract, param_contracts)
        else
            &.{};
        errdefer if (owned_params.len > 0) self.allocator.free(owned_params);
        var stored_contract = contract;
        stored_contract.param_contracts = owned_params;
        if (try self.ffi_contracts.fetchPut(self.allocator, sym_idx, stored_contract)) |prev_kv| {
            if (prev_kv.value.param_contracts.len > 0) {
                self.allocator.free(prev_kv.value.param_contracts);
            }
        }
    }

    /// Returns a read-only pointer to the `FfiFnContract` registered for `sym_idx`, or `null` if none exists.
    pub fn getFfiContract(self: *const SymbolTable, sym_idx: SymbolIndex) ?*const FfiFnContract {
        if (sym_idx.isNone()) return null;
        return self.ffi_contracts.getPtr(sym_idx);
    }

    /// Registers `@deprecated` / `@fix_inline` metadata for `sym_idx`.
    pub fn setDeprecatedMeta(self: *SymbolTable, sym_idx: SymbolIndex, meta: DeprecatedMeta) !void {
        if (sym_idx.isNone()) return;
        try self.deprecated_symbols.put(self.allocator, sym_idx, meta);
    }

    /// Looks up `@deprecated` / `@fix_inline` metadata for `sym_idx` (`null` when absent).
    pub fn getDeprecatedMeta(self: *const SymbolTable, sym_idx: SymbolIndex) ?DeprecatedMeta {
        if (sym_idx.isNone()) return null;
        return self.deprecated_symbols.get(sym_idx);
    }

    /// Replaces the `@allow(…)` mask recorded on `sym_idx`.
    pub fn setSymbolAllowMask(self: *SymbolTable, sym_idx: SymbolIndex, mask: AllowLintMask) !void {
        if (sym_idx.isNone() or mask.isEmpty()) return;
        try self.symbol_allow_masks.put(self.allocator, sym_idx, mask);
    }

    /// ORs `mask` into the `@allow(…)` mask recorded on `sym_idx`.
    pub fn mergeSymbolAllowMask(self: *SymbolTable, sym_idx: SymbolIndex, mask: AllowLintMask) !void {
        if (sym_idx.isNone() or mask.isEmpty()) return;
        const existing = self.symbol_allow_masks.get(sym_idx) orelse AllowLintMask{};
        try self.symbol_allow_masks.put(self.allocator, sym_idx, existing.merge(mask));
    }

    /// Returns the `@allow(…)` mask directly attached to `sym_idx`.
    pub fn getSymbolAllowMask(self: *const SymbolTable, sym_idx: SymbolIndex) AllowLintMask {
        if (sym_idx.isNone()) return .{};
        return self.symbol_allow_masks.get(sym_idx) orelse .{};
    }

    /// Returns the inherited `@allow(…)` mask active in `scope_id`.
    pub inline fn getScopeAllowMask(self: *const SymbolTable, scope_id: ScopeId) AllowLintMask {
        return self.scope_arena.getAllowMask(scope_id);
    }

    /// Unwraps `.use_alias_sym` hops up to bounded depth (`16`) to reach the underlying symbol.
    pub fn unwrapAliasSymbolIdx(self: *const SymbolTable, sym_idx: SymbolIndex) SymbolIndex {
        var cur = sym_idx;
        var hops: u8 = 0;
        while (!cur.isNone() and cur.asInt() < self.symbols.items.len and hops < 16) : (hops += 1) {
            const sym = self.getSymbol(cur).*;
            if (sym.kind != .use_alias_sym or sym.target_symbol.isNone()) break;
            cur = sym.target_symbol;
        }
        return cur;
    }

    /// Canonical `STD-03` entry point unwrapping up to `16` `.use_alias_sym` re-export hops.
    pub inline fn unwrapUseAlias(self: *const SymbolTable, sym_idx: SymbolIndex) SymbolIndex {
        return self.unwrapAliasSymbolIdx(sym_idx);
    }

    /// Computes a Pass-1 revision-invariant `ImplMethodLookupKey` for `impl`, `@derive`, or tuple-ctor `.fn_sym` handles (`def_id == .NONE`).
    pub fn computeImplMethodLookupKey(self: *const SymbolTable, raw_sym_idx: SymbolIndex) ?ImplMethodLookupKey {
        const sym_idx = self.unwrapAliasSymbolIdx(raw_sym_idx);
        if (sym_idx.isNone() or sym_idx.asInt() >= self.symbols.items.len) return null;
        const sym = self.getSymbol(sym_idx).*;
        if (sym.kind != .fn_sym or !sym.def_id.isNone() or sym.owner_def_id.isNone() or sym.name.isNone()) {
            return null;
        }
        const target_ord = self.impl_member_target_ord.get(sym_idx.asInt()) orelse 0;
        var overload_rank: u16 = 0;
        if (sym.flags.is_overload) {
            var min_start_byte = sym.decl_span.start_byte;
            var scan_raw = sym_idx.asInt();
            while (scan_raw > 0) {
                scan_raw -= 1;
                const prev_sym = self.symbols.items[scan_raw];
                if (prev_sym.owner_def_id != sym.owner_def_id) break;
                const prev_ord = self.impl_member_target_ord.get(scan_raw) orelse 0;
                if (prev_ord != target_ord) break;
                if (prev_sym.decl_span.file_id == sym.decl_span.file_id and
                    prev_sym.decl_span.start_byte >= min_start_byte)
                {
                    break;
                }
                min_start_byte = prev_sym.decl_span.start_byte;
                if (prev_sym.kind == .fn_sym and prev_sym.name == sym.name) {
                    overload_rank +|= 1;
                }
            }
        }
        return .{
            .owner_def_raw = sym.owner_def_id.asInt(),
            .name_raw = sym.name.asInt(),
            .target_ord = target_ord,
            .overload_rank = overload_rank,
        };
    }

    /// Applies extracted item-header `@allow(…)` and `@deprecated`/`@fix_inline` metadata to `sym_idx` and `owned_scope`.
    pub fn applyItemHeaderLintAndDeprecation(
        self: *SymbolTable,
        sym_idx: SymbolIndex,
        owned_scope: ScopeId,
        header_meta: *const ItemHeaderMetadata,
    ) !void {
        if (!header_meta.allow_mask.isEmpty()) {
            try self.mergeSymbolAllowMask(sym_idx, header_meta.allow_mask);
            self.scope_arena.addAllowMask(owned_scope, header_meta.allow_mask);
        }
        if (header_meta.has_deprecated_meta) {
            try self.setDeprecatedMeta(sym_idx, header_meta.deprecated_meta);
            if (header_meta.deprecated_meta.is_deprecated) {
                self.scope_arena.setInsideDeprecated(owned_scope);
            }
        }
    }

    /// Packs `(pkg_id, header_id)` into a collision-free 64-bit `c_import_modules` lookup key.
    pub inline fn packCImportModuleKey(pkg_id: PackageId, header_id: mem_foundation.StringId) u64 {
        return (@as(u64, pkg_id.asInt()) << 32) | @as(u64, header_id.asInt());
    }

    /// Registers a translated `@c_import("header.h")` synthetic module `mod_sym_idx` scoped to `pkg_id`.
    pub fn registerPackageCImportModule(
        self: *SymbolTable,
        interner: *StringInterner,
        pkg_id: PackageId,
        header_path: []const u8,
        mod_sym_idx: SymbolIndex,
    ) !void {
        const header_id = try interner.intern(header_path);
        try self.c_import_modules.put(
            self.allocator,
            packCImportModuleKey(pkg_id, header_id),
            mod_sym_idx,
        );
    }

    /// Looks up a cached `@c_import("header.h")` synthetic module scoped to `pkg_id` in $O(1)$.
    pub fn lookupCImportModule(
        self: *const SymbolTable,
        interner: *const StringInterner,
        pkg_id: PackageId,
        header_path: []const u8,
    ) ?SymbolIndex {
        const header_id = interner.lookup(header_path) orelse return null;
        return self.c_import_modules.get(packCImportModuleKey(pkg_id, header_id));
    }

    /// Registers a translated `@c_import("header.h")` synthetic module `mod_sym_idx` under `.root`.
    pub fn registerCImportModule(
        self: *SymbolTable,
        interner: *StringInterner,
        header_path: []const u8,
        mod_sym_idx: SymbolIndex,
    ) !void {
        return self.registerPackageCImportModule(interner, .root, header_path, mod_sym_idx);
    }

    /// Binds an external `mod <name>;` declaration in `parent_file_id` to `target_scope`.
    pub fn bindExternalModuleScope(
        self: *SymbolTable,
        parent_file_id: FileId,
        mod_name: SymbolId,
        target_scope: ScopeId,
    ) !void {
        const key: u64 = (@as(u64, parent_file_id.asInt()) << 32) | @as(u64, mod_name.asInt());
        try self.external_module_scopes.put(self.allocator, key, target_scope);
        if (self.file_module_scopes.get(parent_file_id.asInt())) |parent_mod_scope| {
            self.scope_arena.setParentModule(target_scope, parent_mod_scope);
            const mod_sym_idx = self.lookupInScopeDirect(
                parent_mod_scope,
                mod_name,
                NamespaceMask.VALUE_ONLY,
            );
            if (!mod_sym_idx.isNone() and self.getSymbol(mod_sym_idx).kind == .module_sym) {
                self.getSymbolMut(mod_sym_idx).target_scope = target_scope;
            }
        }
    }

    /// Looks up a bound external `.module_scope` `ScopeId` for `mod <name>;` in `parent_file_id`.
    pub fn getExternalModuleScope(
        self: *const SymbolTable,
        parent_file_id: FileId,
        mod_name: SymbolId,
    ) ScopeId {
        const key: u64 = (@as(u64, parent_file_id.asInt()) << 32) | @as(u64, mod_name.asInt());
        if (self.external_module_scopes.get(key)) |bound_scope| {
            if (!bound_scope.isNone()) return bound_scope;
        }
        return .none;
    }

    /// Lazily populates `cx.meta` and its 10 value-based reflection & string-builder stubs (`ADR-26C`).
    pub fn ensureCxMetaScope(self: *SymbolTable, interner: *StringInterner) anyerror!ScopeId {
        const root_scope = if (!self.cx_root_scope.isNone())
            self.cx_root_scope
        else
            try self.ensureCxRootScope(interner);

        const meta_sym_id = try interner.intern("meta");
        const existing_meta = self.lookupInScopeDirect(
            root_scope,
            meta_sym_id,
            NamespaceMask.VALUE_ONLY,
        );
        if (!self.cx_meta_scope.isNone()) {
            if (existing_meta.isNone()) {
                _ = try self.defineSymbol(.{
                    .name = meta_sym_id,
                    .name_text = interner.get(meta_sym_id),
                    .kind = .module_sym,
                    .namespace = .value_ns,
                    .visibility = .public,
                    .flags = .{ .is_pub = true, .is_used = true, .is_builtin = true },
                    .scope_id = root_scope,
                    .target_scope = self.cx_meta_scope,
                }, null);
            } else if (self.getSymbol(existing_meta).flags.is_builtin) {
                self.getSymbolMut(existing_meta).target_scope = self.cx_meta_scope;
            }
            return self.cx_meta_scope;
        }

        const meta_scope = if (!existing_meta.isNone() and
            !self.getSymbol(existing_meta).target_scope.isNone())
            self.getSymbol(existing_meta).target_scope
        else blk: {
            const fresh_meta_scope = try self.scope_arena.allocScope(
                .module_scope,
                root_scope,
                .NONE,
                .none,
                .{},
            );
            _ = try self.defineSymbol(.{
                .name = meta_sym_id,
                .name_text = interner.get(meta_sym_id),
                .kind = .module_sym,
                .namespace = .value_ns,
                .visibility = .public,
                .flags = .{ .is_pub = true, .is_used = true, .is_builtin = true },
                .scope_id = root_scope,
                .target_scope = fresh_meta_scope,
            }, null);
            break :blk fresh_meta_scope;
        };

        for (CX_META_MIRROR_STUBS) |stub| {
            const stub_sym_id = try interner.intern(stub.name);
            if (!self.lookupInScopeDirect(meta_scope, stub_sym_id, NamespaceMask.TYPE_ONLY).isNone()) {
                continue;
            }
            const member_scope = try self.scope_arena.allocScope(
                .nominal_type_scope,
                meta_scope,
                .NONE,
                .none,
                .{},
            );
            _ = try self.defineSymbol(.{
                .name = stub_sym_id,
                .name_text = interner.get(stub_sym_id),
                .kind = stub.kind,
                .namespace = .type_ns,
                .visibility = .public,
                .flags = .{ .is_pub = true, .is_used = true, .is_builtin = true },
                .scope_id = meta_scope,
                .target_scope = member_scope,
                .type_id = .err_ty,
            }, null);
        }

        self.cx_meta_scope = meta_scope;
        return meta_scope;
    }

    /// Synchronizes `cx_prelude_scope`, `cx_root_scope`, and `prelude_scope`'s `cx` binding after `mod.cx` re-collection.
    pub fn syncCxPreludeScope(self: *SymbolTable, interner: *StringInterner, new_scope: ScopeId) anyerror!void {
        if (new_scope.isNone()) return;
        self.cx_prelude_scope = new_scope;
        _ = try self.ensureCxRootScope(interner);
    }

    /// Lazily resolves or synthesizes the unified `cx` standard library root scope and built-in submodule bridges (`DR-21`).
    pub fn ensureCxRootScope(self: *SymbolTable, interner: *StringInterner) anyerror!ScopeId {
        const core_sym_id = try interner.intern("core");
        const cx_sym_id = try interner.intern("cx");

        const registered_root = if (!self.cx_prelude_scope.isNone())
            self.cx_prelude_scope
        else
            self.named_module_scopes.get(cx_sym_id.asInt()) orelse
                self.named_module_scopes.get(core_sym_id.asInt()) orelse
                ScopeId.none;
        const root_scope = if (!registered_root.isNone())
            registered_root
        else if (!self.cx_root_scope.isNone())
            self.cx_root_scope
        else
            try self.scope_arena.allocScope(.module_scope, self.prelude_scope, .NONE, .none, .{});

        self.cx_root_scope = root_scope;
        try self.named_module_scopes.put(self.allocator, cx_sym_id.asInt(), root_scope);
        const existing_cx = self.lookupInScopeDirect(self.prelude_scope, cx_sym_id, NamespaceMask.VALUE_ONLY);
        if (existing_cx.isNone()) {
            _ = try self.defineSymbol(.{
                .name = cx_sym_id,
                .name_text = interner.get(cx_sym_id),
                .kind = .module_sym,
                .namespace = .value_ns,
                .visibility = .public,
                .flags = .{ .is_pub = true, .is_used = true, .is_builtin = true },
                .scope_id = self.prelude_scope,
                .target_scope = root_scope,
            }, null);
        } else {
            self.getSymbolMut(existing_cx).target_scope = root_scope;
        }

        // [1] Ensure `cx.meta` and its reflection mirror types (`TypeInfo`, `FieldInfo`, etc.) exist under `cx`:
        _ = try self.ensureCxMetaScope(interner);

        // When `stdlib/cx/mod.cx` (`cx_prelude_scope`) is mounted, skip synthesizing `atomic`/`async`/`ffi`/`mem`
        // stubs that collide with `mod.cx`'s real `pub mod mem;` and `pub use core.{async, atomic, ffi, …};`:
        const has_real_cx_stdlib = !self.cx_prelude_scope.isNone();

        // [2] Bridge `cx.sync.atomic` -> `core/atomic.cx` when loaded, or synthesize standalone `atomic` stubs (`[P0-A]`):
        const atomic_sym_id = try interner.intern("atomic");
        const existing_atomic = self.lookupInScopeDirect(root_scope, atomic_sym_id, NamespaceMask.VALUE_ONLY);
        const atomic_scope = if (!existing_atomic.isNone() and !self.getSymbol(existing_atomic).target_scope.isNone())
            self.getSymbol(existing_atomic).target_scope
        else blk: {
            const fresh_atomic_scope = try self.scope_arena.allocScope(.module_scope, root_scope, .NONE, .none, .{});
            if (!has_real_cx_stdlib) {
                _ = try self.defineSymbol(.{
                    .name = atomic_sym_id,
                    .name_text = interner.get(atomic_sym_id),
                    .kind = .module_sym,
                    .namespace = .value_ns,
                    .visibility = .public,
                    .flags = .{ .is_pub = true, .is_used = true, .is_builtin = true },
                    .scope_id = root_scope,
                    .target_scope = fresh_atomic_scope,
                }, null);
            }
            break :blk fresh_atomic_scope;
        };
        const atomic_order_variants = [_][]const u8{
            "Relaxed",
            "Acquire",
            "Release",
            "AcqRel",
            "SeqCst",
        };
        try self.populateStandaloneEnumStubWithRepr(interner, atomic_scope, "MemoryOrder", &atomic_order_variants, 8);
        try self.populateStandaloneEnumStubWithRepr(interner, atomic_scope, "Ordering", &atomic_order_variants, 8);
        self.cx_atomic_scope = atomic_scope;

        const sync_sym_id = try interner.intern("sync");
        const existing_sync = self.lookupInScopeDirect(root_scope, sync_sym_id, NamespaceMask.VALUE_ONLY);
        const sync_scope = if (!existing_sync.isNone() and !self.getSymbol(existing_sync).target_scope.isNone())
            self.getSymbol(existing_sync).target_scope
        else blk: {
            const fresh_sync_scope = try self.scope_arena.allocScope(.module_scope, root_scope, .NONE, .none, .{});
            _ = try self.defineSymbol(.{
                .name = sync_sym_id,
                .name_text = interner.get(sync_sym_id),
                .kind = .module_sym,
                .namespace = .value_ns,
                .visibility = .public,
                .flags = .{ .is_pub = true, .is_used = true, .is_builtin = true },
                .scope_id = root_scope,
                .target_scope = fresh_sync_scope,
            }, null);
            break :blk fresh_sync_scope;
        };
        if (self.lookupInScopeDirect(sync_scope, atomic_sym_id, NamespaceMask.VALUE_ONLY).isNone()) {
            _ = try self.defineSymbol(.{
                .name = atomic_sym_id,
                .name_text = interner.get(atomic_sym_id),
                .kind = .module_sym,
                .namespace = .value_ns,
                .visibility = .public,
                .flags = .{ .is_pub = true, .is_used = true, .is_builtin = true },
                .scope_id = sync_scope,
                .target_scope = atomic_scope,
            }, null);
        }

        // [3] Synthesize standalone `cx.cmp`, `cx.io`, `cx.fs`, `cx.mem`, `cx.fmt`, `cx.testing`, `cx.async`, `cx.ffi`:
        const cmp_sym_id = try interner.intern("cmp");
        if (self.lookupInScopeDirect(root_scope, cmp_sym_id, NamespaceMask.VALUE_ONLY).isNone()) {
            const cmp_scope = try self.scope_arena.allocScope(.module_scope, root_scope, .NONE, .none, .{});
            _ = try self.defineSymbol(.{
                .name = cmp_sym_id,
                .name_text = interner.get(cmp_sym_id),
                .kind = .module_sym,
                .namespace = .value_ns,
                .visibility = .public,
                .flags = .{ .is_pub = true, .is_used = true, .is_builtin = true },
                .scope_id = root_scope,
                .target_scope = cmp_scope,
            }, null);
            try self.populateStandaloneEnumStub(interner, cmp_scope, "Ordering", &.{ "Less", "Equal", "Greater" });
        }

        const io_sym_id = try interner.intern("io");
        if (self.lookupInScopeDirect(root_scope, io_sym_id, NamespaceMask.VALUE_ONLY).isNone()) {
            const io_scope = try self.scope_arena.allocScope(.module_scope, root_scope, .NONE, .none, .{});
            _ = try self.defineSymbol(.{
                .name = io_sym_id,
                .name_text = interner.get(io_sym_id),
                .kind = .module_sym,
                .namespace = .value_ns,
                .visibility = .public,
                .flags = .{ .is_pub = true, .is_used = true, .is_builtin = true },
                .scope_id = root_scope,
                .target_scope = io_scope,
            }, null);
            for ([_][]const u8{ "Read", "Write" }) |trait_stub| {
                const trait_id = try interner.intern(trait_stub);
                const trait_scope = try self.scope_arena.allocScope(.trait_scope, io_scope, .NONE, .none, .{});
                _ = try self.defineSymbol(.{
                    .name = trait_id,
                    .name_text = interner.get(trait_id),
                    .kind = .trait_sym,
                    .namespace = .type_ns,
                    .visibility = .public,
                    .flags = .{ .is_pub = true, .is_used = true, .is_builtin = true },
                    .scope_id = io_scope,
                    .target_scope = trait_scope,
                }, null);
            }
        }

        const fs_sym_id = try interner.intern("fs");
        if (self.lookupInScopeDirect(root_scope, fs_sym_id, NamespaceMask.VALUE_ONLY).isNone()) {
            const fs_scope = try self.scope_arena.allocScope(.module_scope, root_scope, .NONE, .none, .{});
            _ = try self.defineSymbol(.{
                .name = fs_sym_id,
                .name_text = interner.get(fs_sym_id),
                .kind = .module_sym,
                .namespace = .value_ns,
                .visibility = .public,
                .flags = .{ .is_pub = true, .is_used = true, .is_builtin = true },
                .scope_id = root_scope,
                .target_scope = fs_scope,
            }, null);
            const file_ty_id = try interner.intern("File");
            const file_member_scope = try self.scope_arena.allocScope(.nominal_type_scope, fs_scope, .NONE, .none, .{});
            _ = try self.defineSymbol(.{
                .name = file_ty_id,
                .name_text = interner.get(file_ty_id),
                .kind = .struct_sym,
                .namespace = .type_ns,
                .visibility = .public,
                .flags = .{ .is_pub = true, .is_used = true, .is_builtin = true },
                .scope_id = fs_scope,
                .target_scope = file_member_scope,
            }, null);
        }

        const mem_sym_id = try interner.intern("mem");
        if (!has_real_cx_stdlib and self.lookupInScopeDirect(root_scope, mem_sym_id, NamespaceMask.VALUE_ONLY).isNone()) {
            const mem_scope = try self.scope_arena.allocScope(.module_scope, root_scope, .NONE, .none, .{});
            _ = try self.defineSymbol(.{
                .name = mem_sym_id,
                .name_text = interner.get(mem_sym_id),
                .kind = .module_sym,
                .namespace = .value_ns,
                .visibility = .public,
                .flags = .{ .is_pub = true, .is_used = true, .is_builtin = true },
                .scope_id = root_scope,
                .target_scope = mem_scope,
            }, null);
            const alloc_trait_id = try interner.intern("Allocator");
            const alloc_trait_scope = try self.scope_arena.allocScope(.trait_scope, mem_scope, .NONE, .none, .{});
            _ = try self.defineSymbol(.{
                .name = alloc_trait_id,
                .name_text = interner.get(alloc_trait_id),
                .kind = .trait_sym,
                .namespace = .type_ns,
                .visibility = .public,
                .flags = .{ .is_pub = true, .is_used = true, .is_builtin = true },
                .scope_id = mem_scope,
                .target_scope = alloc_trait_scope,
            }, null);
        }

        try self.populateStandaloneTypeSubmoduleStub(interner, root_scope, "fmt", &.{
            .{ .name = "FmtSpec", .type_id = .fmt_spec_ty },
            .{ .name = "FmtArgs", .type_id = .fmt_args_ty },
        });
        try self.populateStandaloneTypeSubmoduleStub(interner, root_scope, "testing", &.{
            .{ .name = "Bencher", .type_id = .bencher_ty },
        });
        if (!has_real_cx_stdlib) {
            try self.populateStandaloneTypeSubmoduleStub(interner, root_scope, "async", &.{
                .{ .name = "TaskGroup", .type_id = .task_group_base_ty },
                .{ .name = "TaskHandle", .type_id = .task_handle_base_ty },
            });
            const async_mod_id = try interner.intern("async");
            const async_mod_idx = self.lookupInScopeDirect(root_scope, async_mod_id, NamespaceMask.VALUE_ONLY);
            if (!async_mod_idx.isNone() and !self.getSymbol(async_mod_idx).target_scope.isNone()) {
                const async_sub_scope = self.getSymbol(async_mod_idx).target_scope;
                for ([_][]const u8{ "block_on", "task_group", "yield_now" }) |async_fn_name| {
                    const fn_sym_id = try interner.intern(async_fn_name);
                    if (self.lookupInScopeDirect(async_sub_scope, fn_sym_id, NamespaceMask.VALUE_ONLY).isNone()) {
                        _ = try self.defineSymbol(.{
                            .name = fn_sym_id,
                            .name_text = interner.get(fn_sym_id),
                            .kind = .fn_sym,
                            .namespace = .value_ns,
                            .visibility = .public,
                            .flags = .{ .is_pub = true, .is_used = true, .is_builtin = true },
                            .scope_id = async_sub_scope,
                            .type_id = .err_ty,
                        }, null);
                    }
                }
            }
            const target_c_tys = computeTargetCFfiTypes(self.cfg_env);
            try self.populateStandaloneTypeSubmoduleStub(interner, root_scope, "ffi", &.{
                .{ .name = "c_char", .type_id = target_c_tys.c_char_ty },
                .{ .name = "c_schar", .type_id = .i8_ty },
                .{ .name = "c_uchar", .type_id = .u8_ty },
                .{ .name = "c_short", .type_id = .i16_ty },
                .{ .name = "c_ushort", .type_id = .u16_ty },
                .{ .name = "c_int", .type_id = .i32_ty },
                .{ .name = "c_uint", .type_id = .u32_ty },
                .{ .name = "c_long", .type_id = target_c_tys.c_long_ty },
                .{ .name = "c_ulong", .type_id = target_c_tys.c_ulong_ty },
                .{ .name = "c_longlong", .type_id = .i64_ty },
                .{ .name = "c_ulonglong", .type_id = .u64_ty },
                .{ .name = "c_longdouble", .type_id = .f64_ty },
                .{ .name = "c_void", .type_id = .opaque_ty },
            });
        }

        return root_scope;
    }

    /// Refreshes target-dependent `cx.ffi` built-in type aliases (`c_char`, `c_long`, `c_ulong`) in-place from `self.cfg_env`.
    pub fn refreshCxFfiTargetAliases(self: *SymbolTable, interner: *const StringInterner) void {
        if (self.cx_root_scope.isNone()) return;
        const ffi_sym_id = interner.lookup("ffi") orelse return;
        const ffi_mod_idx = self.lookupInScopeDirect(self.cx_root_scope, ffi_sym_id, NamespaceMask.VALUE_ONLY);
        if (ffi_mod_idx.isNone()) return;
        const ffi_scope = self.getSymbol(ffi_mod_idx).target_scope;
        if (ffi_scope.isNone()) return;

        const target_c_tys = computeTargetCFfiTypes(self.cfg_env);
        const target_updates = [3]struct { name: []const u8, ty: TypeId }{
            .{ .name = "c_char", .ty = target_c_tys.c_char_ty },
            .{ .name = "c_long", .ty = target_c_tys.c_long_ty },
            .{ .name = "c_ulong", .ty = target_c_tys.c_ulong_ty },
        };
        var updated_syms: [3]SymbolIndex = @splat(.none);
        var prev_targets: [3]SymbolIndex = @splat(.none);
        var next_targets: [3]SymbolIndex = @splat(.none);
        for (target_updates, 0..) |upd, i| {
            const name_id = interner.lookup(upd.name) orelse continue;
            const sym_idx = self.lookupInScopeDirect(ffi_scope, name_id, NamespaceMask.TYPE_ONLY);
            if (!sym_idx.isNone() and self.getSymbol(sym_idx).flags.is_builtin) {
                const target_prelude = self.type_to_symbol.get(upd.ty.toU32()) orelse SymbolIndex.none;
                const target_member_scope = if (!target_prelude.isNone())
                    self.getSymbol(target_prelude).target_scope
                else
                    ScopeId.none;
                const sym_mut = self.getSymbolMut(sym_idx);
                prev_targets[i] = sym_mut.target_symbol;
                next_targets[i] = target_prelude;
                sym_mut.type_id = upd.ty;
                sym_mut.target_symbol = target_prelude;
                sym_mut.target_scope = target_member_scope;
                updated_syms[i] = sym_idx;
            }
        }
        for (self.symbols.items) |*sym_rec| {
            if (sym_rec.kind == .use_alias_sym and !sym_rec.target_symbol.isNone()) {
                for (updated_syms, prev_targets, next_targets, target_updates) |upd_sym, prev_tgt, next_tgt, upd| {
                    if (upd_sym.isNone()) continue;
                    const is_direct_alias = (sym_rec.target_symbol == upd_sym);
                    const is_unwrapped_ffi_alias = (!prev_tgt.isNone() and
                        sym_rec.target_symbol == prev_tgt and
                        std.mem.eql(u8, sym_rec.name_text, upd.name));
                    if (is_direct_alias or is_unwrapped_ffi_alias) {
                        sym_rec.type_id = upd.ty;
                        if (is_unwrapped_ffi_alias and !next_tgt.isNone()) {
                            sym_rec.target_symbol = next_tgt;
                        }
                        break;
                    }
                }
            }
        }
    }

    /// Populates a built-in unit-variant `enum` stub inside `parent_scope` when `core/` sources are absent.
    fn populateStandaloneEnumStub(
        self: *SymbolTable,
        interner: *StringInterner,
        parent_scope: ScopeId,
        enum_name: []const u8,
        variant_names: []const []const u8,
    ) !void {
        return self.populateStandaloneEnumStubWithRepr(interner, parent_scope, enum_name, variant_names, 0);
    }

    /// Populates a built-in unit-variant `enum` stub with explicit `repr_tag_bits` inside `parent_scope`.
    fn populateStandaloneEnumStubWithRepr(
        self: *SymbolTable,
        interner: *StringInterner,
        parent_scope: ScopeId,
        enum_name: []const u8,
        variant_names: []const []const u8,
        repr_tag_bits: u8,
    ) !void {
        const enum_sym_id = try interner.intern(enum_name);
        if (!self.lookupInScopeDirect(parent_scope, enum_sym_id, NamespaceMask.TYPE_ONLY).isNone()) return;
        const var_scope = try self.scope_arena.allocScope(.nominal_type_scope, parent_scope, .NONE, .none, .{});
        _ = try self.defineSymbol(.{
            .name = enum_sym_id,
            .name_text = interner.get(enum_sym_id),
            .kind = .enum_sym,
            .namespace = .type_ns,
            .visibility = .public,
            .flags = .{ .is_pub = true, .is_used = true, .is_builtin = true },
            .scope_id = parent_scope,
            .target_scope = var_scope,
            .derive_mask = .{ .has_equatable = true, .has_hash = true, .has_debug = true, .has_clone = true, .has_copy = true },
            .repr_tag_bits = repr_tag_bits,
        }, null);
        for (variant_names, 0..) |var_name, ord| {
            const var_id = try interner.intern(var_name);
            _ = try self.defineSymbol(.{
                .name = var_id,
                .name_text = interner.get(var_id),
                .kind = .enum_variant_sym,
                .namespace = .value_ns,
                .visibility = .public,
                .flags = .{ .is_pub = true, .is_used = true, .is_builtin = true },
                .scope_id = var_scope,
                .type_id = .unit_ty,
                .member_ordinal = @intCast(ord),
            }, null);
        }
    }

    /// Populates a standalone `cx.<submodule>` stub exposing pre-wired built-in `TypeId` entries.
    fn populateStandaloneTypeSubmoduleStub(
        self: *SymbolTable,
        interner: *StringInterner,
        root_scope: ScopeId,
        submod_name: []const u8,
        entries: []const struct { name: []const u8, type_id: TypeId },
    ) !void {
        const sub_sym_id = try interner.intern(submod_name);
        const existing_sub = self.lookupInScopeDirect(root_scope, sub_sym_id, NamespaceMask.VALUE_ONLY);
        const sub_scope = if (!existing_sub.isNone() and !self.getSymbol(existing_sub).target_scope.isNone())
            self.getSymbol(existing_sub).target_scope
        else blk: {
            const fresh_scope = try self.scope_arena.allocScope(.module_scope, root_scope, .NONE, .none, .{});
            _ = try self.defineSymbol(.{
                .name = sub_sym_id,
                .name_text = interner.get(sub_sym_id),
                .kind = .module_sym,
                .namespace = .value_ns,
                .visibility = .public,
                .flags = .{ .is_pub = true, .is_used = true, .is_builtin = true },
                .scope_id = root_scope,
                .target_scope = fresh_scope,
            }, null);
            break :blk fresh_scope;
        };
        for (entries) |entry| {
            const ty_sym_id = try interner.intern(entry.name);
            const target_prelude = self.type_to_symbol.get(entry.type_id.toU32()) orelse SymbolIndex.none;
            const target_member_scope = if (!target_prelude.isNone())
                self.getSymbol(target_prelude).target_scope
            else
                ScopeId.none;
            const existing_idx = self.lookupInScopeDirect(sub_scope, ty_sym_id, NamespaceMask.TYPE_ONLY);
            if (!existing_idx.isNone()) {
                const sym_mut = self.getSymbolMut(existing_idx);
                if (sym_mut.flags.is_builtin) {
                    sym_mut.kind = if (!target_prelude.isNone()) .use_alias_sym else .type_alias_sym;
                    sym_mut.flags.is_imported = !target_prelude.isNone();
                    sym_mut.type_id = entry.type_id;
                    sym_mut.target_symbol = target_prelude;
                    sym_mut.target_scope = target_member_scope;
                }
                continue;
            }
            _ = try self.defineSymbol(.{
                .name = ty_sym_id,
                .name_text = interner.get(ty_sym_id),
                .kind = if (!target_prelude.isNone()) .use_alias_sym else .type_alias_sym,
                .namespace = .type_ns,
                .visibility = .public,
                .flags = .{ .is_pub = true, .is_used = true, .is_builtin = true, .is_imported = !target_prelude.isNone() },
                .scope_id = sub_scope,
                .type_id = entry.type_id,
                .target_symbol = target_prelude,
                .target_scope = target_member_scope,
            }, null);
        }
    }

    /// Resolves root namespace prefixes (`cx`, `core`), enforcing `E0218` on `core` when `!is_internal_core`.
    pub fn resolveRootNamespaceScope(
        self: *SymbolTable,
        interner: *StringInterner,
        caller_scope: ScopeId,
        root_lexeme: []const u8,
        root_span: Span,
        diagnostic_sink: ?*DiagnosticSink,
    ) !ScopeId {
        if (std.mem.eql(u8, root_lexeme, "cx")) {
            const cx_id = try interner.intern("cx");
            switch (self.lookupLexical(caller_scope, cx_id, NamespaceMask.VALUE_ONLY)) {
                .found => |sym_idx| {
                    const sym = self.getSymbol(sym_idx);
                    if (sym.scope_id != self.prelude_scope and !sym.flags.is_builtin and !sym.target_scope.isNone()) {
                        self.markSymbolUsed(sym_idx);
                        return sym.target_scope;
                    }
                },
                else => {},
            }
            return self.ensureCxRootScope(interner);
        } else if (std.mem.eql(u8, root_lexeme, "core")) {
            const core_id = try interner.intern("core");
            switch (self.lookupLexical(caller_scope, core_id, NamespaceMask.VALUE_ONLY)) {
                .found => |sym_idx| {
                    const sym = self.getSymbol(sym_idx);
                    if (sym.scope_id != self.prelude_scope and !sym.flags.is_builtin and !sym.target_scope.isNone()) {
                        self.markSymbolUsed(sym_idx);
                        return sym.target_scope;
                    }
                },
                else => {},
            }
            const cx_scope = try self.ensureCxRootScope(interner);
            if (!self.isCoreAllowedForFile(root_span.file_id)) {
                if (diagnostic_sink) |sink| {
                    try emitDirectCoreImportDiagnostic(sink, interner, root_span);
                }
                return .none;
            }
            return self.named_module_scopes.get(core_id.asInt()) orelse cx_scope;
        }
        return .none;
    }

    /// Populates `ScopeId` `0` (`.global_prelude`) with the 20 primitives, 6 runtime types, 12 Type Groups, and traits.
    fn populateGlobalPrelude(self: *SymbolTable, interner: *StringInterner) !void {
        self.prelude_scope = try self.scope_arena.allocScope(
            .global_prelude,
            .none,
            .NONE,
            .none,
            .{},
        );

        // [1] Register the 20 primitive types, 6 runtime structs, and 12 Constrained Type Groups (`DR-04`, `DR-22`):
        for (BUILTIN_TYPES_AND_GROUPS) |entry| {
            const sym_name = try interner.intern(entry.name);
            const is_runtime_struct = switch (entry.type_id) {
                .source_loc_ty,
                .fmt_spec_ty,
                .fmt_args_ty,
                .bencher_ty,
                .task_group_base_ty,
                .task_handle_base_ty,
                => true,
                else => false,
            };
            const is_linear_runtime = entry.type_id == .task_group_base_ty or entry.type_id == .task_handle_base_ty;
            const member_scope = if (is_runtime_struct)
                try self.scope_arena.allocScope(.nominal_type_scope, self.prelude_scope, .NONE, .none, .{})
            else
                ScopeId.none;
            const sym_idx = try self.appendSymbol(.{
                .name = sym_name,
                .name_text = interner.get(sym_name),
                .kind = if (entry.is_group)
                    .type_group_sym
                else if (is_runtime_struct)
                    .struct_sym
                else
                    .type_alias_sym,
                .namespace = .type_ns,
                .visibility = .public,
                .flags = .{
                    .is_pub = true,
                    .is_used = true,
                    .is_builtin = true,
                    .is_type_group = entry.is_group,
                },
                .scope_id = self.prelude_scope,
                .type_id = entry.type_id,
                .target_scope = member_scope,
                .contract_flags = .{ .is_linear = is_linear_runtime },
            });
            try self.scoped_map.put(
                self.allocator,
                packScopedSymbolKey(self.prelude_scope, sym_name, .type_ns),
                sym_idx,
            );
            try self.type_to_symbol.put(self.allocator, entry.type_id.toU32(), sym_idx);
            if (!member_scope.isNone() and !entry.type_id.isError() and
                entry.type_id.toU32() < self.prim_inherent_scopes.len)
            {
                self.prim_inherent_scopes[entry.type_id.toU32()] = member_scope;
            }
        }

        // [2] Register built-in generic `Result` and `Option` type constructors:
        for ([_][]const u8{ "Result", "Option" }) |adt_name| {
            const sym_name = try interner.intern(adt_name);
            const sym_idx = try self.appendSymbol(.{
                .name = sym_name,
                .name_text = interner.get(sym_name),
                .kind = .enum_sym,
                .namespace = .type_ns,
                .visibility = .public,
                .flags = .{
                    .is_pub = true,
                    .is_used = true,
                    .is_builtin = true,
                    .is_must_use = std.mem.eql(u8, adt_name, "Result"),
                },
                .scope_id = self.prelude_scope,
                .type_id = .err_ty,
            });
            try self.scoped_map.put(
                self.allocator,
                packScopedSymbolKey(self.prelude_scope, sym_name, .type_ns),
                sym_idx,
            );
        }

        // [3] Register built-in traits (`Clone`, `Debug`, `Display`, `From`, `FromError`, `Hash`, `Hasher`, etc.):
        for (BUILTIN_TRAIT_NAMES) |trait_name| {
            const sym_name = try interner.intern(trait_name);
            const key = packScopedSymbolKey(self.prelude_scope, sym_name, .type_ns);
            if (self.scoped_map.contains(key)) continue;
            const sym_idx = try self.appendSymbol(.{
                .name = sym_name,
                .name_text = interner.get(sym_name),
                .kind = .trait_sym,
                .namespace = .type_ns,
                .visibility = .public,
                .flags = .{ .is_pub = true, .is_used = true, .is_builtin = true },
                .scope_id = self.prelude_scope,
                .type_id = .err_ty,
            });
            try self.scoped_map.put(self.allocator, key, sym_idx);
        }
        self.expect_attr_name_id = try interner.intern("ExpectAttr");
    }

    /// Appends `record` to `self.symbols` and records it in `scope_members[record.scope_id]`.
    pub fn appendSymbol(self: *SymbolTable, record: SymbolRecord) !SymbolIndex {
        const sym_idx = SymbolIndex.fromInt(@intCast(self.symbols.items.len));
        try self.symbols.append(self.allocator, record);

        const gop = try self.scope_members.getOrPut(self.allocator, record.scope_id.asInt());
        if (!gop.found_existing) {
            gop.value_ptr.* = .empty;
        }
        try gop.value_ptr.append(self.allocator, sym_idx);

        if (!record.owner_def_id.isNone()) {
            try self.registerOwnerDefMember(record.owner_def_id, sym_idx);
        }
        if (record.kind == .trait_sym and !record.target_scope.isNone()) {
            try self.trait_scope_to_symbol.put(self.allocator, record.target_scope.asInt(), sym_idx);
        }
        if (!record.target_scope.isNone() and !record.flags.is_imported) {
            switch (record.kind) {
                .struct_sym,
                .enum_sym,
                .union_sym,
                .bit_field_sym,
                .trait_sym,
                => self.scope_arena.setScopeOwnerSymbol(record.target_scope, sym_idx),
                .fn_sym => {
                    if (record.target_scope.asInt() < self.scope_arena.countScopes() and
                        self.scope_arena.getScope(record.target_scope).kind == .fn_scope)
                    {
                        self.scope_arena.setScopeOwnerSymbol(record.target_scope, sym_idx);
                    }
                },
                .module_sym => {
                    if (!record.scope_id.isNone() and record.scope_id != self.prelude_scope and
                        record.target_scope.asInt() < self.scope_arena.countScopes())
                    {
                        const target_parent = self.scope_arena.getScope(record.target_scope).parent;
                        if (!target_parent.isNone() and target_parent != self.prelude_scope) {
                            self.scope_arena.setScopeOwnerSymbol(record.target_scope, sym_idx);
                        }
                    }
                },
                else => {},
            }
        }
        return sym_idx;
    }

    /// Resolves the direct owning container `SymbolIndex` of `scope_id`, preferring `ScopeRecord.owner_symbol`
    /// over `def_to_symbol.get(owner_def_id)` so nested items inside `[pub] mod Name { … }` resolve accurately.
    pub fn resolveScopeOwnerSymbol(self: *const SymbolTable, scope_id: ScopeId) ?SymbolIndex {
        if (scope_id.isNone() or scope_id.asInt() >= self.scope_arena.countScopes()) return null;
        const scope_rec = self.scope_arena.getScope(scope_id);
        if (!scope_rec.owner_symbol.isNone() and scope_rec.owner_symbol.asInt() < self.symbols.items.len) {
            return scope_rec.owner_symbol;
        }
        if (scope_rec.kind == .trait_scope) {
            if (self.trait_scope_to_symbol.get(scope_id.asInt())) |trait_idx| {
                if (!trait_idx.isNone() and trait_idx.asInt() < self.symbols.items.len) return trait_idx;
            }
        }
        if (!scope_rec.owner_def_id.isNone()) {
            if (self.def_to_symbol.get(scope_rec.owner_def_id.asInt())) |def_owner_idx| {
                if (!def_owner_idx.isNone() and def_owner_idx.asInt() < self.symbols.items.len) {
                    return def_owner_idx;
                }
            }
        }
        return null;
    }

    /// Appends `sym_idx` to the member list of `owner_def` in `owner_def_members`.
    pub fn registerOwnerDefMember(self: *SymbolTable, owner_def: DefId, sym_idx: SymbolIndex) !void {
        if (owner_def.isNone() or sym_idx.isNone()) return;
        const owner_gop = try self.owner_def_members.getOrPut(self.allocator, owner_def.asInt());
        if (!owner_gop.found_existing) {
            owner_gop.value_ptr.* = .empty;
        }
        try owner_gop.value_ptr.append(self.allocator, sym_idx);
    }

    /// Returns the ordered slice of member `SymbolIndex` handles owned by `owner_def` (`&.{}` if none).
    pub inline fn getOwnerDefMembers(self: *const SymbolTable, owner_def: DefId) []const SymbolIndex {
        if (owner_def.isNone()) return &.{};
        if (self.owner_def_members.getPtr(owner_def.asInt())) |list_ptr| {
            return list_ptr.items;
        }
        return &.{};
    }

    /// Clears all `owner_def_members` buckets belonging to `file_id` prior to re-collecting module items.
    pub fn clearFileOwnerDefMembers(self: *SymbolTable, file_id: FileId) void {
        var iter = self.owner_def_members.iterator();
        while (iter.next()) |kv| {
            if (DefId.fromInt(kv.key_ptr.*).fileId() == file_id) {
                kv.value_ptr.clearRetainingCapacity();
            }
        }
    }

    /// Retrieves a read-only pointer to the `SymbolRecord` at `sym_idx`.
    pub inline fn getSymbol(self: *const SymbolTable, sym_idx: SymbolIndex) *const SymbolRecord {
        if (sym_idx == BUILTIN_EXPECT_ATTR_SYM_IDX) return &BUILTIN_EXPECT_ATTR_RECORD;
        std.debug.assert(!sym_idx.isNone() and sym_idx.asInt() < self.symbols.items.len);
        return &self.symbols.items[sym_idx.asInt()];
    }

    /// Retrieves a mutable pointer to the `SymbolRecord` at `sym_idx`.
    pub inline fn getSymbolMut(self: *SymbolTable, sym_idx: SymbolIndex) *SymbolRecord {
        std.debug.assert(!sym_idx.isNone() and sym_idx.asInt() < self.symbols.items.len);
        return &self.symbols.items[sym_idx.asInt()];
    }

    /// Marks `sym_idx` (and its underlying target symbol if imported via `use`) as referenced.
    pub inline fn markSymbolUsed(self: *SymbolTable, sym_idx: SymbolIndex) void {
        if (sym_idx.isNone() or sym_idx.asInt() >= self.symbols.items.len) return;
        self.symbols.items[sym_idx.asInt()].flags.is_used = true;
        const target = self.symbols.items[sym_idx.asInt()].target_symbol;
        if (self.symbols.items[sym_idx.asInt()].kind == .use_alias_sym and
            !target.isNone() and target.asInt() < self.symbols.items.len)
        {
            self.symbols.items[target.asInt()].flags.is_used = true;
        }
    }

    /// Marks `sym_idx` as mutated or `&mut`/`&out`-borrowed after initialization (`W0405` pre-wire).
    pub inline fn markSymbolMutated(self: *SymbolTable, sym_idx: SymbolIndex) void {
        if (sym_idx.isNone() or sym_idx.asInt() >= self.symbols.items.len) return;
        self.symbols.items[sym_idx.asInt()].flags.is_mutated = true;
    }

    /// Removes stale `use_leaf_records` and `trait_alias_by_scope_and_target` entries for `file_id` before re-resolving.
    pub fn clearFileUseLeafRecords(self: *SymbolTable, file_id: FileId) void {
        var keep_len: usize = 0;
        for (self.use_leaf_records.items) |rec_item| {
            if (rec_item.file_id != file_id) {
                self.use_leaf_records.items[keep_len] = rec_item;
                keep_len += 1;
            }
        }
        self.use_leaf_records.items.len = keep_len;
        if (self.file_module_scopes.get(file_id.asInt())) |mod_scope| {
            var dead_keys: [64]u64 = undefined;
            var dead_len: usize = 0;
            var it = self.trait_alias_by_scope_and_target.keyIterator();
            while (it.next()) |key_ptr| {
                const scope_raw: u32 = @intCast(key_ptr.* >> 32);
                if (scope_raw == mod_scope.asInt() and dead_len < dead_keys.len) {
                    dead_keys[dead_len] = key_ptr.*;
                    dead_len += 1;
                }
            }
            for (dead_keys[0..dead_len]) |dead_key| {
                _ = self.trait_alias_by_scope_and_target.remove(dead_key);
            }
        }
    }

    /// Records cross-module visibility exercise (`has_parent_mod_ref` / `has_pkg_wide_ref`) on `raw_sym_idx` (`W0406`).
    pub fn recordCrossModuleAccess(self: *SymbolTable, caller_scope: ScopeId, raw_sym_idx: SymbolIndex) void {
        if (raw_sym_idx.isNone() or raw_sym_idx.asInt() >= self.symbols.items.len) return;
        if (caller_scope.isNone() or caller_scope.asInt() >= self.scope_arena.countScopes()) return;
        const raw_sym = self.symbols.items[raw_sym_idx.asInt()];
        const sym_idx = if (raw_sym.kind == .use_alias_sym and
            !raw_sym.target_symbol.isNone() and
            raw_sym.target_symbol.asInt() < self.symbols.items.len)
            raw_sym.target_symbol
        else
            raw_sym_idx;
        const sym_ptr = &self.symbols.items[sym_idx.asInt()];
        if (sym_ptr.flags.is_builtin or sym_ptr.scope_id.isNone() or
            sym_ptr.scope_id.asInt() >= self.scope_arena.countScopes())
        {
            return;
        }
        const decl_scope_rec = self.scope_arena.getScope(sym_ptr.scope_id);
        const caller_scope_rec = self.scope_arena.getScope(caller_scope);
        if (caller_scope_rec.pkg_id != decl_scope_rec.pkg_id) {
            sym_ptr.flags.has_pkg_wide_ref = true;
            return;
        }
        const def_mod = decl_scope_rec.enclosing_module;
        const caller_mod = caller_scope_rec.enclosing_module;
        if (def_mod.isNone() or caller_mod.isNone() or caller_mod == def_mod) return;

        const is_super_ok = self.isVisibilityAllowedForFile(
            .pub_super,
            decl_scope_rec.file_id,
            def_mod,
            decl_scope_rec.pkg_id,
            caller_scope_rec.file_id,
            caller_mod,
            caller_scope_rec.pkg_id,
        );
        if (is_super_ok) {
            sym_ptr.flags.has_parent_mod_ref = true;
        } else {
            sym_ptr.flags.has_pkg_wide_ref = true;
        }

        if (self.resolveScopeOwnerSymbol(sym_ptr.scope_id)) |owner_idx| {
            if (owner_idx != sym_idx) {
                if (is_super_ok) {
                    self.symbols.items[owner_idx.asInt()].flags.has_parent_mod_ref = true;
                } else {
                    self.symbols.items[owner_idx.asInt()].flags.has_pkg_wide_ref = true;
                }
            }
        }
    }

    /// Marks an imported `trait_sym` alias in `caller_scope`'s lexical chain as used (`W0404` & `W0406`).
    pub fn markImportedTraitUsed(self: *SymbolTable, caller_scope: ScopeId, trait_sym_idx: SymbolIndex) void {
        if (trait_sym_idx.isNone() or trait_sym_idx.asInt() >= self.symbols.items.len) return;
        self.markSymbolUsed(trait_sym_idx);
        self.recordCrossModuleAccess(caller_scope, trait_sym_idx);
        if (self.trait_alias_by_scope_and_target.count() == 0) return;
        var cur = caller_scope;
        var steps: usize = 0;
        while (!cur.isNone() and cur.asInt() < self.scope_arena.countScopes() and steps <= MAX_SCOPE_DEPTH) : (steps += 1) {
            const key: u64 = (@as(u64, cur.asInt()) << 32) | @as(u64, trait_sym_idx.asInt());
            if (self.trait_alias_by_scope_and_target.get(key)) |alias_idx| {
                self.markSymbolUsed(alias_idx);
                break;
            }
            cur = self.scope_arena.getScope(cur).parent;
        }
    }

    /// Marks `resolved_idx` and any matching lexical `use` alias for `queried_name` in `caller_scope` as used.
    pub fn markLexicalSymbolUsed(
        self: *SymbolTable,
        caller_scope: ScopeId,
        queried_name: SymbolId,
        resolved_idx: SymbolIndex,
    ) void {
        if (resolved_idx.isNone() or resolved_idx.asInt() >= self.symbols.items.len) return;
        self.markSymbolUsed(resolved_idx);
        self.recordCrossModuleAccess(caller_scope, resolved_idx);
        if (queried_name.isNone()) return;

        var effective_idx = resolved_idx;
        var effective_sym = self.symbols.items[resolved_idx.asInt()];
        if (effective_sym.kind == .fn_sym and effective_sym.extra_flags.is_constructor and
            !effective_sym.scope_id.isNone() and effective_sym.scope_id.asInt() < self.scope_arena.countScopes())
        {
            const sc_rec = self.scope_arena.getScope(effective_sym.scope_id);
            if (sc_rec.kind == .nominal_type_scope) {
                if (self.resolveScopeOwnerSymbol(effective_sym.scope_id)) |owner_idx| {
                    self.markSymbolUsed(owner_idx);
                    self.recordCrossModuleAccess(caller_scope, owner_idx);
                    effective_idx = owner_idx;
                    effective_sym = self.symbols.items[owner_idx.asInt()];
                }
            }
        }

        const target_ns = effective_sym.namespace;
        var cur = caller_scope;
        var steps: usize = 0;
        while (!cur.isNone() and cur.asInt() < self.scope_arena.countScopes() and steps <= MAX_SCOPE_DEPTH) : (steps += 1) {
            if (self.scoped_map.get(packScopedSymbolKey(cur, queried_name, target_ns))) |cand_idx| {
                if (cand_idx == effective_idx) {
                    self.markSymbolUsed(cand_idx);
                    break;
                }
                const cand_sym = self.symbols.items[cand_idx.asInt()];
                if (cand_sym.kind == .use_alias_sym) {
                    var unwrapped_idx = cand_sym.target_symbol;
                    var hop: u8 = 0;
                    while (!unwrapped_idx.isNone() and unwrapped_idx.asInt() < self.symbols.items.len and hop < 16) : (hop += 1) {
                        const unwrapped_sym = self.symbols.items[unwrapped_idx.asInt()];
                        if (unwrapped_sym.kind != .use_alias_sym or unwrapped_sym.target_symbol.isNone()) break;
                        unwrapped_idx = unwrapped_sym.target_symbol;
                    }
                    const matches_overload_sibling = !unwrapped_idx.isNone() and
                        unwrapped_idx.asInt() < self.symbols.items.len and
                        effective_sym.flags.is_overload and
                        self.symbols.items[unwrapped_idx.asInt()].flags.is_overload and
                        self.symbols.items[unwrapped_idx.asInt()].scope_id == effective_sym.scope_id and
                        self.symbols.items[unwrapped_idx.asInt()].name == effective_sym.name;
                    if (cand_sym.target_symbol == effective_idx or
                        unwrapped_idx == effective_idx or
                        matches_overload_sibling)
                    {
                        var alias_walk = cand_idx;
                        var mark_hop: u8 = 0;
                        while (!alias_walk.isNone() and alias_walk.asInt() < self.symbols.items.len and mark_hop < 16) : (mark_hop += 1) {
                            self.markSymbolUsed(alias_walk);
                            self.recordCrossModuleAccess(caller_scope, alias_walk);
                            const step_sym = self.symbols.items[alias_walk.asInt()];
                            if (step_sym.kind != .use_alias_sym) break;
                            alias_walk = step_sym.target_symbol;
                        }
                        break;
                    }
                }
            }
            cur = self.scope_arena.getScope(cur).parent;
        }
    }

    /// Marks a target-scope member/method `resolved_idx` used from `caller_scope`, propagating `impl_method_trait` (`W0404`/`W0406`).
    pub fn markTargetScopeSymbolUsed(
        self: *SymbolTable,
        caller_scope: ScopeId,
        resolved_idx: SymbolIndex,
    ) void {
        if (resolved_idx.isNone() or resolved_idx.asInt() >= self.symbols.items.len) return;
        self.markSymbolUsed(resolved_idx);
        self.recordCrossModuleAccess(caller_scope, resolved_idx);
        if (self.impl_method_trait.get(resolved_idx.asInt())) |trait_sym_idx| {
            self.markImportedTraitUsed(caller_scope, trait_sym_idx);
        }
    }

    /// Returns the slice of `SymbolIndex` members declared directly inside `scope_id`.
    pub fn getScopeMembers(self: *const SymbolTable, scope_id: ScopeId) []const SymbolIndex {
        if (self.scope_members.getPtr(scope_id.asInt())) |list_ptr| {
            return list_ptr.items;
        }
        return &.{};
    }

    /// Prunes prior body-local bindings from `fn_scope` and resets parameter `is_used`/`is_mutated` flags before body re-checking.
    pub fn resetFnScopeForBodyRecheck(
        self: *SymbolTable,
        fn_scope: ScopeId,
        param_specs: []const FnParamSpec,
    ) void {
        if (fn_scope.isNone()) return;
        const list_ptr = self.scope_members.getPtr(fn_scope.asInt()) orelse return;
        var write_idx: usize = 0;
        for (list_ptr.items) |mem_idx| {
            const mem_sym = self.getSymbol(mem_idx).*;
            const is_sig_param = switch (mem_sym.kind) {
                .param_sym, .type_param_sym, .const_param_sym => true,
                else => false,
            };
            if (is_sig_param) {
                if (mem_sym.kind == .param_sym) {
                    const param_mut = self.getSymbolMut(mem_idx);
                    param_mut.flags.is_used =
                        mem_sym.member_ordinal < param_specs.len and
                        param_specs[mem_sym.member_ordinal].is_used_by_default;
                    param_mut.flags.is_mutated = false;
                }
                list_ptr.items[write_idx] = mem_idx;
                write_idx += 1;
            } else {
                const scoped_key = packScopedSymbolKey(fn_scope, mem_sym.name, mem_sym.namespace);
                if (self.scoped_map.get(scoped_key) == mem_idx) {
                    _ = self.scoped_map.remove(scoped_key);
                }
            }
        }
        list_ptr.items.len = write_idx;
    }

    /// Purges prior symbols declared in `target_fid` from a single shared inherent `ScopeId`.
    fn purgeFileMembersFromInherentScope(
        self: *SymbolTable,
        inh_scope: ScopeId,
        target_fid: FileId,
    ) !void {
        if (inh_scope.isNone()) return;
        const list_ptr = self.scope_members.getPtr(inh_scope.asInt()) orelse return;
        var has_removed = false;
        for (list_ptr.items) |mem_idx| {
            const mem_sym = self.getSymbol(mem_idx).*;
            if (!mem_sym.flags.is_builtin and mem_sym.decl_span.file_id == target_fid) {
                has_removed = true;
                break;
            }
        }
        if (!has_removed) return;

        for (list_ptr.items) |mem_idx| {
            const mem_sym = self.getSymbol(mem_idx).*;
            if (mem_sym.flags.is_builtin) continue;
            _ = self.scoped_map.remove(packScopedSymbolKey(inh_scope, mem_sym.name, mem_sym.namespace));
        }

        var write_idx: usize = 0;
        for (list_ptr.items) |mem_idx| {
            const mem_sym = self.getSymbol(mem_idx).*;
            if (mem_sym.flags.is_builtin) {
                list_ptr.items[write_idx] = mem_idx;
                write_idx += 1;
                continue;
            }
            if (mem_sym.kind == .overload_group_sym and !mem_sym.target_symbol.isNone() and
                mem_sym.target_symbol.asInt() < self.overload_sets.items.len)
            {
                const ov_set = &self.overload_sets.items[mem_sym.target_symbol.asInt()];
                var ov_write: usize = 0;
                for (ov_set.members.items) |ov_mem_idx| {
                    if (self.getSymbol(ov_mem_idx).decl_span.file_id != target_fid) {
                        ov_set.members.items[ov_write] = ov_mem_idx;
                        ov_write += 1;
                    }
                }
                ov_set.members.items.len = ov_write;
                if (ov_write > 0) {
                    const scoped_key = packScopedSymbolKey(inh_scope, mem_sym.name, mem_sym.namespace);
                    const mapped_idx = if (ov_write == 1) ov_set.members.items[0] else mem_idx;
                    try self.scoped_map.put(self.allocator, scoped_key, mapped_idx);
                    list_ptr.items[write_idx] = mem_idx;
                    write_idx += 1;
                }
                continue;
            }
            if (mem_sym.decl_span.file_id != target_fid) {
                const scoped_key = packScopedSymbolKey(inh_scope, mem_sym.name, mem_sym.namespace);
                if (!self.scoped_map.contains(scoped_key)) {
                    try self.scoped_map.put(self.allocator, scoped_key, mem_idx);
                }
                list_ptr.items[write_idx] = mem_idx;
                write_idx += 1;
            }
        }
        list_ptr.items.len = write_idx;
    }

    /// Purges prior symbols declared in `target_fid` from shared primitive and slice inherent scopes before Pass-1 re-collection.
    pub fn purgeFileMembersFromPrimInherentScopes(
        self: *SymbolTable,
        target_fid: FileId,
    ) !void {
        if (target_fid.isNone()) return;
        for (self.prim_inherent_scopes) |prim_scope| {
            try self.purgeFileMembersFromInherentScope(prim_scope, target_fid);
        }
        try self.purgeFileMembersFromInherentScope(self.generic_slice_inherent_scope, target_fid);
        try self.purgeFileMembersFromInherentScope(self.u8_slice_inherent_scope, target_fid);
    }

    /// Returns `true` when `trait_sym` originates from `.std_core` or built-in compiler definitions.
    inline fn isStdOrBuiltinTraitRecord(self: *const SymbolTable, trait_sym: SymbolRecord) bool {
        return trait_sym.flags.is_builtin or
            trait_sym.decl_span.file_id.isNone() or
            self.getFilePackageId(trait_sym.decl_span.file_id) == .std_core;
    }

    /// Registers `(target_ty, trait_sym_idx)` in `trait_impl_pairs` and updates $O(1)$ name/drop secondary indices.
    pub fn registerTraitImplPair(
        self: *SymbolTable,
        target_ty: TypeId,
        trait_sym_idx: SymbolIndex,
    ) !void {
        try self.trait_impl_pairs.put(self.allocator, packTraitImplKey(target_ty, trait_sym_idx), {});
        if (trait_sym_idx.isNone() or trait_sym_idx.asInt() >= self.symbols.items.len) return;
        const trait_sym = self.getSymbol(trait_sym_idx).*;
        if (std.mem.eql(u8, trait_sym.name_text, "Drop") or
            std.mem.eql(u8, trait_sym.name_text, "AutoDrop"))
        {
            try self.drop_trait_impl_types.put(self.allocator, target_ty.toU32(), {});
        }
        if (self.isStdOrBuiltinTraitRecord(trait_sym) and !trait_sym.name.isNone()) {
            try self.std_trait_name_impl_pairs.put(
                self.allocator,
                packTraitNameImplKey(target_ty, trait_sym.name),
                {},
            );
        }
    }

    /// Removes `(target_ty, trait_sym_idx)` from `trait_impl_pairs` and keeps secondary name/drop indices coherent.
    pub fn removeTraitImplPair(
        self: *SymbolTable,
        target_ty: TypeId,
        trait_sym_idx: SymbolIndex,
    ) void {
        if (!self.trait_impl_pairs.remove(packTraitImplKey(target_ty, trait_sym_idx))) return;
        if (trait_sym_idx.isNone() or trait_sym_idx.asInt() >= self.symbols.items.len) return;
        const trait_sym = self.getSymbol(trait_sym_idx).*;
        if (self.isStdOrBuiltinTraitRecord(trait_sym) and !trait_sym.name.isNone()) {
            var has_remaining_std_same_name = false;
            var key_iter = self.trait_impl_pairs.keyIterator();
            while (key_iter.next()) |packed_key| {
                if (@as(u32, @truncate(packed_key.* >> 32)) != target_ty.toU32()) continue;
                const other_trait_idx = SymbolIndex.fromInt(@truncate(packed_key.*));
                if (other_trait_idx.isNone() or other_trait_idx.asInt() >= self.symbols.items.len) continue;
                const other_sym = self.getSymbol(other_trait_idx).*;
                if (other_sym.name == trait_sym.name and self.isStdOrBuiltinTraitRecord(other_sym)) {
                    has_remaining_std_same_name = true;
                    break;
                }
            }
            if (!has_remaining_std_same_name) {
                _ = self.std_trait_name_impl_pairs.remove(packTraitNameImplKey(target_ty, trait_sym.name));
            }
        }
        if (std.mem.eql(u8, trait_sym.name_text, "Drop") or
            std.mem.eql(u8, trait_sym.name_text, "AutoDrop"))
        {
            var has_remaining_drop = false;
            var drop_iter = self.trait_impl_pairs.keyIterator();
            while (drop_iter.next()) |packed_key| {
                if (@as(u32, @truncate(packed_key.* >> 32)) != target_ty.toU32()) continue;
                const other_trait_idx = SymbolIndex.fromInt(@truncate(packed_key.*));
                if (other_trait_idx.isNone() or other_trait_idx.asInt() >= self.symbols.items.len) continue;
                const other_name = self.getSymbol(other_trait_idx).name_text;
                if (std.mem.eql(u8, other_name, "Drop") or std.mem.eql(u8, other_name, "AutoDrop")) {
                    has_remaining_drop = true;
                    break;
                }
            }
            if (!has_remaining_drop) {
                _ = self.drop_trait_impl_types.remove(target_ty.toU32());
            }
        }
    }

    /// Returns the total number of symbols in `self.symbols`.
    pub inline fn countSymbols(self: *const SymbolTable) u32 {
        return @intCast(self.symbols.items.len);
    }

    /// Returns the `OverloadSet` for `(scope_id, name)` if one is registered.
    pub fn getOverloadSet(
        self: *const SymbolTable,
        scope_id: ScopeId,
        name: SymbolId,
    ) ?*const OverloadSet {
        const sym_idx = self.lookupInScopeDirect(scope_id, name, NamespaceMask.VALUE_ONLY);
        if (sym_idx.isNone()) return null;
        const sym = self.getSymbol(sym_idx);
        if (sym.kind == .overload_group_sym and !sym.target_symbol.isNone() and
            sym.target_symbol.asInt() < self.overload_sets.items.len)
        {
            return &self.overload_sets.items[sym.target_symbol.asInt()];
        }
        return null;
    }

    /// Registers a symbol in `(record.scope_id, record.name, record.namespace)`, enforcing `E0408` and `@overload`.
    pub fn defineSymbol(
        self: *SymbolTable,
        record: SymbolRecord,
        diagnostic_sink: ?*DiagnosticSink,
    ) !SymbolIndex {
        const key = packScopedSymbolKey(record.scope_id, record.name, record.namespace);
        if (self.scoped_map.get(key)) |existing_idx| {
            const existing = self.getSymbol(existing_idx).*;

            // [1] Explicit `@overload` function and multi-arity `subscript` group handling (`DR-02` §1.4 & `SE-21`):
            if (record.namespace == .value_ns and record.kind == .fn_sym and
                (existing.kind == .fn_sym or existing.kind == .overload_group_sym))
            {
                const is_overload_family = (record.flags.is_overload and existing.flags.is_overload) or
                    (record.extra_flags.is_subscript and existing.extra_flags.is_subscript);
                if (is_overload_family) {
                    const new_fn_idx = try self.appendSymbol(record);
                    if (!record.def_id.isNone()) {
                        try self.def_to_symbol.put(self.allocator, record.def_id.asInt(), new_fn_idx);
                    }
                    const merged_vis: Visibility = @fromBackingInt(
                        @max(@backingInt(existing.visibility), @backingInt(record.visibility)),
                    );
                    if (existing.kind == .overload_group_sym) {
                        const ov_idx = existing.target_symbol.asInt();
                        try self.overload_sets.items[ov_idx].members.append(self.allocator, new_fn_idx);
                        self.getSymbolMut(existing_idx).visibility = merged_vis;
                        self.getSymbolMut(existing_idx).flags.is_pub = (merged_vis == .public);
                        return new_fn_idx;
                    }

                    // Upgrade the first `fn_sym` and the new `fn_sym` into an `OverloadSet`:
                    const ov_set_idx: u32 = @intCast(self.overload_sets.items.len);
                    var new_ov_set = OverloadSet{
                        .name = record.name,
                        .scope_id = record.scope_id,
                    };
                    try new_ov_set.members.append(self.allocator, existing_idx);
                    try new_ov_set.members.append(self.allocator, new_fn_idx);
                    try self.overload_sets.append(self.allocator, new_ov_set);

                    const group_sym_idx = try self.appendSymbol(.{
                        .name = record.name,
                        .name_text = record.name_text,
                        .kind = .overload_group_sym,
                        .namespace = .value_ns,
                        .visibility = merged_vis,
                        .flags = .{
                            .is_pub = (merged_vis == .public),
                            .is_overload = true,
                        },
                        .extra_flags = .{
                            .is_subscript = record.extra_flags.is_subscript,
                        },
                        .scope_id = record.scope_id,
                        .decl_span = existing.decl_span,
                        .target_symbol = SymbolIndex.fromInt(ov_set_idx),
                    });
                    try self.scoped_map.put(self.allocator, key, group_sym_idx);
                    return new_fn_idx;
                }

                // Defer duplicate `E0408` until `@cfg` evaluation when either candidate carries `@cfg` (`SE-18`):
                if (existing.has_cfg_attr or record.has_cfg_attr) {
                    const cfg_fn_idx = try self.appendSymbol(record);
                    if (!record.def_id.isNone()) {
                        try self.def_to_symbol.put(self.allocator, record.def_id.asInt(), cfg_fn_idx);
                    }
                    return cfg_fn_idx;
                }

                // Missing `@overload` on one or both functions in the same scope -> emit `E0408`:
                if (diagnostic_sink) |sink| {
                    try emitDuplicateDefinitionDiagnostic(
                        sink,
                        record.name_text,
                        record.decl_span,
                        existing.decl_span,
                        true,
                    );
                }
                const dup_fn_idx = try self.appendSymbol(record);
                if (!record.def_id.isNone()) {
                    try self.def_to_symbol.put(self.allocator, record.def_id.asInt(), dup_fn_idx);
                }
                return dup_fn_idx;
            }

            // [2] Local variable shadowing inside `.block_scope` / `.match_arm_scope` is permitted across nested blocks,
            //     and within the same block `let x = …; let x = …;` rebinds `x` cleanly in CoreX/Rust style:
            const scope_kind = self.scope_arena.getScope(record.scope_id).kind;
            if (scope_kind == .fn_scope or scope_kind == .block_scope or
                scope_kind == .match_arm_scope or scope_kind == .loop_scope or
                scope_kind == .condition_scope)
            {
                if (record.kind == .local_let_sym or record.kind == .local_var_sym) {
                    const shadowed_idx = try self.appendSymbol(record);
                    try self.scoped_map.put(self.allocator, key, shadowed_idx);
                    return shadowed_idx;
                }
            }

            // [2.5] Distinct `test "…"` and `bench "…"` items sharing a description string do not collide:
            if ((record.extra_flags.is_test or record.extra_flags.is_bench) and
                (existing.extra_flags.is_test != record.extra_flags.is_test or
                    existing.extra_flags.is_bench != record.extra_flags.is_bench))
            {
                const distinct_tb_idx = try self.appendSymbol(record);
                if (!record.def_id.isNone()) {
                    try self.def_to_symbol.put(self.allocator, record.def_id.asInt(), distinct_tb_idx);
                }
                return distinct_tb_idx;
            }

            // [2.6] Real module declaration or `pub use` import supersedes a synthetic `is_builtin` stub:
            if (existing.flags.is_builtin and !record.flags.is_builtin) {
                if (self.scope_members.getPtr(record.scope_id.asInt())) |members_list| {
                    var write_idx: usize = 0;
                    for (members_list.items) |cand_idx| {
                        if (cand_idx != existing_idx) {
                            members_list.items[write_idx] = cand_idx;
                            write_idx += 1;
                        }
                    }
                    members_list.items.len = write_idx;
                }
                const real_idx = try self.appendSymbol(record);
                try self.scoped_map.put(self.allocator, key, real_idx);
                if (!record.def_id.isNone()) {
                    try self.def_to_symbol.put(self.allocator, record.def_id.asInt(), real_idx);
                }
                return real_idx;
            }

            // [2.8] Defer duplicate `E0408` until `@cfg` pruning when either declaration carries `@cfg` (`SE-18`):
            if (existing.has_cfg_attr or record.has_cfg_attr) {
                const cfg_sym_idx = try self.appendSymbol(record);
                if (!record.def_id.isNone()) {
                    try self.def_to_symbol.put(self.allocator, record.def_id.asInt(), cfg_sym_idx);
                }
                return cfg_sym_idx;
            }

            // [3] Duplicate top-level or parameter definition in the same scope and namespace -> emit `E0408`:
            if (diagnostic_sink) |sink| {
                if (!existing.flags.is_imported or !record.flags.is_imported) {
                    try emitDuplicateDefinitionDiagnostic(
                        sink,
                        record.name_text,
                        record.decl_span,
                        existing.decl_span,
                        false,
                    );
                }
            }
            const fallback_idx = try self.appendSymbol(record);
            if (!record.def_id.isNone()) {
                try self.def_to_symbol.put(self.allocator, record.def_id.asInt(), fallback_idx);
            }
            return fallback_idx;
        }

        // Guard against cross-namespace inline `mod Name` <-> `.type_ns` `Name` ambiguity (`SW-047`, `E0408`):
        if (!record.flags.is_builtin and !record.flags.is_imported) {
            if (record.kind == .module_sym) {
                if (self.scoped_map.get(packScopedSymbolKey(record.scope_id, record.name, .type_ns))) |ty_idx| {
                    const existing_ty = self.getSymbol(ty_idx).*;
                    if (!existing_ty.flags.is_builtin and !existing_ty.has_cfg_attr and !record.has_cfg_attr) {
                        if (diagnostic_sink) |sink| {
                            try emitDuplicateDefinitionDiagnostic(
                                sink,
                                record.name_text,
                                record.decl_span,
                                existing_ty.decl_span,
                                false,
                            );
                        }
                    }
                }
            } else if (record.namespace == .type_ns) {
                if (self.scoped_map.get(packScopedSymbolKey(record.scope_id, record.name, .value_ns))) |val_idx| {
                    const existing_val = self.getSymbol(val_idx).*;
                    if (existing_val.kind == .module_sym and !existing_val.flags.is_imported and
                        !existing_val.flags.is_builtin and !existing_val.has_cfg_attr and !record.has_cfg_attr)
                    {
                        if (diagnostic_sink) |sink| {
                            try emitDuplicateDefinitionDiagnostic(
                                sink,
                                record.name_text,
                                record.decl_span,
                                existing_val.decl_span,
                                false,
                            );
                        }
                    }
                }
            }
        }

        const sym_idx = try self.appendSymbol(record);
        try self.scoped_map.put(self.allocator, key, sym_idx);
        if (!record.def_id.isNone()) {
            try self.def_to_symbol.put(self.allocator, record.def_id.asInt(), sym_idx);
        }
        return sym_idx;
    }

    /// Looks up `name` in `scope_id` (without walking parents) across the namespaces in `mask`.
    pub fn lookupInScopeDirect(
        self: *const SymbolTable,
        scope_id: ScopeId,
        name: SymbolId,
        mask: NamespaceMask,
    ) SymbolIndex {
        if (scope_id.isNone() or name.isNone()) return .none;
        if (mask.is_value) {
            if (self.scoped_map.get(packScopedSymbolKey(scope_id, name, .value_ns))) |idx| return idx;
        }
        if (mask.is_const) {
            if (self.scoped_map.get(packScopedSymbolKey(scope_id, name, .const_ns))) |idx| return idx;
        }
        if (mask.is_type) {
            if (self.scoped_map.get(packScopedSymbolKey(scope_id, name, .type_ns))) |idx| return idx;
        }
        return .none;
    }

    /// Returns the inherent member `ScopeId` registered for a static `TypeId` (`0..63`), or `.none`.
    pub inline fn getBuiltinTypeMemberScope(self: *const SymbolTable, type_id: TypeId) ScopeId {
        if (!type_id.isError() and type_id.toU32() < self.prim_inherent_scopes.len) {
            const cached = self.prim_inherent_scopes[type_id.toU32()];
            if (!cached.isNone()) return cached;
        }
        if (self.type_to_symbol.get(type_id.toU32())) |sym_idx| {
            return self.getSymbol(sym_idx).target_scope;
        }
        return .none;
    }

    /// Lazily populates `Bencher.{state_ptr, batch_iters}` on first `.bencher_ty` member access (`STD-04`).
    pub fn ensureBencherBuiltinFields(
        self: *SymbolTable,
        interner: *StringInterner,
        state_ptr_ty: TypeId,
    ) std.mem.Allocator.Error!void {
        const member_scope = self.getBuiltinTypeMemberScope(.bencher_ty);
        if (member_scope.isNone()) return;
        const state_ptr_name = try interner.intern("state_ptr");
        const existing_sp = self.lookupInScopeDirect(member_scope, state_ptr_name, NamespaceMask.VALUE_ONLY);
        if (!existing_sp.isNone()) {
            if (self.getSymbol(existing_sp).type_id.isError() and !state_ptr_ty.isError()) {
                self.getSymbolMut(existing_sp).type_id = state_ptr_ty;
            }
            return;
        }
        const state_ptr_idx = try self.appendSymbol(.{
            .name = state_ptr_name,
            .name_text = interner.get(state_ptr_name),
            .kind = .field_sym,
            .namespace = .value_ns,
            .visibility = .pub_pkg,
            .flags = .{ .is_used = true, .is_builtin = true },
            .scope_id = member_scope,
            .type_id = state_ptr_ty,
            .member_ordinal = 0,
        });
        try self.scoped_map.put(
            self.allocator,
            packScopedSymbolKey(member_scope, state_ptr_name, .value_ns),
            state_ptr_idx,
        );
        const batch_iters_name = try interner.intern("batch_iters");
        const batch_iters_idx = try self.appendSymbol(.{
            .name = batch_iters_name,
            .name_text = interner.get(batch_iters_name),
            .kind = .field_sym,
            .namespace = .value_ns,
            .visibility = .public,
            .flags = .{ .is_pub = true, .is_used = true, .is_builtin = true },
            .scope_id = member_scope,
            .type_id = .usize_ty,
            .member_ordinal = 1,
        });
        try self.scoped_map.put(
            self.allocator,
            packScopedSymbolKey(member_scope, batch_iters_name, .value_ns),
            batch_iters_idx,
        );
        const gop_members = try self.scope_members.getOrPutValue(
            self.allocator,
            member_scope.asInt(),
            .empty,
        );
        try gop_members.value_ptr.insertSlice(self.allocator, 0, &.{ state_ptr_idx, batch_iters_idx });
    }

    /// Looks up a type `SymbolIndex` inside `cx.<submod_name>` (or `core.<submod_name>`) in $O(1)$.
    pub fn lookupCxSubmoduleSymbol(
        self: *const SymbolTable,
        interner: *const StringInterner,
        submod_name: []const u8,
        type_name: []const u8,
    ) SymbolIndex {
        const submod_id = interner.lookup(submod_name) orelse return .none;
        const type_sym_id = interner.lookup(type_name) orelse return .none;
        const root_scope = if (!self.cx_prelude_scope.isNone())
            self.cx_prelude_scope
        else
            self.cx_root_scope;
        if (!root_scope.isNone()) {
            const mod_sym_idx = self.unwrapAliasSymbolIdx(
                self.lookupInScopeDirect(root_scope, submod_id, NamespaceMask.VALUE_ONLY),
            );
            if (!mod_sym_idx.isNone()) {
                const resolved_mod = self.getSymbol(mod_sym_idx);
                if (!resolved_mod.target_scope.isNone()) {
                    const found = self.lookupInScopeDirect(
                        resolved_mod.target_scope,
                        type_sym_id,
                        NamespaceMask.TYPE_ONLY,
                    );
                    if (!found.isNone()) return self.unwrapAliasSymbolIdx(found);
                }
            }
        }
        if (!self.prelude_scope.isNone()) {
            if (interner.lookup("core")) |core_id| {
                const core_idx = self.unwrapAliasSymbolIdx(
                    self.lookupInScopeDirect(self.prelude_scope, core_id, NamespaceMask.VALUE_ONLY),
                );
                const core_scope: ScopeId = if (!core_idx.isNone())
                    self.getSymbol(core_idx).target_scope
                else
                    self.named_module_scopes.get(core_id.asInt()) orelse .none;
                if (!core_scope.isNone()) {
                    const sub_idx = self.unwrapAliasSymbolIdx(
                        self.lookupInScopeDirect(core_scope, submod_id, NamespaceMask.VALUE_ONLY),
                    );
                    if (!sub_idx.isNone()) {
                        const sub_scope = self.getSymbol(sub_idx).target_scope;
                        if (!sub_scope.isNone()) {
                            const found_core = self.lookupInScopeDirect(
                                sub_scope,
                                type_sym_id,
                                NamespaceMask.TYPE_ONLY,
                            );
                            return self.unwrapAliasSymbolIdx(found_core);
                        }
                    }
                }
            }
        }
        return .none;
    }

    /// Resolves a nominal struct `TypeId` inside `cx.<submod_name>` in $O(1)$ when `stdlib/cx` is mounted.
    pub fn lookupCxSubmoduleType(
        self: *const SymbolTable,
        interner: *const StringInterner,
        submod_name: []const u8,
        type_name: []const u8,
    ) ?TypeId {
        const found_idx = self.unwrapAliasSymbolIdx(
            self.lookupCxSubmoduleSymbol(interner, submod_name, type_name),
        );
        if (found_idx.isNone()) return null;
        const found_sym = self.getSymbol(found_idx).*;
        if (found_sym.kind == .struct_sym and !found_sym.type_id.isError()) {
            return found_sym.type_id;
        }
        return null;
    }

    /// Walks up the lexical parent chain from `start_scope` to `.global_prelude` looking up `name` in `mask`.
    pub fn lookupLexical(
        self: *const SymbolTable,
        start_scope: ScopeId,
        name: SymbolId,
        mask: NamespaceMask,
    ) LookupResult {
        if (name.isNone()) return .not_found;
        var cursor = start_scope;
        var steps: usize = 0;
        while (!cursor.isNone() and cursor.asInt() < self.scope_arena.countScopes() and steps <= MAX_SCOPE_DEPTH) : (steps += 1) {
            if (cursor == self.prelude_scope and !self.cx_prelude_scope.isNone() and
                start_scope != self.prelude_scope and start_scope != self.cx_prelude_scope)
            {
                const start_rec = if (!start_scope.isNone() and start_scope.asInt() < self.scope_arena.countScopes())
                    self.scope_arena.getScope(start_scope)
                else
                    null;
                const is_in_cx_mod = start_rec != null and start_rec.?.enclosing_module == self.cx_prelude_scope;
                const is_in_core_kernel = start_rec != null and !start_rec.?.file_id.isNone() and
                    self.core_kernel_files.contains(start_rec.?.file_id.asInt());
                if (!is_in_cx_mod and !is_in_core_kernel) {
                    const cx_idx = self.lookupInScopeDirect(self.cx_prelude_scope, name, mask);
                    if (!cx_idx.isNone()) {
                        const cx_sym = self.getSymbol(cx_idx);
                        const unwrapped_cx_idx = self.unwrapAliasSymbolIdx(cx_idx);
                        const unwrapped_cx = if (!unwrapped_cx_idx.isNone())
                            self.getSymbol(unwrapped_cx_idx)
                        else
                            cx_sym;
                        if (cx_sym.visibility == .public and
                            cx_sym.kind != .module_sym and
                            unwrapped_cx.kind != .module_sym)
                        {
                            return self.checkSymbolVisibility(cx_idx, start_scope);
                        }
                    }
                }
            }
            const sym_idx = self.lookupInScopeDirect(cursor, name, mask);
            if (!sym_idx.isNone()) {
                return self.checkSymbolVisibility(sym_idx, start_scope);
            }
            cursor = self.scope_arena.getScope(cursor).parent;
        }
        if (!self.expect_attr_name_id.isNone() and name == self.expect_attr_name_id and
            mask.contains(.type_ns) and !mask.contains(.value_ns))
        {
            return .{ .found = BUILTIN_EXPECT_ATTR_SYM_IDX };
        }
        return .not_found;
    }

    /// Looks up `name` inside `target_scope` from `caller_scope`, enforcing 4-tier visibility (`E0409`/`E0433`).
    pub fn lookupInTargetScope(
        self: *const SymbolTable,
        target_scope: ScopeId,
        caller_scope: ScopeId,
        name: SymbolId,
        mask: NamespaceMask,
    ) LookupResult {
        const sym_idx = self.lookupInScopeDirect(target_scope, name, mask);
        if (sym_idx.isNone()) return .not_found;
        return self.checkSymbolVisibility(sym_idx, caller_scope);
    }

    /// Probes `target_scope` for an `@attribute_schema` struct matching `snake_lex` (`<PascalCase>Attr` / `<PascalCase>`).
    pub fn lookupAttributeSchemaInTargetScope(
        self: *const SymbolTable,
        interner: *StringInterner,
        target_scope: ScopeId,
        caller_scope: ScopeId,
        snake_lex: []const u8,
    ) !LookupResult {
        if (target_scope.isNone() or snake_lex.len == 0 or snake_lex.len > 116) return .not_found;
        if (snake_lex[0] < 'a' or snake_lex[0] > 'z') return .not_found;

        var pascal_buf: [128]u8 = undefined;
        var pascal_len: usize = 0;
        var should_cap = true;
        for (snake_lex) |byte_val| {
            if (byte_val == '_') {
                should_cap = true;
                continue;
            }
            if (pascal_len >= 120) return .not_found;
            pascal_buf[pascal_len] = if (should_cap and byte_val >= 'a' and byte_val <= 'z')
                byte_val - 32
            else
                byte_val;
            pascal_len += 1;
            should_cap = false;
        }
        if (pascal_len == 0) return .not_found;

        @memcpy(pascal_buf[pascal_len .. pascal_len + 4], "Attr");
        const candidate_slices = [2][]const u8{
            pascal_buf[0 .. pascal_len + 4],
            pascal_buf[0..pascal_len],
        };
        for (candidate_slices) |cand_name| {
            const cand_id = interner.lookup(cand_name) orelse continue;
            const cand_idx = self.lookupInScopeDirect(target_scope, cand_id, NamespaceMask.TYPE_ONLY);
            if (cand_idx.isNone()) continue;
            const unwrapped_idx = self.unwrapAliasSymbolIdx(cand_idx);
            const target_idx = if (!unwrapped_idx.isNone()) unwrapped_idx else cand_idx;
            if (!self.getSymbol(target_idx).flags.is_attribute_schema) continue;
            _ = try interner.intern(cand_name);
            return self.checkSymbolVisibility(cand_idx, caller_scope);
        }
        return .not_found;
    }

    /// Verifies whether `sym_idx` is visible from `caller_scope` under `ADR-30D`, unwrapping `use_alias_sym` chains.
    pub fn checkSymbolVisibility(
        self: *const SymbolTable,
        sym_idx: SymbolIndex,
        caller_scope: ScopeId,
    ) LookupResult {
        const sym = self.getSymbol(sym_idx);
        const resolved_idx = if (sym.kind == .use_alias_sym and !sym.target_symbol.isNone())
            self.unwrapAliasSymbolIdx(sym_idx)
        else
            sym_idx;

        switch (sym.kind) {
            .type_param_sym,
            .const_param_sym,
            .param_sym,
            .local_let_sym,
            .local_var_sym,
            => return .{ .found = resolved_idx },
            else => {},
        }
        if (sym.flags.is_builtin) {
            if (sym.visibility == .pub_pkg) {
                const caller_pkg_id: PackageId = if (!caller_scope.isNone() and
                    caller_scope.asInt() < self.scope_arena.countScopes())
                    self.scope_arena.getScope(caller_scope).pkg_id
                else
                    .std_core;
                if (caller_pkg_id != .std_core) {
                    return .{ .private_error = resolved_idx };
                }
            }
            return .{ .found = resolved_idx };
        }
        const alias_ctx = self.resolveSymbolDefiningContext(sym);
        const has_caller_rec = !caller_scope.isNone() and caller_scope.asInt() < self.scope_arena.countScopes();
        const caller_pkg_id: PackageId = if (has_caller_rec)
            self.scope_arena.getScope(caller_scope).pkg_id
        else
            alias_ctx.pkg_id;
        const caller_fid: FileId = if (has_caller_rec)
            self.scope_arena.getScope(caller_scope).file_id
        else
            .none;
        const is_alias_visible = self.isVisibilityAllowedForFile(
            sym.visibility,
            alias_ctx.file_id,
            alias_ctx.mod_scope,
            alias_ctx.pkg_id,
            caller_fid,
            caller_scope,
            caller_pkg_id,
        );
        if (!is_alias_visible) {
            return .{ .private_error = if (sym.kind == .use_alias_sym) sym_idx else resolved_idx };
        }
        if (resolved_idx != sym_idx) {
            const target_sym = self.getSymbol(resolved_idx);
            if (!target_sym.flags.is_builtin and @backingInt(sym.visibility) > @backingInt(target_sym.visibility)) {
                const target_ctx = self.resolveSymbolDefiningContext(target_sym);
                if (!self.isVisibilityAllowedForFile(
                    target_sym.visibility,
                    target_ctx.file_id,
                    target_ctx.mod_scope,
                    target_ctx.pkg_id,
                    caller_fid,
                    caller_scope,
                    caller_pkg_id,
                )) {
                    return .{ .private_error = resolved_idx };
                }
            }
        }
        return .{ .found = resolved_idx };
    }

    /// Returns `true` when `sym_idx` is exported at an effective external `pub` boundary (all enclosing nominals/traits/modules `pub`).
    pub fn isEffectivePubBoundary(self: *const SymbolTable, sym_idx: SymbolIndex) bool {
        if (sym_idx.isNone() or sym_idx.asInt() >= self.symbols.items.len) return false;
        const sym = self.getSymbol(sym_idx);
        if (sym.visibility != .public) return false;
        var cur_scope = sym.scope_id;
        var steps: usize = 0;
        while (!cur_scope.isNone() and cur_scope.asInt() < self.scope_arena.countScopes() and steps <= MAX_SCOPE_DEPTH) : (steps += 1) {
            const scope_rec = self.scope_arena.getScope(cur_scope);
            if (scope_rec.kind == .nominal_type_scope or
                (scope_rec.kind == .module_scope and !scope_rec.owner_symbol.isNone()) or
                scope_rec.kind == .trait_scope)
            {
                if (self.resolveScopeOwnerSymbol(cur_scope)) |owner_idx| {
                    const owner_sym = self.getSymbol(owner_idx);
                    if ((owner_sym.kind == .struct_sym or owner_sym.kind == .enum_sym or
                        owner_sym.kind == .union_sym or owner_sym.kind == .bit_field_sym or
                        owner_sym.kind == .module_sym or owner_sym.kind == .trait_sym) and
                        owner_sym.visibility != .public)
                    {
                        return false;
                    }
                }
            }
            cur_scope = scope_rec.parent;
        }
        return true;
    }

    /// Finds the closest visible candidate identifier to `query_text` using bounded Damerau-Levenshtein distance.
    pub fn suggestClosestSymbol(
        self: *const SymbolTable,
        start_scope: ScopeId,
        query_text: []const u8,
        mask: NamespaceMask,
    ) ?[]const u8 {
        if (query_text.len < 2 or query_text.len > MAX_EDIT_DISTANCE_LEN) return null;
        if (mask.is_type) {
            if (std.mem.eql(u8, query_text, "Numeric")) {
                return "Number";
            }
            if (lookupForeignScalarHint(query_text)) |scalar_hint| {
                return scalar_hint;
            }
        }
        const max_allowed_dist: u16 = if (query_text.len <= 4) 1 else if (query_text.len <= 8) 2 else 3;

        var best_candidate: ?[]const u8 = null;
        var best_distance: u16 = max_allowed_dist + 1;

        var cursor = start_scope;
        var steps: usize = 0;
        while (!cursor.isNone() and cursor.asInt() < self.scope_arena.countScopes() and steps <= MAX_SCOPE_DEPTH) : (steps += 1) {
            for (self.getScopeMembers(cursor)) |sym_idx| {
                const sym = self.getSymbol(sym_idx);
                if (!mask.contains(sym.namespace)) continue;
                if (sym.name_text.len == 0 or sym.name_text.len > MAX_EDIT_DISTANCE_LEN) continue;
                if (std.mem.startsWith(u8, sym.name_text, "_")) continue;
                if (sym.flags.is_builtin and sym.flags.is_attribute_schema) continue;

                // Skip candidates whose length difference alone exceeds `max_allowed_dist`:
                const len_diff = if (query_text.len > sym.name_text.len)
                    query_text.len - sym.name_text.len
                else
                    sym.name_text.len - query_text.len;
                if (len_diff > max_allowed_dist) continue;

                const dist = computeEditDistance(query_text, sym.name_text);
                if (dist > 0 and dist <= max_allowed_dist) {
                    if (dist < best_distance or
                        (dist == best_distance and best_candidate != null and
                            std.mem.order(u8, sym.name_text, best_candidate.?) == .lt))
                    {
                        best_distance = dist;
                        best_candidate = sym.name_text;
                    }
                }
            }
            cursor = self.scope_arena.getScope(cursor).parent;
        }
        return best_candidate;
    }

    /// Finds the closest member/field/variant in `target_scope` for `query_text`.
    pub fn suggestClosestInScope(
        self: *const SymbolTable,
        target_scope: ScopeId,
        query_text: []const u8,
        mask: NamespaceMask,
    ) ?[]const u8 {
        if (target_scope.isNone() or query_text.len < 2 or query_text.len > MAX_EDIT_DISTANCE_LEN) return null;
        const max_allowed_dist: u16 = if (query_text.len <= 4) 1 else if (query_text.len <= 8) 2 else 3;

        var best_candidate: ?[]const u8 = null;
        var best_distance: u16 = max_allowed_dist + 1;

        for (self.getScopeMembers(target_scope)) |sym_idx| {
            const sym = self.getSymbol(sym_idx);
            if (!mask.contains(sym.namespace)) continue;
            if (sym.name_text.len == 0 or sym.name_text.len > MAX_EDIT_DISTANCE_LEN) continue;
            const dist = computeEditDistance(query_text, sym.name_text);
            if (dist > 0 and dist <= max_allowed_dist) {
                if (dist < best_distance or
                    (dist == best_distance and best_candidate != null and
                        std.mem.order(u8, sym.name_text, best_candidate.?) == .lt))
                {
                    best_distance = dist;
                    best_candidate = sym.name_text;
                }
            }
        }
        return best_candidate;
    }

    /// Emits `W0103` (`confusable-ident`) and `W0402` (`w0402_unused_binding`) for local/parameter bindings in `scope_id`.
    pub fn checkUnusedBindingsInScope(
        self: *const SymbolTable,
        scope_id: ScopeId,
        interner: *StringInterner,
        diagnostic_sink: *DiagnosticSink,
    ) !void {
        return self.checkUnusedBindingsInScopeWithFn(scope_id, .none, interner, diagnostic_sink);
    }

    /// Emits `W0103` and `W0402` for local/parameter bindings in `scope_id` with an optional `enclosing_fn_hint`.
    pub fn checkUnusedBindingsInScopeWithFn(
        self: *const SymbolTable,
        scope_id: ScopeId,
        enclosing_fn_hint: SymbolIndex,
        interner: *StringInterner,
        diagnostic_sink: *DiagnosticSink,
    ) !void {
        const members = self.getScopeMembers(scope_id);
        if (members.len == 0) return;

        // [1] Zero-ASCII-cost local/parameter `W0103` (`confusable-ident`) check:
        if (self.hasNonAsciiSymbolInLexicalChain(scope_id)) {
            for (members) |sym_idx| {
                const sym = self.getSymbol(sym_idx);
                if (sym.kind != .local_let_sym and sym.kind != .local_var_sym and sym.kind != .param_sym) continue;
                if (sym.flags.is_builtin or sym.decl_span.file_id.isNone()) continue;
                try emitConfusableWarningForSymbol(self, sym_idx, self.active_lint_settings, diagnostic_sink);
            }
        }

        // [2] `W0402` (`unused-binding`) check:
        var enclosing_fn_sym_idx: SymbolIndex = .none;
        if (!scope_id.isNone() and scope_id.asInt() < self.scope_arena.countScopes()) {
            const sc_rec = self.scope_arena.getScope(scope_id);
            if (sc_rec.kind == .fn_scope) {
                if (!enclosing_fn_hint.isNone()) {
                    enclosing_fn_sym_idx = enclosing_fn_hint;
                } else if (self.resolveScopeOwnerSymbol(scope_id)) |fn_idx| {
                    enclosing_fn_sym_idx = fn_idx;
                }
            }
        }

        for (members) |sym_idx| {
            const sym = self.getSymbol(sym_idx);
            if (sym.kind != .local_let_sym and sym.kind != .local_var_sym and sym.kind != .param_sym) {
                continue;
            }
            if (sym.flags.is_used or sym.flags.is_builtin) continue;
            if (sym.name_text.len == 0 or
                std.mem.startsWith(u8, sym.name_text, "_") or
                std.mem.eql(u8, sym.name_text, "self"))
            {
                continue;
            }
            if (sym.decl_span.file_id.isNone()) continue;
            if (sym.kind == .param_sym and !enclosing_fn_sym_idx.isNone() and
                self.impl_method_trait.contains(enclosing_fn_sym_idx.asInt()))
            {
                continue;
            }

            var edit_start: u32 = sym.decl_span.start_byte;
            const replacement_text = if (sym.flags.is_shorthand_field_pat) blk_shorthand: {
                if (sym.flags.shorthand_field_mod != 0 and
                    sym.decl_span.start_byte >= sym.flags.shorthand_lead_bytes)
                {
                    edit_start = sym.decl_span.start_byte - sym.flags.shorthand_lead_bytes;
                }
                const mod_prefix: []const u8 = switch (sym.flags.shorthand_field_mod) {
                    1 => "var ",
                    2 => "&",
                    3 => "&mut ",
                    else => "",
                };
                break :blk_shorthand try std.fmt.allocPrint(
                    diagnostic_sink.arena.asAllocator(),
                    "{s}: {s}_{s}",
                    .{ sym.name_text, mod_prefix, sym.name_text },
                );
            } else try std.fmt.allocPrint(
                diagnostic_sink.arena.asAllocator(),
                "_{s}",
                .{sym.name_text},
            );
            const replacement_id = try interner.intern(replacement_text);
            const edit = [1]TextEdit{.{
                .file_id = sym.decl_span.file_id,
                .start_byte = edit_start,
                .end_byte = sym.decl_span.end_byte,
                .replacement_id = replacement_id,
            }};
            const fix = [1]SuggestedFix{.{
                .message = "prefix the unused binding with `_` to silence this warning",
                .applicability = .maybe_incorrect,
                .priority = .lint_idiom,
                .edits = &edit,
            }};
            const label_msg = try std.fmt.allocPrint(
                diagnostic_sink.arena.asAllocator(),
                "unused binding `{s}` is never read",
                .{sym.name_text},
            );
            const labels = [1]LabeledSpan{.{
                .span = sym.decl_span,
                .label = label_msg,
                .style = .primary,
            }};
            const main_msg = try std.fmt.allocPrint(
                diagnostic_sink.arena.asAllocator(),
                "unused variable or parameter `{s}`",
                .{sym.name_text},
            );
            const notes = [1][]const u8{
                "help: prefix intentional unused bindings with an underscore (`_name`)",
            };
            try diagnostic_sink.emit(.{
                .code = .w0402_unused_binding,
                .severity = .warning,
                .primary_span = sym.decl_span,
                .message = main_msg,
                .labels = &labels,
                .notes = &notes,
                .suggestions = &fix,
            });
        }
    }
    /// Returns `true` in $O(1)$ per scope when any symbol in `start_scope`'s non-prelude lexical chain is non-ASCII.
    pub fn hasNonAsciiSymbolInLexicalChain(self: *const SymbolTable, start_scope: ScopeId) bool {
        var cur = start_scope;
        var steps: usize = 0;
        while (!cur.isNone() and cur != self.prelude_scope and
            cur.asInt() < self.scope_arena.countScopes() and steps <= MAX_SCOPE_DEPTH) : (steps += 1)
        {
            for (self.getScopeMembers(cur)) |mem_idx| {
                if (hasNonAsciiByte(self.getSymbol(mem_idx).name_text)) {
                    return true;
                }
            }
            cur = self.scope_arena.getScope(cur).parent;
        }
        return false;
    }
};

/// Maps unambiguous `PascalCase` foreign scalar type spellings (`U32`, `UInt32`, `Bool`, `Str`, `Void`, …) to CoreX primitives.
pub fn lookupUnambiguousForeignScalar(name: []const u8) ?[]const u8 {
    return UNAMBIGUOUS_FOREIGN_SCALAR_MAP.get(name);
}

/// Maps foreign scalar type spellings (including width-ambiguous `int`, `uint`, `float`, `double`, `string`) to CoreX hints.
pub fn lookupForeignScalarHint(name: []const u8) ?[]const u8 {
    return UNAMBIGUOUS_FOREIGN_SCALAR_MAP.get(name) orelse LOWERCASE_FOREIGN_SCALAR_HINT_MAP.get(name);
}

/// Optional syntax/body context supplied to `checkUnusedBindingsInScopeExt` for `W0405` (`unused-mut-binding`).
pub const UnusedMutScopeContext = struct {
    /// Full UTF-8 source buffer of the checked file.
    source: []const u8,
    /// Token/trivia buffer of the checked file.
    token_buffer: *const TokenBuffer,
    /// Lossless CST arena of the checked file.
    cst_arena: *const LosslessCstArena,
    /// `true` if the enclosing body emitted type errors (suppressing `W0405` noise on poisoned bodies).
    has_body_errors: bool = false,
    /// Set of `SymbolIndex.asInt()` handles bound by statement-level `var pat = …;` declarations (checked per statement).
    stmt_var_syms: ?*const std.AutoHashMapUnmanaged(u32, void) = null,
    /// Enclosing function or method `SymbolIndex` being body-checked (`.none` outside function scopes).
    enclosing_fn_sym: SymbolIndex = .none,
};

/// Finds the removable `var ` byte range `[start_byte, end_byte)` on a `param_sym` or pattern-level `var` binding.
fn findRemovableVarPrefixInParamOrPatCst(
    sym: SymbolRecord,
    ctx: UnusedMutScopeContext,
) ?struct { start_byte: u32, end_byte: u32 } {
    if (sym.flags.is_shorthand_field_pat and sym.flags.shorthand_field_mod == 1 and
        sym.flags.shorthand_lead_bytes > 0 and sym.decl_span.start_byte >= sym.flags.shorthand_lead_bytes)
    {
        const start_b = sym.decl_span.start_byte - sym.flags.shorthand_lead_bytes;
        const end_b = sym.decl_span.start_byte;
        if (!hasCommentInSourceRange(ctx.source, start_b, end_b)) {
            return .{ .start_byte = start_b, .end_byte = end_b };
        }
        return null;
    }

    if (sym.cst_node.isNone() or sym.cst_node.asInt() >= ctx.cst_arena.countNodes()) return null;
    const start_idx: usize = sym.cst_node.asInt();
    const root_rec = ctx.cst_arena.getNode(sym.cst_node);
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, root_rec.subtree_size), 1),
        ctx.cst_arena.countNodes(),
    );
    const tok_count = ctx.token_buffer.countTokens();

    var var_tok: TokenIndex = .none;
    var next_tok: TokenIndex = .none;
    var cur = start_idx + 1;
    while (cur < end_idx) : (cur += 1) {
        const sub = ctx.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cur)));
        if (sub.kind == .attribute) {
            if (sub.subtree_size > 1) cur += @as(usize, sub.subtree_size) - 1;
            continue;
        }
        if (sub.subtree_size > 1 or sub.flags.is_missing_or_injected or
            sub.token.isNone() or sub.token.asInt() >= tok_count)
        {
            continue;
        }
        const tok_rec = ctx.token_buffer.getToken(sub.token);
        if (tok_rec.flags.is_synthesized) continue;
        if (var_tok.isNone()) {
            if (sym.kind == .param_sym and tok_rec.kind == .colon) break;
            if (sym.kind != .param_sym and tok_rec.byte_offset >= sym.decl_span.start_byte) break;
            if (tok_rec.kind == .kw_var) {
                var_tok = sub.token;
            }
        } else {
            next_tok = sub.token;
            break;
        }
    }
    if (var_tok.isNone()) return null;
    const var_rec = ctx.token_buffer.getToken(var_tok);
    const start_b = var_rec.byte_offset;
    const end_b = if (!next_tok.isNone())
        ctx.token_buffer.getToken(next_tok).byte_offset
    else
        var_rec.byte_offset +| var_rec.byte_len;
    if (end_b <= start_b or hasCommentInSourceRange(ctx.source, start_b, end_b)) return null;
    return .{ .start_byte = start_b, .end_byte = end_b };
}

/// Emits `W0402` (`w0402_unused_binding`) for any unreferenced local bindings/parameters in `scope_id`.
pub fn checkUnusedBindingsInScope(
    sym_table: *const SymbolTable,
    scope_id: ScopeId,
    interner: *StringInterner,
    diagnostic_sink: ?*DiagnosticSink,
) !void {
    return checkUnusedBindingsInScopeExt(sym_table, scope_id, interner, diagnostic_sink, null);
}

/// Emits `W0103`, `W0402`, and parameter/pattern-level `W0405` (`unused-mut-binding`) for bindings in `scope_id`.
pub fn checkUnusedBindingsInScopeExt(
    sym_table: *const SymbolTable,
    scope_id: ScopeId,
    interner: *StringInterner,
    diagnostic_sink: ?*DiagnosticSink,
    mut_ctx_opt: ?UnusedMutScopeContext,
) !void {
    const sink = diagnostic_sink orelse return;
    const fn_hint: SymbolIndex = if (mut_ctx_opt) |mc| mc.enclosing_fn_sym else .none;
    try sym_table.checkUnusedBindingsInScopeWithFn(scope_id, fn_hint, interner, sink);
    const mut_ctx = mut_ctx_opt orelse return;
    if (mut_ctx.has_body_errors) return;

    const members = sym_table.getScopeMembers(scope_id);
    if (members.len == 0) return;

    var enclosing_fn_sym_idx: SymbolIndex = .none;
    if (!scope_id.isNone() and scope_id.asInt() < sym_table.scope_arena.countScopes()) {
        const sc_rec = sym_table.scope_arena.getScope(scope_id);
        if (sc_rec.kind == .fn_scope) {
            if (!fn_hint.isNone()) {
                enclosing_fn_sym_idx = fn_hint;
            } else if (sym_table.resolveScopeOwnerSymbol(scope_id)) |fn_idx| {
                enclosing_fn_sym_idx = fn_idx;
            }
        }
    }
    if (!enclosing_fn_sym_idx.isNone()) {
        const fn_sym = sym_table.getSymbol(enclosing_fn_sym_idx);
        if (fn_sym.flags.is_prototype_only or fn_sym.flags.is_extern) return;
    }

    const arena_alloc = sink.arena.asAllocator();
    for (members) |sym_idx| {
        const sym = sym_table.getSymbol(sym_idx).*;
        if (sym.kind != .param_sym and sym.kind != .local_var_sym) continue;
        if (!sym.flags.is_mut or sym.flags.is_mutated or sym.flags.is_builtin) continue;
        if (sym.decl_span.file_id.isNone()) continue;
        if (mut_ctx.stmt_var_syms) |stmt_map| {
            if (stmt_map.contains(sym_idx.asInt())) continue;
        }

        const rem_opt = findRemovableVarPrefixInParamOrPatCst(sym, mut_ctx) orelse continue;
        const empty_id = try interner.intern("");
        const edits = try arena_alloc.alloc(TextEdit, 1);
        edits[0] = .{
            .file_id = sym.decl_span.file_id,
            .start_byte = rem_opt.start_byte,
            .end_byte = rem_opt.end_byte,
            .replacement_id = empty_id,
        };
        const fixes = try arena_alloc.alloc(SuggestedFix, 1);
        fixes[0] = .{
            .message = "remove unnecessary `var` mutability modifier",
            .applicability = .machine_applicable,
            .priority = .lint_idiom,
            .edits = edits,
        };
        const labels = try arena_alloc.alloc(LabeledSpan, 1);
        labels[0] = .{
            .span = sym.decl_span,
            .label = try std.fmt.allocPrint(arena_alloc, "binding `{s}` is never mutated", .{sym.name_text}),
            .style = .primary,
        };
        const kind_label: []const u8 = if (sym.kind == .param_sym) "parameter" else "binding";
        try sink.emit(.{
            .code = .w0405_unused_mut_binding,
            .severity = .warning,
            .primary_span = sym.decl_span,
            .message = try std.fmt.allocPrint(
                arena_alloc,
                "{s} `{s}` is declared `var` but never mutated",
                .{ kind_label, sym.name_text },
            ),
            .labels = labels,
            .suggestions = fixes,
        });
    }
}

/// Emits `E0408` (`e0408_duplicate_definition`) with primary and secondary labels.
pub fn emitDuplicateDefinitionDiagnostic(
    sink: *DiagnosticSink,
    name_text: []const u8,
    dup_span: Span,
    first_span: Span,
    is_missing_overload_attr: bool,
) !void {
    const arena_alloc = sink.arena.asAllocator();
    const main_msg = try std.fmt.allocPrint(
        arena_alloc,
        "duplicate definition of `{s}` in the same scope",
        .{name_text},
    );
    const primary_label = try std.fmt.allocPrint(
        arena_alloc,
        "`{s}` redefined here",
        .{name_text},
    );
    const secondary_label = try std.fmt.allocPrint(
        arena_alloc,
        "previous definition of `{s}` was here",
        .{name_text},
    );

    if (!first_span.file_id.isNone()) {
        const labels = [2]LabeledSpan{
            .{ .span = dup_span, .label = primary_label, .style = .primary },
            .{ .span = first_span, .label = secondary_label, .style = .secondary },
        };
        const help_note = if (is_missing_overload_attr)
            "help: annotate all overloaded functions in an overload family with `@overload`"
        else
            "help: rename one of the declarations so each symbol in the scope is unique";
        const notes = [1][]const u8{help_note};
        _ = try sink.emit(.{
            .code = .e0408_duplicate_definition,
            .severity = .err,
            .primary_span = dup_span,
            .message = main_msg,
            .labels = &labels,
            .notes = &notes,
        });
    } else {
        const labels = [1]LabeledSpan{
            .{ .span = dup_span, .label = primary_label, .style = .primary },
        };
        _ = try sink.emit(.{
            .code = .e0408_duplicate_definition,
            .severity = .err,
            .primary_span = dup_span,
            .message = main_msg,
            .labels = &labels,
        });
    }
}

/// Emits `E0403` (`e0403_unresolved_symbol`) with an optional Levenshtein "did you mean?" hint.
pub fn emitUnresolvedSymbolDiagnostic(
    sink: *DiagnosticSink,
    interner: *StringInterner,
    name_text: []const u8,
    use_span: Span,
    suggestion_opt: ?[]const u8,
) !void {
    const arena_alloc = sink.arena.asAllocator();
    const is_retired_numeric = std.mem.eql(u8, name_text, "Numeric");
    const is_retired_eq = std.mem.eql(u8, name_text, "Eq");
    const is_retired_ord = std.mem.eql(u8, name_text, "Ord");
    const effective_suggestion: ?[]const u8 = if (is_retired_numeric)
        (suggestion_opt orelse "Number")
    else if (is_retired_eq)
        "Equatable"
    else if (is_retired_ord)
        "Comparable"
    else
        suggestion_opt;

    const main_msg = if (is_retired_numeric)
        "the `Numeric` type group was retired in favor of `Number` (or `Integer` / `Float`)"
    else if (is_retired_eq)
        "the `Eq` alias was retired in favor of canonical `Equatable`"
    else if (is_retired_ord)
        "the `Ord` alias was retired in favor of canonical `Comparable`"
    else
        try std.fmt.allocPrint(
            arena_alloc,
            "unresolved symbol `{s}` in this scope",
            .{name_text},
        );
    const primary_label = if (is_retired_numeric)
        "retired type group `Numeric`; did you mean `Number`?"
    else if (is_retired_eq)
        "retired alias `Eq`; write `Equatable` instead"
    else if (is_retired_ord)
        "retired alias `Ord`; write `Comparable` instead"
    else if (effective_suggestion) |sug|
        try std.fmt.allocPrint(arena_alloc, "not found in this scope; did you mean `{s}`?", .{sug})
    else
        try std.fmt.allocPrint(arena_alloc, "cannot find `{s}` in this scope", .{name_text});

    const labels = [1]LabeledSpan{
        .{ .span = use_span, .label = primary_label, .style = .primary },
    };

    if (effective_suggestion) |sug| {
        const rep_id = try interner.intern(sug);
        const edit = [1]TextEdit{.{
            .file_id = use_span.file_id,
            .start_byte = use_span.start_byte,
            .end_byte = use_span.end_byte,
            .replacement_id = rep_id,
        }};
        const fix_msg = try std.fmt.allocPrint(arena_alloc, "replace with `{s}`", .{sug});
        const is_unambiguous_scalar = if (lookupUnambiguousForeignScalar(name_text)) |prim_name|
            std.mem.eql(u8, sug, prim_name)
        else
            (is_retired_eq or is_retired_ord);
        const is_any_scalar_hint = if (lookupForeignScalarHint(name_text)) |hint_name|
            std.mem.eql(u8, sug, hint_name)
        else
            false;
        const fix = [1]SuggestedFix{.{
            .message = fix_msg,
            .applicability = if (is_unambiguous_scalar) .machine_applicable else .maybe_incorrect,
            .priority = .type_migration,
            .edits = &edit,
        }};
        if (is_retired_numeric) {
            const notes = [1][]const u8{
                "help: constrain generic numeric code with `Number`, `Integer`, `Signed`, `Unsigned`, or `Float`",
            };
            _ = try sink.emit(.{
                .code = .e0403_unresolved_symbol,
                .severity = .err,
                .primary_span = use_span,
                .message = main_msg,
                .labels = &labels,
                .notes = &notes,
                .suggestions = &fix,
            });
        } else if (is_any_scalar_hint) {
            const notes = [1][]const u8{
                "help: CoreX built-in scalar types use concise lowercase names (`i32`, `u64`, `usize`, `f64`, `bool`, `str`, `unit`)",
            };
            _ = try sink.emit(.{
                .code = .e0403_unresolved_symbol,
                .severity = .err,
                .primary_span = use_span,
                .message = main_msg,
                .labels = &labels,
                .notes = &notes,
                .suggestions = &fix,
            });
        } else {
            _ = try sink.emit(.{
                .code = .e0403_unresolved_symbol,
                .severity = .err,
                .primary_span = use_span,
                .message = main_msg,
                .labels = &labels,
                .suggestions = &fix,
            });
        }
    } else {
        _ = try sink.emit(.{
            .code = .e0403_unresolved_symbol,
            .severity = .err,
            .primary_span = use_span,
            .message = main_msg,
            .labels = &labels,
        });
    }
}

/// Emits `E0409` (private) or `E0433` (`pub(super)` / `pub(pkg)`) pointing to the access site and declaration.
pub fn emitPrivateAccessDiagnostic(
    sink: *DiagnosticSink,
    sym: *const SymbolRecord,
    access_span: Span,
) !void {
    const arena_alloc = sink.arena.asAllocator();
    const diag_code: diagnostic.DiagnosticCode = switch (sym.visibility) {
        .private => .e0409_private_symbol_access,
        .pub_super, .pub_pkg, .public => .e0433_inaccessible_field_or_visibility,
    };
    const main_msg = switch (sym.visibility) {
        .private => try std.fmt.allocPrint(
            arena_alloc,
            "symbol `{s}` is private and cannot be accessed outside its defining module",
            .{sym.name_text},
        ),
        .pub_super => try std.fmt.allocPrint(
            arena_alloc,
            "symbol `{s}` is `pub(super)` and cannot be accessed outside its parent module hierarchy",
            .{sym.name_text},
        ),
        .pub_pkg => try std.fmt.allocPrint(
            arena_alloc,
            "symbol `{s}` is `pub(pkg)` and cannot be accessed outside its defining package",
            .{sym.name_text},
        ),
        .public => try std.fmt.allocPrint(
            arena_alloc,
            "symbol `{s}` is inaccessible from this scope",
            .{sym.name_text},
        ),
    };
    const primary_label = switch (sym.visibility) {
        .private => try std.fmt.allocPrint(arena_alloc, "`{s}` is private here", .{sym.name_text}),
        .pub_super => try std.fmt.allocPrint(arena_alloc, "`{s}` is `pub(super)` here", .{sym.name_text}),
        .pub_pkg => try std.fmt.allocPrint(arena_alloc, "`{s}` is `pub(pkg)` here", .{sym.name_text}),
        .public => try std.fmt.allocPrint(arena_alloc, "`{s}` is inaccessible here", .{sym.name_text}),
    };
    const secondary_label = switch (sym.visibility) {
        .private => try std.fmt.allocPrint(arena_alloc, "`{s}` is declared without `pub` here", .{sym.name_text}),
        .pub_super => try std.fmt.allocPrint(arena_alloc, "`{s}` is declared `pub(super)` here", .{sym.name_text}),
        .pub_pkg => try std.fmt.allocPrint(arena_alloc, "`{s}` is declared `pub(pkg)` here", .{sym.name_text}),
        .public => try std.fmt.allocPrint(arena_alloc, "`{s}` is declared here", .{sym.name_text}),
    };
    const help_note = switch (sym.visibility) {
        .private => "help: mark the declaration with `pub`, `pub(pkg)`, or `pub(super)` to widen its visibility",
        .pub_super => "help: widen visibility to `pub(pkg)` or `pub` to export across broader module boundaries",
        .pub_pkg, .public => "help: mark the declaration with `pub` to export it across package boundaries",
    };

    if (!sym.decl_span.file_id.isNone()) {
        const labels = [2]LabeledSpan{
            .{ .span = access_span, .label = primary_label, .style = .primary },
            .{ .span = sym.decl_span, .label = secondary_label, .style = .secondary },
        };
        const notes = [1][]const u8{help_note};
        _ = try sink.emit(.{
            .code = diag_code,
            .severity = .err,
            .primary_span = access_span,
            .message = main_msg,
            .labels = &labels,
            .notes = &notes,
        });
    } else {
        const labels = [1]LabeledSpan{
            .{ .span = access_span, .label = primary_label, .style = .primary },
        };
        _ = try sink.emit(.{
            .code = diag_code,
            .severity = .err,
            .primary_span = access_span,
            .message = main_msg,
            .labels = &labels,
        });
    }
}

/// Emits `E0433` (`e0433_inaccessible_field_or_visibility`) for inaccessible struct field construction or spread (`ADR-22E`).
pub fn emitFieldVisibilityDiagnostic(
    sink: *DiagnosticSink,
    sym: *const SymbolRecord,
    access_span: Span,
) !void {
    const arena_alloc = sink.arena.asAllocator();
    const vis_kw = sym.visibility.asKeywordSlice();
    const main_msg = try std.fmt.allocPrint(
        arena_alloc,
        "field `{s}` is `{s}` and cannot be initialized or accessed from this scope",
        .{ sym.name_text, vis_kw },
    );
    const primary_label = try std.fmt.allocPrint(
        arena_alloc,
        "inaccessible `{s}` field `{s}`",
        .{ vis_kw, sym.name_text },
    );
    if (!sym.decl_span.file_id.isNone()) {
        const secondary_label = try std.fmt.allocPrint(
            arena_alloc,
            "field `{s}` declared `{s}` here",
            .{ sym.name_text, vis_kw },
        );
        const labels = [2]LabeledSpan{
            .{ .span = access_span, .label = primary_label, .style = .primary },
            .{ .span = sym.decl_span, .label = secondary_label, .style = .secondary },
        };
        const notes = [1][]const u8{
            "help: construct this type through a `@constructor` / `init` function or widen the field visibility",
        };
        _ = try sink.emit(.{
            .code = .e0433_inaccessible_field_or_visibility,
            .severity = .err,
            .primary_span = access_span,
            .message = main_msg,
            .labels = &labels,
            .notes = &notes,
        });
    } else {
        const labels = [1]LabeledSpan{
            .{ .span = access_span, .label = primary_label, .style = .primary },
        };
        _ = try sink.emit(.{
            .code = .e0433_inaccessible_field_or_visibility,
            .severity = .err,
            .primary_span = access_span,
            .message = main_msg,
            .labels = &labels,
        });
    }
}

/// Emits `E0433` (`e0433_inaccessible_field_or_visibility`) when a `use` re-export escalates visibility (`ADR-22E`).
fn emitUseVisibilityEscalationDiagnostic(
    sink: *DiagnosticSink,
    sym: *const SymbolRecord,
    requested_vis: Visibility,
    allowed_vis: Visibility,
    reexport_span: Span,
) !void {
    const arena_alloc = sink.arena.asAllocator();
    const req_kw = requested_vis.asKeywordSlice();
    const allowed_kw = allowed_vis.asKeywordSlice();
    const main_msg = try std.fmt.allocPrint(
        arena_alloc,
        "cannot re-export `{s}` item `{s}` with wider visibility `{s}`",
        .{ allowed_kw, sym.name_text, req_kw },
    );
    const primary_label = try std.fmt.allocPrint(
        arena_alloc,
        "`{s} use` escalates visibility beyond `{s}`",
        .{ req_kw, allowed_kw },
    );
    if (!sym.decl_span.file_id.isNone()) {
        const secondary_label = try std.fmt.allocPrint(
            arena_alloc,
            "`{s}` declared `{s}` here",
            .{ sym.name_text, allowed_kw },
        );
        const labels = [2]LabeledSpan{
            .{ .span = reexport_span, .label = primary_label, .style = .primary },
            .{ .span = sym.decl_span, .label = secondary_label, .style = .secondary },
        };
        _ = try sink.emit(.{
            .code = .e0433_inaccessible_field_or_visibility,
            .severity = .err,
            .primary_span = reexport_span,
            .message = main_msg,
            .labels = &labels,
        });
    } else {
        const labels = [1]LabeledSpan{
            .{ .span = reexport_span, .label = primary_label, .style = .primary },
        };
        _ = try sink.emit(.{
            .code = .e0433_inaccessible_field_or_visibility,
            .severity = .err,
            .primary_span = reexport_span,
            .message = main_msg,
            .labels = &labels,
        });
    }
}

/// Emits `E0218` (`e0218_direct_core_import_forbidden`) with a machine-applicable `"cx"` replacement fix.
pub fn emitDirectCoreImportDiagnostic(
    sink: *DiagnosticSink,
    interner: *StringInterner,
    core_span: Span,
) !void {
    const cx_id = try interner.intern("cx");
    const edit = [1]TextEdit{.{
        .file_id = core_span.file_id,
        .start_byte = core_span.start_byte,
        .end_byte = core_span.end_byte,
        .replacement_id = cx_id,
    }};
    const fix = [1]SuggestedFix{.{
        .message = "replace `core` with the unified `cx` standard library root",
        .applicability = .machine_applicable,
        .priority = .syntax_canonicalization,
        .edits = &edit,
    }};
    const labels = [1]LabeledSpan{.{
        .span = core_span,
        .label = "direct `core` root access is reserved for `--internal-core`",
        .style = .primary,
    }};
    const notes = [1][]const u8{
        "help: import standard library and kernel facilities through `cx.*` instead of `core.*`",
    };
    _ = try sink.emit(.{
        .code = .e0218_direct_core_import_forbidden,
        .severity = .err,
        .primary_span = core_span,
        .message = "direct access to internal `core` root is forbidden outside `--internal-core`",
        .labels = &labels,
        .notes = &notes,
        .suggestions = &fix,
    });
}

// --------- Module Item Collection & `use` Resolution ----------

/// Combined item modifier, `@derive`, `@attribute_schema`, and Phase 6/7.6 contract metadata extracted from CST headers.
pub const ItemHeaderMetadata = struct {
    /// Four-tier visibility (`private`, `pub(super)`, `pub(pkg)`, `pub`) extracted from `.visibility_modifier`.
    visibility: Visibility = .private,
    /// Extracted item visibility, modifier, and attribute flags.
    flags: SymbolFlags = .{},
    /// Phase 7.6 `@constructor`, `@builder`, `@builder_item`, `has_repr_int`, and item kind flags (`DR-22`).
    extra_flags: DeclExtraFlags = .{},
    /// Parsed `@derive(Equatable, Comparable, Hash, Debug, Clone, From, Copy)` bitmask.
    derive_mask: DeriveMask = .{},
    /// Parsed `@attribute_schema(targets: …)` target bitmask.
    attr_target_mask: AttrTargetMask = .{},
    /// Phase 6 contract, ownership, secret, zero-pad, and FFI attribute flags (`DR-17`, `DR-20`).
    contract_flags: DeclContractFlags = .{},
    /// Explicit stack frame budget in bytes when `contract_flags.has_max_stack` is `true` (`@max_stack(N)`).
    max_stack_bytes: u32 = 0,
    /// Capability bits explicitly emitted at an `@std_cap_boundary` (`DR-17` §2.3).
    cap_emits_mask: u16 = 0,
    /// Capability bits explicitly cleared/trusted at an `@std_cap_boundary` (`DR-17` §2.3).
    cap_clears_mask: u16 = 0,
    /// Inline decoded section name buffer when `contract_flags.has_link_section` is `true`.
    link_section_buf: [256]u8 = undefined,
    /// Valid byte length inside `link_section_buf`.
    link_section_len: u16 = 0,
    /// Inline decoded external symbol name buffer when `contract_flags.has_link_name` is `true`.
    link_name_buf: [256]u8 = undefined,
    /// Valid byte length inside `link_name_buf`.
    link_name_len: u16 = 0,
    /// Explicit discriminant width in bits on `@repr(…)` items (`0` = default).
    repr_tag_bits: u8 = 0,
    /// Explicit power-of-two alignment encoded as `log2(align) + 1` (`0` = default).
    explicit_align_log2_plus1: u8 = 0,
    /// Token of an explicit integer argument inside `@repr(Int)` (`TokenIndex.none` if absent).
    repr_int_token: TokenIndex = .none,
    /// `true` if `@cfg(…)` appears on this item header (`SE-18`).
    has_cfg_attr: bool = false,
    /// Packed alignment cap (`packed: 1|2|4|8|16`), `@inline` mode, and `@cold`/`@noinline` flags (`DR-24`).
    layout_inline_flags: SymbolLayoutInlineFlags = .{},
    /// Sanitizer/fuzzer instrumentation directives (`@no_fuzz_instrument`, `STD-04`).
    sym_extra_flags: SymbolExtraFlags = .{},
    /// `true` if `@trusted` appears on this item or `extern` block header (`DR-10` §2.3).
    is_trusted: bool = false,
    /// `true` if `@thread_local` appears on this `extern static` item header (`DR-10`).
    is_thread_local: bool = false,
    /// Inline decoded library name buffer when `@link_lib("…")` is present.
    link_lib_buf: [256]u8 = undefined,
    /// Valid byte length inside `link_lib_buf`.
    link_lib_len: u16 = 0,
    /// Inline decoded Wasm import module buffer when `@wasm_import("mod", "name")` is present.
    wasm_import_mod_buf: [256]u8 = undefined,
    /// Valid byte length inside `wasm_import_mod_buf`.
    wasm_import_mod_len: u16 = 0,
    /// Inline decoded Wasm import symbol buffer when `@wasm_import("mod", "name")` is present.
    wasm_import_name_buf: [256]u8 = undefined,
    /// Valid byte length inside `wasm_import_name_buf`.
    wasm_import_name_len: u16 = 0,
    /// Inline decoded Wasm export symbol buffer when `@wasm_export("name")` is present.
    wasm_export_buf: [256]u8 = undefined,
    /// Valid byte length inside `wasm_export_buf`.
    wasm_export_len: u16 = 0,
    /// Scoped `@allow(…)` lint suppression mask extracted from this item header.
    allow_mask: AllowLintMask = .{},
    /// Parsed `@deprecated` / `@fix_inline` metadata extracted from this item header.
    deprecated_meta: DeprecatedMeta = .{},
    /// `true` when `@deprecated` or `@fix_inline` appeared on this item header.
    has_deprecated_meta: bool = false,

    /// Returns the decoded `@link_section` byte slice.
    pub inline fn asLinkSectionSlice(self: *const ItemHeaderMetadata) []const u8 {
        return self.link_section_buf[0..self.link_section_len];
    }

    /// Returns the decoded `@link_name` byte slice.
    pub inline fn asLinkNameSlice(self: *const ItemHeaderMetadata) []const u8 {
        return self.link_name_buf[0..self.link_name_len];
    }

    /// Returns the decoded `@link_lib` byte slice.
    pub inline fn asLinkLibSlice(self: *const ItemHeaderMetadata) []const u8 {
        return self.link_lib_buf[0..self.link_lib_len];
    }

    /// Returns the decoded `@wasm_import` module name byte slice.
    pub inline fn asWasmImportModSlice(self: *const ItemHeaderMetadata) []const u8 {
        return self.wasm_import_mod_buf[0..self.wasm_import_mod_len];
    }

    /// Returns the decoded `@wasm_import` symbol name byte slice.
    pub inline fn asWasmImportNameSlice(self: *const ItemHeaderMetadata) []const u8 {
        return self.wasm_import_name_buf[0..self.wasm_import_name_len];
    }

    /// Returns the decoded `@wasm_export` symbol name byte slice.
    pub inline fn asWasmExportSlice(self: *const ItemHeaderMetadata) []const u8 {
        return self.wasm_export_buf[0..self.wasm_export_len];
    }
};

/// Extracts 4-tier `Visibility` (`pub`, `pub(pkg)`, `pub(super)`) from a `.visibility_modifier` CST node (`ADR-22E`).
pub fn extractVisibilityFromCst(
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    vis_cst: CstNodeIndex,
) Visibility {
    if (vis_cst.isNone() or vis_cst.asInt() >= cst_arena.countNodes()) return .private;
    const root_idx: usize = vis_cst.asInt();
    const root_node = cst_arena.getNode(vis_cst);
    if (root_node.subtree_size <= 1) return .public;
    const end_idx: usize = @min(
        root_idx + @as(usize, root_node.subtree_size),
        cst_arena.countNodes(),
    );
    var cur: usize = root_idx + 1;
    while (cur < end_idx) : (cur += 1) {
        const leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cur)));
        if (leaf.subtree_size > 1 or leaf.token.isNone() or leaf.token.asInt() >= token_buffer.countTokens()) {
            continue;
        }
        const lexeme = extractTokenSlice(source, token_buffer, leaf.token);
        if (std.mem.eql(u8, lexeme, "pkg")) return .pub_pkg;
        if (std.mem.eql(u8, lexeme, "super")) return .pub_super;
    }
    return .public;
}

/// Returns `true` if `section_name` targets a forbidden constructor/destructor/TLS/interpose section (`E0327`).
pub fn isForbiddenExecutableSection(section_name: []const u8) bool {
    const trimmed_full = std.mem.trim(u8, section_name, " \t\r\n");
    if (trimmed_full.len == 0) return false;

    var seg_iter = std.mem.splitScalar(u8, trimmed_full, ',');
    while (seg_iter.next()) |raw_seg| {
        const seg_trimmed = std.mem.trim(u8, raw_seg, " \t\r\n");
        if (seg_trimmed.len == 0) continue;

        var lower_buf: [128]u8 = undefined;
        const copy_len = @min(seg_trimmed.len, lower_buf.len);
        for (seg_trimmed[0..copy_len], 0..) |byte_val, i| {
            lower_buf[i] = std.ascii.toLower(byte_val);
        }
        const seg = lower_buf[0..copy_len];

        if (std.mem.eql(u8, seg, ".init") or
            std.mem.startsWith(u8, seg, ".init.") or
            std.mem.startsWith(u8, seg, ".init_array") or
            std.mem.eql(u8, seg, ".fini") or
            std.mem.startsWith(u8, seg, ".fini.") or
            std.mem.startsWith(u8, seg, ".fini_array") or
            std.mem.startsWith(u8, seg, ".preinit_array") or
            std.mem.startsWith(u8, seg, ".ctors") or
            std.mem.startsWith(u8, seg, ".dtors") or
            std.mem.startsWith(u8, seg, ".crt$xc") or
            std.mem.startsWith(u8, seg, ".crt$xi") or
            std.mem.startsWith(u8, seg, ".crt$xl") or
            std.mem.startsWith(u8, seg, ".crt$xp") or
            std.mem.startsWith(u8, seg, ".crt$xt") or
            std.mem.eql(u8, seg, ".tls") or
            std.mem.startsWith(u8, seg, ".tls.") or
            std.mem.startsWith(u8, seg, ".tls$") or
            std.mem.startsWith(u8, seg, ".iplt") or
            std.mem.startsWith(u8, seg, ".rela.iplt") or
            std.mem.startsWith(u8, seg, ".got") or
            std.mem.startsWith(u8, seg, ".plt") or
            std.mem.eql(u8, seg, "start") or
            std.mem.indexOf(u8, seg, "__la_symbol_ptr") != null or
            std.mem.indexOf(u8, seg, "__nl_symbol_ptr") != null or
            std.mem.startsWith(u8, seg, "__mod_init_func") or
            std.mem.startsWith(u8, seg, "__mod_term_func") or
            std.mem.startsWith(u8, seg, "__interpose") or
            std.mem.startsWith(u8, seg, "__kmod_init") or
            std.mem.startsWith(u8, seg, "__kmod_term") or
            std.mem.startsWith(u8, seg, "__wasm_call_ctors"))
        {
            return true;
        }
    }
    return false;
}

/// Parsed delimiter view of a plain, raw, or byte string literal (`ADR-24B`).
pub const Dr24StringBodyView = struct {
    /// Inner body slice between the opening `"` and closing `"` delimiters.
    raw_inner: []const u8,
    /// `true` for raw `r"…"`, `r#"…"#`, `br"…"`, or `br#"…"#` literals.
    is_raw: bool,
    /// `true` for byte `b"…"`, `br"…"`, or `br#"…"#` literals.
    is_byte: bool,
    /// `true` when `raw_inner` opens immediately with `\n` or `\r\n` (`"<newline> … "` multiline mode).
    is_multiline: bool,
    /// Byte length of the initial opening newline (`1` for `\n`, `2` for `\r\n`, `0` when single-line).
    open_nl_len: u8,
    /// Closing delimiter indentation column `C` in ASCII spaces (`0` when single-line).
    closing_indent: u32,
    /// Slice of multiline content lines excluding the opening newline and closing `\r?\n` + `C` spaces.
    multiline_content: []const u8,
};

/// Extracts the inner body and `ADR-24B` `"<newline> … "` multiline indentation geometry from `lexeme`.
pub fn extractDr24StringBodyView(lexeme: []const u8) ?Dr24StringBodyView {
    var cursor: usize = 0;
    var is_byte = false;
    var is_raw = false;
    if (std.mem.startsWith(u8, lexeme, "br")) {
        is_byte = true;
        is_raw = true;
        cursor = 2;
    } else if (std.mem.startsWith(u8, lexeme, "r")) {
        is_raw = true;
        cursor = 1;
    } else if (std.mem.startsWith(u8, lexeme, "b")) {
        is_byte = true;
        cursor = 1;
    } else if (std.mem.startsWith(u8, lexeme, "f")) {
        cursor = 1;
    }
    var hash_count: usize = 0;
    while (cursor < lexeme.len and lexeme[cursor] == '#') : (cursor += 1) {
        hash_count += 1;
    }
    if (cursor >= lexeme.len or lexeme[cursor] != '"') return null;
    if (lexeme.len < cursor + 2 + hash_count) return null;
    const close_quote_idx = lexeme.len - 1 - hash_count;
    if (lexeme[close_quote_idx] != '"') return null;

    var raw_inner = lexeme[cursor + 1 .. close_quote_idx];
    // Gracefully strip legacy `"""` fences during error recovery if encountered:
    if (hash_count == 0 and raw_inner.len >= 4 and
        std.mem.startsWith(u8, raw_inner, "\"\"") and std.mem.endsWith(u8, raw_inner, "\"\""))
    {
        raw_inner = raw_inner[2 .. raw_inner.len - 2];
    }

    var open_nl_len: u8 = 0;
    if (raw_inner.len >= 1 and raw_inner[0] == '\n') {
        open_nl_len = 1;
    } else if (raw_inner.len >= 2 and raw_inner[0] == '\r' and raw_inner[1] == '\n') {
        open_nl_len = 2;
    }
    if (open_nl_len == 0) {
        return .{
            .raw_inner = raw_inner,
            .is_raw = is_raw,
            .is_byte = is_byte,
            .is_multiline = false,
            .open_nl_len = 0,
            .closing_indent = 0,
            .multiline_content = raw_inner,
        };
    }

    const after_open = raw_inner[open_nl_len..];
    if (std.mem.lastIndexOfScalar(u8, after_open, '\n')) |last_nl| {
        const trailing_slice = after_open[last_nl + 1 ..];
        var all_spaces = true;
        for (trailing_slice) |trail_ch| {
            if (trail_ch != ' ' and trail_ch != '\t') {
                all_spaces = false;
                break;
            }
        }
        if (all_spaces) {
            const content_end = if (last_nl > 0 and after_open[last_nl - 1] == '\r') last_nl - 1 else last_nl;
            return .{
                .raw_inner = raw_inner,
                .is_raw = is_raw,
                .is_byte = is_byte,
                .is_multiline = true,
                .open_nl_len = open_nl_len,
                .closing_indent = @intCast(trailing_slice.len),
                .multiline_content = after_open[0..content_end],
            };
        }
    } else {
        var only_spaces = true;
        for (after_open) |trail_ch| {
            if (trail_ch != ' ' and trail_ch != '\t') {
                only_spaces = false;
                break;
            }
        }
        if (only_spaces) {
            return .{
                .raw_inner = raw_inner,
                .is_raw = is_raw,
                .is_byte = is_byte,
                .is_multiline = true,
                .open_nl_len = open_nl_len,
                .closing_indent = @intCast(after_open.len),
                .multiline_content = "",
            };
        }
    }

    return .{
        .raw_inner = raw_inner,
        .is_raw = is_raw,
        .is_byte = is_byte,
        .is_multiline = true,
        .open_nl_len = open_nl_len,
        .closing_indent = 0,
        .multiline_content = after_open,
    };
}

/// Dedents `multiline_content` by stripping up to `closing_indent` leading `' '` bytes per line and normalizing `\r\n` to `\n`.
pub fn dedentMultilineContentAlloc(
    allocator: std.mem.Allocator,
    multiline_content: []const u8,
    closing_indent: usize,
) ![]u8 {
    if (multiline_content.len == 0) return allocator.alloc(u8, 0);
    var out_buf: std.ArrayList(u8) = .empty;
    errdefer out_buf.deinit(allocator);
    try out_buf.ensureTotalCapacity(allocator, multiline_content.len);

    var line_iter = std.mem.splitScalar(u8, multiline_content, '\n');
    var is_first_line = true;
    while (line_iter.next()) |raw_line| {
        if (!is_first_line) {
            try out_buf.append(allocator, '\n');
        }
        is_first_line = false;
        const clean_line = if (raw_line.len > 0 and raw_line[raw_line.len - 1] == '\r')
            raw_line[0 .. raw_line.len - 1]
        else
            raw_line;
        if (clean_line.len == 0) continue;

        var leading_spaces: usize = 0;
        while (leading_spaces < clean_line.len and leading_spaces < closing_indent and
            clean_line[leading_spaces] == ' ') : (leading_spaces += 1)
        {}
        if (leading_spaces == clean_line.len) continue;
        try out_buf.appendSlice(allocator, clean_line[leading_spaces..]);
    }
    return out_buf.toOwnedSlice(allocator);
}

/// Appends decoded backslash escapes from `segment` into `out_buf` (`{` and `}` remain literal per `ADR-24B`).
fn appendDecodedPlainEscapes(
    allocator: std.mem.Allocator,
    segment: []const u8,
    is_byte: bool,
    out_buf: *std.ArrayList(u8),
) !void {
    var i: usize = 0;
    while (i < segment.len) {
        if (segment[i] != '\\' or i + 1 >= segment.len) {
            try out_buf.append(allocator, segment[i]);
            i += 1;
            continue;
        }
        const esc_ch = segment[i + 1];
        i += 2;
        switch (esc_ch) {
            'n' => try out_buf.append(allocator, '\n'),
            'r' => try out_buf.append(allocator, '\r'),
            't' => try out_buf.append(allocator, '\t'),
            '0' => try out_buf.append(allocator, 0),
            '\\', '"', '\'' => try out_buf.append(allocator, esc_ch),
            'x' => {
                if (i + 2 <= segment.len) {
                    const hi_nib = std.fmt.charToDigit(segment[i], 16) catch null;
                    const lo_nib = std.fmt.charToDigit(segment[i + 1], 16) catch null;
                    if (hi_nib != null and lo_nib != null) {
                        const byte_val: u8 = (@as(u8, hi_nib.?) << 4) | @as(u8, lo_nib.?);
                        if (!is_byte and byte_val >= 0x80) return error.InvalidStringLiteral;
                        try out_buf.append(allocator, byte_val);
                        i += 2;
                        continue;
                    }
                }
                return error.InvalidStringLiteral;
            },
            'u' => {
                if (is_byte) return error.InvalidStringLiteral;
                if (i < segment.len and segment[i] == '{') {
                    if (std.mem.indexOfScalarPos(u8, segment, i + 1, '}')) |close_brace| {
                        const hex_digits = segment[i + 1 .. close_brace];
                        const codepoint = std.fmt.parseInt(u21, hex_digits, 16) catch return error.InvalidStringLiteral;
                        if (!std.unicode.utf8ValidCodepoint(codepoint)) return error.InvalidStringLiteral;
                        var utf8_seq: [4]u8 = undefined;
                        const enc_len = std.unicode.utf8Encode(codepoint, &utf8_seq) catch return error.InvalidStringLiteral;
                        try out_buf.appendSlice(allocator, utf8_seq[0..enc_len]);
                        i = close_brace + 1;
                        continue;
                    }
                }
                return error.InvalidStringLiteral;
            },
            else => try out_buf.append(allocator, esc_ch),
        }
    }
}

/// Decodes any `ADR-24B` plain, raw, or byte string `lexeme` (single-line or `"<newline> … "`), keeping `{` and `}` literal.
pub fn decodeDr24PlainStringAlloc(
    allocator: std.mem.Allocator,
    lexeme: []const u8,
) error{ InvalidStringLiteral, OutOfMemory }![]u8 {
    const view = extractDr24StringBodyView(lexeme) orelse return error.InvalidStringLiteral;
    if (view.is_multiline) {
        const dedented = try dedentMultilineContentAlloc(allocator, view.multiline_content, view.closing_indent);
        if (view.is_raw) {
            if (view.is_byte) {
                for (dedented) |raw_byte| {
                    if (raw_byte >= 0x80) {
                        allocator.free(dedented);
                        return error.InvalidStringLiteral;
                    }
                }
            }
            return dedented;
        }
        defer allocator.free(dedented);
        var out_buf: std.ArrayList(u8) = .empty;
        errdefer out_buf.deinit(allocator);
        try out_buf.ensureTotalCapacity(allocator, dedented.len);
        try appendDecodedPlainEscapes(allocator, dedented, view.is_byte, &out_buf);
        return out_buf.toOwnedSlice(allocator);
    }

    if (view.is_raw) {
        if (view.is_byte) {
            for (view.raw_inner) |raw_byte| {
                if (raw_byte >= 0x80) return error.InvalidStringLiteral;
            }
        }
        return allocator.dupe(u8, view.raw_inner);
    }
    var out_buf: std.ArrayList(u8) = .empty;
    errdefer out_buf.deinit(allocator);
    try out_buf.ensureTotalCapacity(allocator, view.raw_inner.len);
    try appendDecodedPlainEscapes(allocator, view.raw_inner, view.is_byte, &out_buf);
    return out_buf.toOwnedSlice(allocator);
}

/// Strips outer quotes (`"…"`, `b"…"`, `r#"…"#`, or `"<newline> … "`) and decodes backslash escapes into `out_buf`.
fn unquoteAttrStringLexeme(lexeme: []const u8, out_buf: *[256]u8) []const u8 {
    var scratch_buf: [2048]u8 = undefined;
    var fba = std.heap.FixedBufferAllocator.init(&scratch_buf);
    if (decodeDr24PlainStringAlloc(fba.allocator(), lexeme)) |decoded| {
        const copy_len = @min(decoded.len, out_buf.len);
        @memcpy(out_buf[0..copy_len], decoded[0..copy_len]);
        return out_buf[0..copy_len];
    } else |_| {}

    if (extractDr24StringBodyView(lexeme)) |view| {
        if (view.is_raw and !view.is_multiline) return view.raw_inner;
        if (!view.is_multiline and std.mem.indexOfScalar(u8, view.raw_inner, '\\') == null) {
            return view.raw_inner;
        }
    }
    const inner = if (lexeme.len >= 3 and lexeme[0] == 'b' and lexeme[1] == '"' and lexeme[lexeme.len - 1] == '"')
        lexeme[2 .. lexeme.len - 1]
    else if (lexeme.len >= 2 and lexeme[0] == '"' and lexeme[lexeme.len - 1] == '"')
        lexeme[1 .. lexeme.len - 1]
    else
        lexeme;
    const fallback_len = @min(inner.len, out_buf.len);
    @memcpy(out_buf[0..fallback_len], inner[0..fallback_len]);
    return out_buf[0..fallback_len];
}

/// Computes the exact deletion `Span` for removing a standalone-line or inline `@attribute` without leaving blank lines.
pub fn computeAttributeRemovalSpan(source: []const u8, file_id: FileId, attr_span: Span) Span {
    if (attr_span.file_id.isNone() or attr_span.start_byte > attr_span.end_byte or
        attr_span.end_byte > source.len)
    {
        return attr_span;
    }
    const start_pos: usize = attr_span.start_byte;
    const end_pos: usize = attr_span.end_byte;

    // [1] Locate the start of the line containing `attr_span`:
    var line_start: usize = start_pos;
    while (line_start > 0 and source[line_start - 1] != '\n') : (line_start -= 1) {}
    var is_first_on_line = true;
    for (source[line_start..start_pos]) |lead_ch| {
        if (lead_ch != ' ' and lead_ch != '\t') {
            is_first_on_line = false;
            break;
        }
    }

    // [2] Scan trailing horizontal whitespace on the same line:
    var after_ws: usize = end_pos;
    while (after_ws < source.len and (source[after_ws] == ' ' or source[after_ws] == '\t')) : (after_ws += 1) {}
    const is_at_eol = after_ws == source.len or
        source[after_ws] == '\n' or
        (after_ws + 1 < source.len and source[after_ws] == '\r' and source[after_ws + 1] == '\n');

    if (is_first_on_line and is_at_eol) {
        const line_end: usize = if (after_ws < source.len and source[after_ws] == '\n')
            after_ws + 1
        else if (after_ws + 1 < source.len and source[after_ws] == '\r' and source[after_ws + 1] == '\n')
            after_ws + 2
        else
            after_ws;
        return Span.init(file_id, @intCast(line_start), @intCast(line_end));
    }

    // [3] Inline attribute followed by another attribute or item keyword on the same line:
    if (after_ws > end_pos and !is_at_eol and !std.mem.startsWith(u8, source[after_ws..], "//")) {
        return Span.init(file_id, @intCast(start_pos), @intCast(after_ws));
    }

    // [4] Trailing attribute at end of a shared line (consume preceding space if preceded by a kept token):
    if (!is_first_on_line) {
        var before_ws: usize = start_pos;
        while (before_ws > line_start and (source[before_ws - 1] == ' ' or source[before_ws - 1] == '\t')) : (before_ws -= 1) {}
        const lead_slice = std.mem.trim(u8, source[line_start..before_ws], " \t");
        if (!std.mem.endsWith(u8, lead_slice, "@inline") and
            !std.mem.endsWith(u8, lead_slice, "@no_alloc") and
            !std.mem.endsWith(u8, lead_slice, "@no_panic") and
            !std.mem.endsWith(u8, lead_slice, "@no_block"))
        {
            return Span.init(file_id, @intCast(before_ws), @intCast(end_pos));
        }
    }
    return attr_span;
}

/// Extracts an unsigned 32-bit integer value from a literal lexeme (allowing `_` separators and `0x`/`0b`/`0o` prefixes).
fn extractAttrUint32Lexeme(lexeme: []const u8) ?u32 {
    var clean_buf: [64]u8 = undefined;
    var clean_len: usize = 0;
    for (lexeme) |byte_val| {
        if (byte_val == '_') continue;
        if (clean_len >= clean_buf.len) return null;
        clean_buf[clean_len] = byte_val;
        clean_len += 1;
    }
    return std.fmt.parseInt(u32, clean_buf[0..clean_len], 0) catch null;
}

/// Extracts and validates `emits` / `clears` capability bitmasks from `@std_cap_boundary(…)` (`E0327`).
fn extractStdCapBoundaryMasks(
    source: []const u8,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    attr_tok: TokenIndex,
    arg_start: usize,
    attr_end: usize,
    emits_out: *u16,
    clears_out: *u16,
    diagnostic_sink: ?*DiagnosticSink,
) !void {
    var active_mode: enum { emits_mode, clears_mode } = .clears_mode;
    var has_any_cap = false;
    var has_emitted_err = false;
    var arg_cur = arg_start;
    while (arg_cur < attr_end) : (arg_cur += 1) {
        const arg_leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(arg_cur)));
        if (arg_leaf.subtree_size > 1 or arg_leaf.token.isNone() or
            arg_leaf.token.asInt() >= token_buffer.countTokens())
        {
            continue;
        }
        const arg_kind = token_buffer.getToken(arg_leaf.token).kind;
        switch (arg_kind) {
            .lparen, .rparen, .lbracket, .rbracket, .comma, .eq, .colon, .dot => continue,
            else => {},
        }
        if (!isIdentifierToken(arg_kind) and arg_kind != .string_lit and arg_kind != .byte_string_lit) {
            if (diagnostic_sink) |sink| {
                const bad_span = token_buffer.getTokenSpan(file_id, arg_leaf.token);
                const labels = [1]LabeledSpan{.{
                    .span = bad_span,
                    .label = "invalid token inside `@std_cap_boundary(…)`",
                    .style = .primary,
                }};
                _ = try sink.emit(.{
                    .code = .e0327_forbidden_sandbox_bypass_attribute,
                    .severity = .err,
                    .primary_span = bad_span,
                    .message = "invalid argument in `@std_cap_boundary`; expected `clears=[…]` or `emits=[…]`",
                    .labels = &labels,
                });
                has_emitted_err = true;
            }
            continue;
        }
        const raw_lex = extractTokenSlice(source, token_buffer, arg_leaf.token);
        var unquote_buf: [256]u8 = undefined;
        const ident_lex = if (arg_kind == .string_lit or arg_kind == .byte_string_lit)
            unquoteAttrStringLexeme(raw_lex, &unquote_buf)
        else
            raw_lex;

        const next_tok = peekNextAttrLeafToken(token_buffer, cst_arena, arg_cur + 1, attr_end);
        const next_kind: TokenKind = if (!next_tok.isNone())
            token_buffer.getToken(next_tok).kind
        else
            .eof;
        if (next_kind == .eq or next_kind == .colon) {
            if (std.mem.eql(u8, ident_lex, "emits") or std.mem.eql(u8, ident_lex, "adds")) {
                active_mode = .emits_mode;
            } else if (std.mem.eql(u8, ident_lex, "clears")) {
                active_mode = .clears_mode;
            } else if (diagnostic_sink) |sink| {
                const bad_span = token_buffer.getTokenSpan(file_id, arg_leaf.token);
                const arena_alloc = sink.arena.asAllocator();
                const msg = try std.fmt.allocPrint(
                    arena_alloc,
                    "unknown `@std_cap_boundary` parameter `{s}`; expected `clears` or `emits`",
                    .{ident_lex},
                );
                const labels = [1]LabeledSpan{.{
                    .span = bad_span,
                    .label = "unknown `@std_cap_boundary` parameter key",
                    .style = .primary,
                }};
                _ = try sink.emit(.{
                    .code = .e0327_forbidden_sandbox_bypass_attribute,
                    .severity = .err,
                    .primary_span = bad_span,
                    .message = msg,
                    .labels = &labels,
                });
                has_emitted_err = true;
            }
            continue;
        }
        if (CAPABILITY_NAME_MAP.get(ident_lex)) |cap_bit| {
            has_any_cap = true;
            switch (active_mode) {
                .emits_mode => emits_out.* |= cap_bit,
                .clears_mode => clears_out.* |= cap_bit,
            }
        } else if (diagnostic_sink) |sink| {
            const bad_span = token_buffer.getTokenSpan(file_id, arg_leaf.token);
            const arena_alloc = sink.arena.asAllocator();
            const msg = try std.fmt.allocPrint(
                arena_alloc,
                "unknown capability tag `{s}` in `@std_cap_boundary`",
                .{ident_lex},
            );
            const labels = [1]LabeledSpan{.{
                .span = bad_span,
                .label = "unrecognized capability identifier",
                .style = .primary,
            }};
            _ = try sink.emit(.{
                .code = .e0327_forbidden_sandbox_bypass_attribute,
                .severity = .err,
                .primary_span = bad_span,
                .message = msg,
                .labels = &labels,
            });
            has_emitted_err = true;
        }
    }
    if (!has_any_cap and !has_emitted_err) {
        if (diagnostic_sink) |sink| {
            const attr_span = token_buffer.getTokenSpan(file_id, attr_tok);
            const labels = [1]LabeledSpan{.{
                .span = attr_span,
                .label = "missing capability tags in `@std_cap_boundary`",
                .style = .primary,
            }};
            _ = try sink.emit(.{
                .code = .e0327_forbidden_sandbox_bypass_attribute,
                .severity = .err,
                .primary_span = attr_span,
                .message = "`@std_cap_boundary` requires at least one capability tag in `clears=[…]` or `emits=[…]`",
                .labels = &labels,
            });
        }
    }
}

/// Emits `E0440` (`e0440_invalid_repr_or_inline_attribute`) with an optional `MachineApplicable` replacement fix.
fn emitInvalidReprOrInlineDiagnostic(
    sink: *DiagnosticSink,
    interner: ?*StringInterner,
    span: Span,
    message: []const u8,
    label_text: []const u8,
    fix_message: ?[]const u8,
    fix_replacement: ?[]const u8,
) !void {
    if (span.file_id.isNone()) return;
    for (sink.asSlice()) |existing| {
        if (existing.code == .e0440_invalid_repr_or_inline_attribute and
            existing.primary_span.file_id == span.file_id and
            existing.primary_span.start_byte <= span.end_byte and
            span.start_byte <= existing.primary_span.end_byte)
        {
            return;
        }
    }
    const arena_alloc = sink.arena.asAllocator();
    const msg_owned = try arena_alloc.dupe(u8, message);
    const lbl_owned = try arena_alloc.dupe(u8, label_text);
    const labels = try arena_alloc.alloc(LabeledSpan, 1);
    labels[0] = .{ .span = span, .label = lbl_owned, .style = .primary };

    if (fix_replacement) |rep_str| {
        if (interner) |str_interner| {
            const rep_id = try str_interner.intern(rep_str);
            const edits = try arena_alloc.alloc(TextEdit, 1);
            edits[0] = .{
                .file_id = span.file_id,
                .start_byte = span.start_byte,
                .end_byte = span.end_byte,
                .replacement_id = rep_id,
            };
            const fixes = try arena_alloc.alloc(SuggestedFix, 1);
            fixes[0] = .{
                .message = try arena_alloc.dupe(u8, fix_message orelse "replace with canonical `@repr` argument"),
                .applicability = .machine_applicable,
                .priority = .syntax_canonicalization,
                .edits = edits,
            };
            _ = try sink.emit(.{
                .code = .e0440_invalid_repr_or_inline_attribute,
                .severity = .err,
                .primary_span = span,
                .message = msg_owned,
                .labels = labels,
                .suggestions = fixes,
            });
            return;
        }
    }
    _ = try sink.emit(.{
        .code = .e0440_invalid_repr_or_inline_attribute,
        .severity = .err,
        .primary_span = span,
        .message = msg_owned,
        .labels = labels,
    });
}

/// Extracts `@repr([C | transparent,] [packed=bool | K,] [align=N | .CacheLine,] [zero_pad=bool])` metadata (`ADR-24C`).
fn extractReprAttr(
    source: []const u8,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    interner: ?*StringInterner,
    arg_start: usize,
    attr_end: usize,
    meta: *ItemHeaderMetadata,
    diagnostic_sink: ?*DiagnosticSink,
) !void {
    const ReprKeyState = enum { none, packed_key, align_key, zero_pad_key, other_key };
    var active_key: ReprKeyState = .none;
    var has_key_sep = false;
    var paren_depth: u32 = 0;
    var dot_tok: TokenIndex = .none;
    var arg_cur = arg_start;
    while (arg_cur < attr_end) : (arg_cur += 1) {
        const arg_leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(arg_cur)));
        if (arg_leaf.subtree_size > 1 or arg_leaf.flags.is_missing_or_injected or
            arg_leaf.token.isNone() or arg_leaf.token.asInt() >= token_buffer.countTokens())
        {
            continue;
        }
        const arg_kind = token_buffer.getToken(arg_leaf.token).kind;
        if (arg_kind == .lparen) {
            paren_depth += 1;
            continue;
        } else if (arg_kind == .rparen) {
            if (paren_depth <= 1) break;
            paren_depth -= 1;
            continue;
        } else if (paren_depth != 1) {
            continue;
        } else if (arg_kind == .comma) {
            active_key = .none;
            has_key_sep = false;
            dot_tok = .none;
            continue;
        } else if (arg_kind == .colon or arg_kind == .eq) {
            has_key_sep = true;
            continue;
        } else if (arg_kind == .dot) {
            dot_tok = arg_leaf.token;
            continue;
        }

        const repr_lex = extractTokenSlice(source, token_buffer, arg_leaf.token);
        if (!has_key_sep and active_key == .none) {
            const next_tok = peekNextAttrLeafToken(token_buffer, cst_arena, arg_cur + 1, attr_end);
            const next_kind: TokenKind = if (!next_tok.isNone()) token_buffer.getToken(next_tok).kind else .eof;
            if (next_kind == .colon or next_kind == .eq) {
                if (std.mem.eql(u8, repr_lex, "packed")) {
                    active_key = .packed_key;
                } else if (std.mem.eql(u8, repr_lex, "align")) {
                    active_key = .align_key;
                } else if (std.mem.eql(u8, repr_lex, "zero_pad")) {
                    active_key = .zero_pad_key;
                } else {
                    active_key = .other_key;
                }
                continue;
            }
            if (arg_kind != .prim_type and !isIdentifierToken(arg_kind)) continue;
            if (std.mem.eql(u8, repr_lex, "C")) {
                meta.contract_flags.is_repr_c = true;
                if (meta.repr_tag_bits == 0) meta.repr_tag_bits = 32;
            } else if (std.mem.eql(u8, repr_lex, "c")) {
                meta.contract_flags.is_repr_c = true;
                if (meta.repr_tag_bits == 0) meta.repr_tag_bits = 32;
                if (diagnostic_sink) |sink| {
                    try emitInvalidReprOrInlineDiagnostic(
                        sink,
                        interner,
                        token_buffer.getTokenSpan(file_id, arg_leaf.token),
                        "lowercase `c` in `@repr(c)` is invalid; write `@repr(C)`",
                        "expected uppercase `C` here",
                        "replace `c` with `C`",
                        "C",
                    );
                }
            } else if (std.mem.eql(u8, repr_lex, "transparent")) {
                meta.extra_flags.is_repr_transparent = true;
            } else if (std.mem.eql(u8, repr_lex, "packed")) {
                meta.contract_flags.is_packed = true;
                if (meta.layout_inline_flags.packed_align_log2_plus1 == 0) {
                    meta.layout_inline_flags.packed_align_log2_plus1 = 1;
                }
            } else if (REPR_TAG_BITS_MAP.get(repr_lex)) |tag_bits| {
                meta.repr_tag_bits = tag_bits;
                meta.extra_flags.has_repr_int = true;
                if (meta.repr_int_token.isNone()) meta.repr_int_token = arg_leaf.token;
            }
            continue;
        }

        switch (active_key) {
            .packed_key => {
                if (arg_kind == .kw_true) {
                    meta.contract_flags.is_packed = true;
                    meta.layout_inline_flags.packed_align_log2_plus1 = 1;
                } else if (arg_kind == .kw_false) {
                    meta.contract_flags.is_packed = false;
                    meta.layout_inline_flags.packed_align_log2_plus1 = 0;
                } else if (arg_kind == .int_lit) {
                    if (extractAttrUint32Lexeme(repr_lex)) |cap_bytes| {
                        if (cap_bytes == 1 or cap_bytes == 2 or cap_bytes == 4 or cap_bytes == 8 or cap_bytes == 16) {
                            meta.contract_flags.is_packed = true;
                            meta.layout_inline_flags.packed_align_log2_plus1 =
                                @as(u3, @intCast(std.math.log2_int(u32, cap_bytes))) + 1;
                        }
                    }
                }
            },
            .align_key => {
                if (!dot_tok.isNone() and (isIdentifierToken(arg_kind) or arg_kind == .prim_type)) {
                    if (std.mem.eql(u8, repr_lex, "CacheLine")) {
                        meta.contract_flags.is_cache_aligned = true;
                    } else if (std.ascii.eqlIgnoreCase(repr_lex, "cacheline") or
                        std.ascii.eqlIgnoreCase(repr_lex, "cache_line"))
                    {
                        meta.contract_flags.is_cache_aligned = true;
                        if (diagnostic_sink) |sink| {
                            const dot_sp = token_buffer.getTokenSpan(file_id, dot_tok);
                            const id_sp = token_buffer.getTokenSpan(file_id, arg_leaf.token);
                            try emitInvalidReprOrInlineDiagnostic(
                                sink,
                                interner,
                                Span.init(file_id, dot_sp.start_byte, id_sp.end_byte),
                                "invalid cache-line alignment selector; write `align=.CacheLine`",
                                "expected `.CacheLine` here",
                                "replace with `.CacheLine`",
                                ".CacheLine",
                            );
                        }
                    }
                    dot_tok = .none;
                } else if (dot_tok.isNone() and isIdentifierToken(arg_kind) and
                    (std.ascii.eqlIgnoreCase(repr_lex, "cacheline") or
                        std.ascii.eqlIgnoreCase(repr_lex, "cache_line")))
                {
                    meta.contract_flags.is_cache_aligned = true;
                    if (diagnostic_sink) |sink| {
                        try emitInvalidReprOrInlineDiagnostic(
                            sink,
                            interner,
                            token_buffer.getTokenSpan(file_id, arg_leaf.token),
                            "invalid cache-line alignment selector; write `align=.CacheLine`",
                            "expected `.CacheLine` here",
                            "replace with `.CacheLine`",
                            ".CacheLine",
                        );
                    }
                } else if (arg_kind == .int_lit) {
                    const next_after = peekNextAttrLeafToken(token_buffer, cst_arena, arg_cur + 1, attr_end);
                    const next_after_kind: TokenKind = if (!next_after.isNone())
                        token_buffer.getToken(next_after).kind
                    else
                        .eof;
                    if (next_after_kind == .comma or next_after_kind == .rparen or next_after_kind == .eof) {
                        if (extractAttrUint32Lexeme(repr_lex)) |align_bytes| {
                            if (align_bytes > 0 and std.math.isPowerOfTwo(align_bytes) and align_bytes <= (@as(u32, 1) << 29)) {
                                const log2_plus1: u8 = @as(u8, @intCast(std.math.log2_int(u32, align_bytes))) + 1;
                                meta.explicit_align_log2_plus1 = @max(meta.explicit_align_log2_plus1, log2_plus1);
                            }
                        }
                    }
                }
            },
            .zero_pad_key => {
                if (arg_kind == .kw_true) {
                    meta.contract_flags.is_zero_pad = true;
                } else if (arg_kind == .kw_false) {
                    meta.contract_flags.is_zero_pad = false;
                }
            },
            .none, .other_key => {},
        }
    }
}

/// Extracts `@link(name="…", section="…")` metadata inside `[arg_start .. attr_end)` and enforces `E0327` (`ADR-24C`).
fn extractLinkAttr(
    source: []const u8,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    arg_start: usize,
    attr_end: usize,
    meta: *ItemHeaderMetadata,
    diagnostic_sink: ?*DiagnosticSink,
) !void {
    const LinkKeyState = enum { none, name_key, section_key, other_key };
    var active_key: LinkKeyState = .none;
    var has_key_sep = false;
    var paren_depth: u32 = 0;
    var cur = arg_start;
    while (cur < attr_end) : (cur += 1) {
        const leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cur)));
        if (leaf.subtree_size > 1 or leaf.flags.is_missing_or_injected or
            leaf.token.isNone() or leaf.token.asInt() >= token_buffer.countTokens())
        {
            continue;
        }
        const tok_kind = token_buffer.getToken(leaf.token).kind;
        if (tok_kind == .lparen) {
            paren_depth += 1;
            continue;
        } else if (tok_kind == .rparen) {
            if (paren_depth <= 1) break;
            paren_depth -= 1;
            continue;
        } else if (paren_depth != 1) {
            continue;
        } else if (tok_kind == .comma) {
            active_key = .none;
            has_key_sep = false;
            continue;
        } else if (tok_kind == .colon or tok_kind == .eq) {
            has_key_sep = true;
            continue;
        }

        if (!has_key_sep and active_key == .none and isIdentifierToken(tok_kind)) {
            const next_tok = peekNextAttrLeafToken(token_buffer, cst_arena, cur + 1, attr_end);
            const next_kind: TokenKind = if (!next_tok.isNone()) token_buffer.getToken(next_tok).kind else .eof;
            if (next_kind == .colon or next_kind == .eq) {
                const key_lex = extractTokenSlice(source, token_buffer, leaf.token);
                if (std.mem.eql(u8, key_lex, "name")) {
                    active_key = .name_key;
                } else if (std.mem.eql(u8, key_lex, "section")) {
                    active_key = .section_key;
                } else {
                    active_key = .other_key;
                }
                continue;
            }
        }

        if (has_key_sep and (tok_kind == .string_lit or tok_kind == .byte_string_lit)) {
            const raw_str = extractTokenSlice(source, token_buffer, leaf.token);
            var unesc_buf: [256]u8 = undefined;
            const decoded_str = unquoteAttrStringLexeme(raw_str, &unesc_buf);
            switch (active_key) {
                .name_key => {
                    var has_ctrl_byte = false;
                    for (decoded_str) |byte_val| {
                        if (byte_val == 0 or byte_val == '\n' or byte_val == '\r' or
                            (byte_val < 0x20 and byte_val != 0x01))
                        {
                            has_ctrl_byte = true;
                            break;
                        }
                    }
                    if (!has_ctrl_byte and decoded_str.len > 0) {
                        const copy_len = @min(decoded_str.len, meta.link_name_buf.len);
                        @memcpy(meta.link_name_buf[0..copy_len], decoded_str[0..copy_len]);
                        meta.link_name_len = @intCast(copy_len);
                        meta.contract_flags.has_link_name = true;
                    }
                },
                .section_key => {
                    meta.contract_flags.has_link_section = true;
                    const copy_len = @min(decoded_str.len, meta.link_section_buf.len);
                    @memcpy(meta.link_section_buf[0..copy_len], decoded_str[0..copy_len]);
                    meta.link_section_len = @intCast(copy_len);
                    if (isForbiddenExecutableSection(decoded_str)) {
                        if (diagnostic_sink) |sink| {
                            const sec_span = token_buffer.getTokenSpan(file_id, leaf.token);
                            if (!hasDiagnosticAtSpan(sink, .e0327_forbidden_sandbox_bypass_attribute, sec_span)) {
                                const msg = try std.fmt.allocPrint(
                                    sink.arena.asAllocator(),
                                    "forbidden executable/constructor section `{s}` in `@link(section=…)`",
                                    .{decoded_str},
                                );
                                const labels = [1]LabeledSpan{.{
                                    .span = sec_span,
                                    .label = "constructor/destructor/TLS section bypasses `main(ctx)` capability root",
                                    .style = .primary,
                                }};
                                _ = try sink.emit(.{
                                    .code = .e0327_forbidden_sandbox_bypass_attribute,
                                    .severity = .err,
                                    .primary_span = sec_span,
                                    .message = msg,
                                    .labels = &labels,
                                });
                            }
                        }
                    }
                },
                .none, .other_key => {},
            }
            active_key = .none;
            has_key_sep = false;
        }
    }
}

/// Extracts `@inline`, `@inline(always)`, or `@inline(never)` mode inside `[arg_start .. attr_end)` (`ADR-24C`).
fn extractInlineAttr(
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    arg_start: usize,
    attr_end: usize,
    meta: *ItemHeaderMetadata,
) void {
    const first_tok = peekNextAttrLeafToken(token_buffer, cst_arena, arg_start, attr_end);
    if (first_tok.isNone() or token_buffer.getToken(first_tok).kind != .lparen) {
        if (meta.layout_inline_flags.inline_mode == .none) {
            meta.layout_inline_flags.inline_mode = .hint;
        }
        return;
    }
    var paren_depth: u32 = 0;
    var cur = arg_start;
    while (cur < attr_end) : (cur += 1) {
        const leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cur)));
        if (leaf.subtree_size > 1 or leaf.flags.is_missing_or_injected or
            leaf.token.isNone() or leaf.token.asInt() >= token_buffer.countTokens())
        {
            continue;
        }
        const tok_kind = token_buffer.getToken(leaf.token).kind;
        if (tok_kind == .lparen) {
            paren_depth += 1;
        } else if (tok_kind == .rparen) {
            if (paren_depth <= 1) break;
            paren_depth -= 1;
        } else if (paren_depth == 1 and (isIdentifierToken(tok_kind) or tok_kind == .prim_type)) {
            const mode_lex = extractTokenSlice(source, token_buffer, leaf.token);
            if (std.mem.eql(u8, mode_lex, "always")) {
                meta.layout_inline_flags.inline_mode = .always;
            } else if (std.mem.eql(u8, mode_lex, "never")) {
                meta.layout_inline_flags.inline_mode = .never;
                meta.extra_flags.is_noinline = true;
            }
            break;
        }
    }
}

/// Extracts `@align(N)` power-of-two alignment inside `[arg_start .. attr_end)`.
fn extractAlignAttr(
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    arg_start: usize,
    attr_end: usize,
    meta: *ItemHeaderMetadata,
) void {
    var arg_cur = arg_start;
    while (arg_cur < attr_end) : (arg_cur += 1) {
        const arg_leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(arg_cur)));
        if (arg_leaf.subtree_size > 1 or arg_leaf.token.isNone() or
            arg_leaf.token.asInt() >= token_buffer.countTokens())
        {
            continue;
        }
        if (token_buffer.getToken(arg_leaf.token).kind == .int_lit) {
            const align_lex = extractTokenSlice(source, token_buffer, arg_leaf.token);
            if (extractAttrUint32Lexeme(align_lex)) |align_bytes| {
                if (align_bytes > 0 and std.math.isPowerOfTwo(align_bytes) and align_bytes <= (@as(u32, 1) << 29)) {
                    const log2_plus1: u8 = @as(u8, @intCast(std.math.log2_int(u32, align_bytes))) + 1;
                    meta.explicit_align_log2_plus1 = @max(meta.explicit_align_log2_plus1, log2_plus1);
                }
            }
            break;
        }
    }
}

/// Extracts `@link_name("…")` external symbol name inside `[arg_start .. attr_end)`.
fn extractLinkNameAttr(
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    arg_start: usize,
    attr_end: usize,
    meta: *ItemHeaderMetadata,
) void {
    var name_cur = arg_start;
    while (name_cur < attr_end) : (name_cur += 1) {
        const name_leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(name_cur)));
        if (name_leaf.subtree_size <= 1 and !name_leaf.token.isNone() and
            name_leaf.token.asInt() < token_buffer.countTokens())
        {
            const name_kind = token_buffer.getToken(name_leaf.token).kind;
            if (name_kind == .string_lit or name_kind == .byte_string_lit) {
                const name_raw = extractTokenSlice(source, token_buffer, name_leaf.token);
                var unesc_buf: [256]u8 = undefined;
                const sym_name = unquoteAttrStringLexeme(name_raw, &unesc_buf);
                var has_ctrl_byte = false;
                for (sym_name) |byte_val| {
                    if (byte_val == 0 or byte_val == '\n' or byte_val == '\r' or (byte_val < 0x20 and byte_val != 0x01)) {
                        has_ctrl_byte = true;
                        break;
                    }
                }
                if (!has_ctrl_byte and sym_name.len > 0) {
                    const copy_len = @min(sym_name.len, meta.link_name_buf.len);
                    @memcpy(meta.link_name_buf[0..copy_len], sym_name[0..copy_len]);
                    meta.link_name_len = @intCast(copy_len);
                    meta.contract_flags.has_link_name = true;
                }
                break;
            }
        }
    }
}

/// Returns the next leaf `TokenIndex` inside `[start_cursor .. attr_end)`, or `.none` if exhausted.
fn peekNextAttrLeafToken(
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    start_cursor: usize,
    attr_end: usize,
) TokenIndex {
    var scan_idx = start_cursor;
    while (scan_idx < attr_end) : (scan_idx += 1) {
        const cand = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(scan_idx)));
        if (cand.subtree_size <= 1 and !cand.token.isNone() and
            cand.token.asInt() < token_buffer.countTokens())
        {
            return cand.token;
        }
    }
    return .none;
}

/// Emits `E0403` for an unknown `@attribute_schema` parameter or misspelled `AttributeTarget` variant.
fn emitInvalidAttributeSchemaToken(
    sink: *DiagnosticSink,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    bad_tok: TokenIndex,
    bad_lexeme: []const u8,
    is_named_param: bool,
) !void {
    const span = token_buffer.getTokenSpan(file_id, bad_tok);
    const arena_alloc = sink.arena.asAllocator();
    const message = if (is_named_param)
        try std.fmt.allocPrint(
            arena_alloc,
            "unknown `@attribute_schema` parameter `{s}`; expected `targets`",
            .{bad_lexeme},
        )
    else
        try std.fmt.allocPrint(
            arena_alloc,
            "unknown `AttributeTarget` variant `{s}` in `@attribute_schema`",
            .{bad_lexeme},
        );
    const label_text = if (is_named_param)
        "unknown `@attribute_schema` parameter"
    else
        "invalid `AttributeTarget` variant here";

    var best_suggestion: ?[]const u8 = if (is_named_param) "targets" else null;
    if (!is_named_param and bad_lexeme.len > 0) {
        var best_dist: u16 = 3;
        for (ATTRIBUTE_TARGET_NAMES) |cand_name| {
            const dist = computeEditDistance(bad_lexeme, cand_name);
            if (dist < best_dist) {
                best_dist = dist;
                best_suggestion = cand_name;
            }
        }
    }

    const labels = [1]LabeledSpan{
        .{ .span = span, .label = label_text, .style = .primary },
    };
    if (best_suggestion) |suggested| {
        const help_note = try std.fmt.allocPrint(
            arena_alloc,
            "help: did you mean `{s}`?",
            .{suggested},
        );
        const notes = [1][]const u8{help_note};
        _ = try sink.emit(.{
            .code = .e0403_unresolved_symbol,
            .severity = .err,
            .primary_span = span,
            .message = message,
            .labels = &labels,
            .notes = &notes,
        });
    } else {
        _ = try sink.emit(.{
            .code = .e0403_unresolved_symbol,
            .severity = .err,
            .primary_span = span,
            .message = message,
            .labels = &labels,
        });
    }
}

/// Extracts and validates `@attribute_schema(…)` target arguments inside `[arg_start .. attr_end)`.
fn extractAttributeSchemaTargets(
    source: []const u8,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    arg_start: usize,
    attr_end: usize,
    diagnostic_sink: ?*DiagnosticSink,
) !AttrTargetMask {
    const first_tok = peekNextAttrLeafToken(token_buffer, cst_arena, arg_start, attr_end);
    if (first_tok.isNone() or token_buffer.getToken(first_tok).kind != .lparen) {
        return AttrTargetMask.ALL;
    }

    var parsed_mask = AttrTargetMask{};
    var arg_cur = arg_start;
    while (arg_cur < attr_end) : (arg_cur += 1) {
        const arg_leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(arg_cur)));
        if (arg_leaf.subtree_size > 1 or arg_leaf.token.isNone() or
            arg_leaf.token.asInt() >= token_buffer.countTokens())
        {
            continue;
        }
        const arg_kind = token_buffer.getToken(arg_leaf.token).kind;
        switch (arg_kind) {
            .lparen,
            .rparen,
            .lbracket,
            .rbracket,
            .comma,
            .dot,
            .pipe,
            .eq,
            .colon,
            => continue,
            else => {},
        }

        const token_lex = extractTokenSlice(source, token_buffer, arg_leaf.token);
        if (isIdentifierToken(arg_kind)) {
            const next_tok = peekNextAttrLeafToken(token_buffer, cst_arena, arg_cur + 1, attr_end);
            const next_kind: TokenKind = if (!next_tok.isNone())
                token_buffer.getToken(next_tok).kind
            else
                .eof;
            if (next_kind == .eq or next_kind == .colon) {
                if (!std.mem.eql(u8, token_lex, "targets")) {
                    if (diagnostic_sink) |sink| {
                        try emitInvalidAttributeSchemaToken(
                            sink,
                            file_id,
                            token_buffer,
                            arg_leaf.token,
                            token_lex,
                            true,
                        );
                    }
                }
                continue;
            }
            if (next_kind == .dot and
                std.mem.eql(u8, token_lex, "AttributeTarget"))
            {
                continue;
            }
            if (ATTRIBUTE_TARGET_MAP.get(token_lex)) |bit_val| {
                parsed_mask = @bitCast(@as(u8, @bitCast(parsed_mask)) | @as(u8, @bitCast(bit_val)));
            } else if (diagnostic_sink) |sink| {
                try emitInvalidAttributeSchemaToken(
                    sink,
                    file_id,
                    token_buffer,
                    arg_leaf.token,
                    token_lex,
                    false,
                );
            }
        } else if (diagnostic_sink) |sink| {
            try emitInvalidAttributeSchemaToken(
                sink,
                file_id,
                token_buffer,
                arg_leaf.token,
                token_lex,
                false,
            );
        }
    }
    return parsed_mask;
}

/// Extracts `@link_section(…)` section bytes inside `[arg_start .. attr_end)` and enforces `E0327`.
fn extractLinkSectionAttr(
    source: []const u8,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    arg_start: usize,
    attr_end: usize,
    meta: *ItemHeaderMetadata,
    diagnostic_sink: ?*DiagnosticSink,
) !void {
    meta.contract_flags.has_link_section = true;
    var sec_cur = arg_start;
    while (sec_cur < attr_end) : (sec_cur += 1) {
        const sec_leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(sec_cur)));
        if (sec_leaf.subtree_size <= 1 and !sec_leaf.token.isNone() and
            sec_leaf.token.asInt() < token_buffer.countTokens())
        {
            const sec_kind = token_buffer.getToken(sec_leaf.token).kind;
            if (sec_kind == .string_lit or sec_kind == .byte_string_lit) {
                const sec_raw = extractTokenSlice(source, token_buffer, sec_leaf.token);
                var unesc_buf: [256]u8 = undefined;
                const sec_name = unquoteAttrStringLexeme(sec_raw, &unesc_buf);
                const copy_len = @min(sec_name.len, meta.link_section_buf.len);
                @memcpy(meta.link_section_buf[0..copy_len], sec_name[0..copy_len]);
                meta.link_section_len = @intCast(copy_len);
                if (isForbiddenExecutableSection(sec_name)) {
                    if (diagnostic_sink) |sink| {
                        const sec_span = token_buffer.getTokenSpan(file_id, sec_leaf.token);
                        const msg = try std.fmt.allocPrint(
                            sink.arena.asAllocator(),
                            "forbidden executable/constructor section `{s}` in `@link_section`",
                            .{sec_name},
                        );
                        const labels = [1]LabeledSpan{
                            .{
                                .span = sec_span,
                                .label = "constructor/destructor/TLS section bypasses `main(ctx)` capability root",
                                .style = .primary,
                            },
                        };
                        _ = try sink.emit(.{
                            .code = .e0327_forbidden_sandbox_bypass_attribute,
                            .severity = .err,
                            .primary_span = sec_span,
                            .message = msg,
                            .labels = &labels,
                        });
                    }
                }
                break;
            }
        }
    }
}

/// Extracts `@max_stack(…)` byte budget inside `[arg_start .. attr_end)` and validates 32-bit bounds.
fn extractMaxStackAttr(
    source: []const u8,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    attr_token: TokenIndex,
    arg_start: usize,
    attr_end: usize,
    meta: *ItemHeaderMetadata,
    diagnostic_sink: ?*DiagnosticSink,
) !void {
    meta.contract_flags.has_max_stack = true;
    var has_minus = false;
    var has_parsed_limit = false;
    var has_overflow = false;
    var diag_tok: TokenIndex = attr_token;
    var stk_cur = arg_start;
    while (stk_cur < attr_end) : (stk_cur += 1) {
        const stk_leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(stk_cur)));
        if (stk_leaf.subtree_size <= 1 and !stk_leaf.token.isNone() and
            stk_leaf.token.asInt() < token_buffer.countTokens())
        {
            const stk_kind = token_buffer.getToken(stk_leaf.token).kind;
            if (stk_kind == .lparen or stk_kind == .rparen) continue;
            if (stk_kind == .minus) {
                has_minus = true;
                diag_tok = stk_leaf.token;
                continue;
            }
            diag_tok = stk_leaf.token;
            if (stk_kind == .int_lit and !has_minus) {
                const stk_lex = extractTokenSlice(source, token_buffer, stk_leaf.token);
                if (extractAttrUint32Lexeme(stk_lex)) |parsed_bytes| {
                    meta.max_stack_bytes = parsed_bytes;
                    has_parsed_limit = true;
                } else {
                    has_overflow = true;
                }
            }
            break;
        }
    }
    if (!has_parsed_limit) {
        if (diagnostic_sink) |sink| {
            const bad_span = token_buffer.getTokenSpan(file_id, diag_tok);
            const err_code: diagnostic.DiagnosticCode = if (has_overflow)
                .e0103_invalid_numeric_literal
            else
                .e0406_range_refinement_violation;
            const err_msg: []const u8 = if (has_minus)
                "`@max_stack` byte budget cannot be negative"
            else if (has_overflow)
                "`@max_stack` byte budget overflows maximum 32-bit frame limit"
            else
                "`@max_stack` requires a non-negative 32-bit integer byte limit";
            const labels = [1]LabeledSpan{
                .{
                    .span = bad_span,
                    .label = "invalid `@max_stack` byte budget here",
                    .style = .primary,
                },
            };
            _ = try sink.emit(.{
                .code = err_code,
                .severity = .err,
                .primary_span = bad_span,
                .message = err_msg,
                .labels = &labels,
            });
        }
    }
}

/// Extracts item flags, `comptime` modifier, `@derive(…)`, and `@attribute_schema(…)` metadata from `item_cst`.
pub fn extractItemHeaderMetadata(
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    item_cst: CstNodeIndex,
    main_token: TokenIndex,
) ItemHeaderMetadata {
    return extractItemHeaderMetadataValidated(
        source,
        .none,
        token_buffer,
        cst_arena,
        item_cst,
        main_token,
        null,
    ) catch ItemHeaderMetadata{};
}

/// Emits `E0225` (`e0225_retired_noalloc_attribute`) with a machine-applicable `@no_alloc` fix if not yet emitted.
fn emitRetiredNoallocAttrDiagnostic(
    sink: *DiagnosticSink,
    interner: ?*StringInterner,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    at_token: TokenIndex,
    name_token: TokenIndex,
) !void {
    const name_span = token_buffer.getTokenSpan(file_id, name_token);
    const full_span: Span = if (!at_token.isNone() and at_token.asInt() < token_buffer.countTokens()) blk: {
        const at_span = token_buffer.getTokenSpan(file_id, at_token);
        if (at_span.file_id == name_span.file_id and at_span.start_byte <= name_span.start_byte) {
            break :blk .{
                .file_id = name_span.file_id,
                .start_byte = at_span.start_byte,
                .end_byte = name_span.end_byte,
            };
        }
        break :blk name_span;
    } else name_span;

    for (sink.asSlice()) |existing_diag| {
        if (existing_diag.code == .e0225_retired_noalloc_attribute and
            existing_diag.primary_span.file_id == full_span.file_id and
            existing_diag.primary_span.start_byte <= full_span.end_byte and
            full_span.start_byte <= existing_diag.primary_span.end_byte)
        {
            return;
        }
    }

    const labels = [1]LabeledSpan{
        .{
            .span = full_span,
            .label = "retired `@noalloc` spelling; write `@no_alloc`",
            .style = .primary,
        },
    };
    if (interner) |str_interner| {
        const replacement_str = if (full_span.start_byte < name_span.start_byte) "@no_alloc" else "no_alloc";
        const rep_id = try str_interner.intern(replacement_str);
        const edits = [1]TextEdit{.{
            .file_id = full_span.file_id,
            .start_byte = full_span.start_byte,
            .end_byte = full_span.end_byte,
            .replacement_id = rep_id,
        }};
        const fixes = [1]SuggestedFix{.{
            .message = "replace with canonical `@no_alloc`",
            .applicability = .machine_applicable,
            .priority = .syntax_canonicalization,
            .edits = &edits,
        }};
        _ = try sink.emit(.{
            .code = .e0225_retired_noalloc_attribute,
            .severity = .err,
            .primary_span = full_span,
            .message = "attribute `@noalloc` has been retired in favor of `@no_alloc`",
            .labels = &labels,
            .suggestions = &fixes,
        });
    } else {
        _ = try sink.emit(.{
            .code = .e0225_retired_noalloc_attribute,
            .severity = .err,
            .primary_span = full_span,
            .message = "attribute `@noalloc` has been retired in favor of `@no_alloc`",
            .labels = &labels,
        });
    }
}

/// Extracts item header metadata while validating `@attribute_schema(…)` targets into `diagnostic_sink`.
pub fn extractItemHeaderMetadataValidated(
    source: []const u8,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    item_cst: CstNodeIndex,
    main_token: TokenIndex,
    diagnostic_sink: ?*DiagnosticSink,
) !ItemHeaderMetadata {
    return extractItemHeaderMetadataWithInterner(
        source,
        file_id,
        token_buffer,
        cst_arena,
        item_cst,
        main_token,
        null,
        diagnostic_sink,
    );
}

/// Collected CST attribute span and argument range for coalesced `E0239` migration fixes (`ADR-24C`).
const HeaderAttrSpanRecord = struct {
    /// Parsed `HeaderAttrKind` of this attribute node.
    kind: HeaderAttrKind,
    /// Full source span of `@name` or `@name(…)`.
    attr_span: Span,
    /// Source slice inside `( … )`, or `""` when unparenthesized.
    inner_args_slice: []const u8,
    /// `true` when this attribute is a retired standalone form (`@align`, `@packed`, `@link_name`, etc.).
    is_retired: bool,
};

/// Extracts the full `@attr(…)` source `Span` and inner `( … )` slice for `[attr_start .. attr_end)`.
fn extractHeaderAttrSpanAndArgs(
    source: []const u8,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    attr_start: usize,
    attr_end: usize,
) struct { attr_span: Span, inner_args: []const u8 } {
    var first_tok: TokenIndex = .none;
    var last_tok: TokenIndex = .none;
    var lparen_tok: TokenIndex = .none;
    var rparen_tok: TokenIndex = .none;
    var paren_depth: u32 = 0;
    var cur = attr_start + 1;
    while (cur < attr_end) : (cur += 1) {
        const leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cur)));
        if (leaf.subtree_size > 1 or leaf.flags.is_missing_or_injected or
            leaf.token.isNone() or leaf.token.asInt() >= token_buffer.countTokens())
        {
            continue;
        }
        const tok_rec = token_buffer.getToken(leaf.token);
        if (tok_rec.flags.is_synthesized or tok_rec.kind == .eof) continue;
        if (first_tok.isNone()) first_tok = leaf.token;
        last_tok = leaf.token;
        if (tok_rec.kind == .lparen) {
            if (paren_depth == 0) lparen_tok = leaf.token;
            paren_depth += 1;
        } else if (tok_rec.kind == .rparen and paren_depth > 0) {
            paren_depth -= 1;
            if (paren_depth == 0) rparen_tok = leaf.token;
        }
    }
    if (first_tok.isNone() or file_id.isNone()) {
        return .{ .attr_span = Span.ZERO, .inner_args = "" };
    }
    const start_sp = token_buffer.getTokenSpan(file_id, first_tok);
    const end_sp = token_buffer.getTokenSpan(file_id, last_tok);
    const full_span = Span.init(file_id, start_sp.start_byte, @max(start_sp.end_byte, end_sp.end_byte));
    var inner_args: []const u8 = "";
    if (!lparen_tok.isNone() and !rparen_tok.isNone()) {
        const lp_sp = token_buffer.getTokenSpan(file_id, lparen_tok);
        const rp_sp = token_buffer.getTokenSpan(file_id, rparen_tok);
        if (lp_sp.end_byte <= rp_sp.start_byte and rp_sp.start_byte <= source.len) {
            inner_args = std.mem.trim(u8, source[lp_sp.end_byte..rp_sp.start_byte], " \t\r\n");
        }
    }
    return .{ .attr_span = full_span, .inner_args = inner_args };
}

/// Emits a single coalesced `E0239` (`e0239_retired_layout_or_link_attribute`) diagnostic with non-overlapping `TextEdit`s.
fn emitCoalescedRetiredGroupDiagnostic(
    sink: *DiagnosticSink,
    interner: ?*StringInterner,
    source: []const u8,
    file_id: FileId,
    group_records: []const HeaderAttrSpanRecord,
    merged_replacement: []const u8,
    message: []const u8,
    label_text: []const u8,
    fix_message: []const u8,
) !void {
    if (group_records.len == 0 or file_id.isNone()) return;
    var primary_span = group_records[0].attr_span;
    for (group_records) |rec| {
        if (rec.is_retired) {
            primary_span = rec.attr_span;
            break;
        }
    }
    if (primary_span.file_id.isNone()) return;
    for (sink.asSlice()) |existing| {
        if (existing.code == .e0239_retired_layout_or_link_attribute and
            existing.primary_span.file_id == primary_span.file_id and
            existing.primary_span.start_byte <= primary_span.end_byte and
            primary_span.start_byte <= existing.primary_span.end_byte)
        {
            return;
        }
    }

    const arena_alloc = sink.arena.asAllocator();
    const labels = try arena_alloc.alloc(LabeledSpan, 1);
    labels[0] = .{
        .span = primary_span,
        .label = try arena_alloc.dupe(u8, label_text),
        .style = .primary,
    };

    if (interner) |str_interner| {
        const merged_id = try str_interner.intern(merged_replacement);
        const empty_id = try str_interner.intern("");
        var edits_list: std.ArrayListUnmanaged(TextEdit) = .empty;
        try edits_list.ensureTotalCapacity(arena_alloc, group_records.len);

        const first_sp = group_records[0].attr_span;
        try edits_list.append(arena_alloc, .{
            .file_id = file_id,
            .start_byte = first_sp.start_byte,
            .end_byte = first_sp.end_byte,
            .replacement_id = merged_id,
        });
        var last_end = first_sp.end_byte;
        var idx: usize = 1;
        while (idx < group_records.len) : (idx += 1) {
            const raw_rem = computeAttributeRemovalSpan(source, file_id, group_records[idx].attr_span);
            const clamped_start = @max(raw_rem.start_byte, last_end);
            const clamped_end = @max(raw_rem.end_byte, clamped_start);
            try edits_list.append(arena_alloc, .{
                .file_id = file_id,
                .start_byte = clamped_start,
                .end_byte = clamped_end,
                .replacement_id = empty_id,
            });
            last_end = clamped_end;
        }

        const fixes = try arena_alloc.alloc(SuggestedFix, 1);
        fixes[0] = .{
            .message = try arena_alloc.dupe(u8, fix_message),
            .applicability = .machine_applicable,
            .priority = .syntax_canonicalization,
            .edits = edits_list.items,
        };
        _ = try sink.emit(.{
            .code = .e0239_retired_layout_or_link_attribute,
            .severity = .err,
            .primary_span = primary_span,
            .message = try arena_alloc.dupe(u8, message),
            .labels = labels,
            .suggestions = fixes,
        });
        return;
    }

    _ = try sink.emit(.{
        .code = .e0239_retired_layout_or_link_attribute,
        .severity = .err,
        .primary_span = primary_span,
        .message = try arena_alloc.dupe(u8, message),
        .labels = labels,
    });
}

/// Scans header attributes on `item_cst` to emit coalesced `E0239` diagnostics for retired layout/link attributes (`ADR-24C`).
fn emitCoalescedRetiredHeaderAttrs(
    sink: *DiagnosticSink,
    interner: ?*StringInterner,
    source: []const u8,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    start_idx: usize,
    end_idx: usize,
    main_token: TokenIndex,
    has_retired_layout: bool,
    has_retired_link: bool,
) !void {
    var layout_recs: [16]HeaderAttrSpanRecord = undefined;
    var layout_count: usize = 0;
    var link_recs: [16]HeaderAttrSpanRecord = undefined;
    var link_count: usize = 0;

    var cursor: usize = start_idx + 1;
    while (cursor < end_idx) : (cursor += 1) {
        const node = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
        if (!node.token.isNone() and !main_token.isNone() and node.token.asInt() >= main_token.asInt()) {
            break;
        }
        if (node.kind == .visibility_modifier and node.subtree_size > 1) {
            cursor += @as(usize, node.subtree_size) - 1;
            continue;
        }
        if (node.kind == .attribute) {
            const attr_end = @min(cursor + @max(@as(usize, node.subtree_size), 1), end_idx);
            var attr_cur = cursor + 1;
            while (attr_cur < attr_end) : (attr_cur += 1) {
                const leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(attr_cur)));
                if (leaf.subtree_size <= 1 and !leaf.token.isNone() and
                    leaf.token.asInt() < token_buffer.countTokens())
                {
                    const tok_kind = token_buffer.getToken(leaf.token).kind;
                    if (tok_kind == .at) continue;
                    if (isIdentifierToken(tok_kind)) {
                        const attr_name = extractTokenSlice(source, token_buffer, leaf.token);
                        if (HEADER_ATTR_MAP.get(attr_name)) |attr_kind| {
                            const span_info = extractHeaderAttrSpanAndArgs(
                                source,
                                file_id,
                                token_buffer,
                                cst_arena,
                                cursor,
                                attr_end,
                            );
                            switch (attr_kind) {
                                .repr, .repr_c, .packed_attr, .align_attr, .cache_aligned, .zero_pad => {
                                    if (has_retired_layout and layout_count < layout_recs.len) {
                                        layout_recs[layout_count] = .{
                                            .kind = attr_kind,
                                            .attr_span = span_info.attr_span,
                                            .inner_args_slice = span_info.inner_args,
                                            .is_retired = (attr_kind != .repr),
                                        };
                                        layout_count += 1;
                                    }
                                },
                                .link, .link_name, .link_section => {
                                    if (has_retired_link and link_count < link_recs.len) {
                                        link_recs[link_count] = .{
                                            .kind = attr_kind,
                                            .attr_span = span_info.attr_span,
                                            .inner_args_slice = span_info.inner_args,
                                            .is_retired = (attr_kind != .link),
                                        };
                                        link_count += 1;
                                    }
                                },
                                else => {},
                            }
                        }
                        break;
                    }
                }
            }
            if (node.subtree_size > 1) {
                cursor += @as(usize, node.subtree_size) - 1;
            }
        }
    }

    const arena_alloc = sink.arena.asAllocator();
    if (has_retired_layout and layout_count > 0) {
        var has_c_base = false;
        var has_transparent_base = false;
        var packed_arg: ?[]const u8 = null;
        var align_arg: ?[]const u8 = null;
        var has_zero_pad = false;
        var extra_repr_parts: std.ArrayListUnmanaged([]const u8) = .empty;

        for (layout_recs[0..layout_count]) |rec| {
            switch (rec.kind) {
                .repr_c => has_c_base = true,
                .packed_attr => {
                    has_c_base = true;
                    packed_arg = if (rec.inner_args_slice.len > 0) rec.inner_args_slice else "true";
                },
                .align_attr => {
                    if (rec.inner_args_slice.len > 0) align_arg = rec.inner_args_slice;
                },
                .cache_aligned => align_arg = ".CacheLine",
                .zero_pad => has_zero_pad = true,
                .repr => {
                    var part_iter = std.mem.splitScalar(u8, rec.inner_args_slice, ',');
                    while (part_iter.next()) |raw_part| {
                        const part = std.mem.trim(u8, raw_part, " \t\r\n");
                        if (part.len == 0) continue;
                        if (std.mem.eql(u8, part, "C") or std.mem.eql(u8, part, "c")) {
                            has_c_base = true;
                        } else if (std.mem.eql(u8, part, "transparent")) {
                            has_transparent_base = true;
                        } else if (std.mem.eql(u8, part, "packed")) {
                            has_c_base = true;
                            packed_arg = "true";
                        } else if (std.mem.startsWith(u8, part, "packed")) {
                            if (std.mem.indexOfAny(u8, part, ":=")) |sep_pos| {
                                packed_arg = std.mem.trim(u8, part[sep_pos + 1 ..], " \t");
                            }
                        } else if (std.mem.startsWith(u8, part, "align")) {
                            if (std.mem.indexOfAny(u8, part, ":=")) |sep_pos| {
                                align_arg = std.mem.trim(u8, part[sep_pos + 1 ..], " \t");
                            }
                        } else if (std.mem.startsWith(u8, part, "zero_pad")) {
                            has_zero_pad = true;
                        } else {
                            try extra_repr_parts.append(arena_alloc, part);
                        }
                    }
                },
                else => {},
            }
        }

        var repr_buf: std.ArrayListUnmanaged(u8) = .empty;
        try repr_buf.appendSlice(arena_alloc, "@repr(");
        var has_any_part = false;
        if (has_c_base) {
            try repr_buf.appendSlice(arena_alloc, "C");
            has_any_part = true;
        } else if (has_transparent_base) {
            try repr_buf.appendSlice(arena_alloc, "transparent");
            has_any_part = true;
        }
        for (extra_repr_parts.items) |extra_p| {
            if (has_any_part) try repr_buf.appendSlice(arena_alloc, ", ");
            try repr_buf.appendSlice(arena_alloc, extra_p);
            has_any_part = true;
        }
        if (packed_arg) |pk_val| {
            if (has_any_part) try repr_buf.appendSlice(arena_alloc, ", ");
            try repr_buf.appendSlice(arena_alloc, "packed=");
            try repr_buf.appendSlice(arena_alloc, pk_val);
            has_any_part = true;
        }
        if (align_arg) |al_val| {
            if (has_any_part) try repr_buf.appendSlice(arena_alloc, ", ");
            try repr_buf.appendSlice(arena_alloc, "align=");
            try repr_buf.appendSlice(arena_alloc, al_val);
            has_any_part = true;
        }
        if (has_zero_pad) {
            if (has_any_part) try repr_buf.appendSlice(arena_alloc, ", ");
            try repr_buf.appendSlice(arena_alloc, "zero_pad=true");
            has_any_part = true;
        }
        try repr_buf.append(arena_alloc, ')');

        try emitCoalescedRetiredGroupDiagnostic(
            sink,
            interner,
            source,
            file_id,
            layout_recs[0..layout_count],
            repr_buf.items,
            "standalone layout attributes (`@repr_c`, `@align`, `@packed`, `@cache_aligned`, `@zero_pad`) " ++
                "are retired; consolidate into `@repr(…)`",
            "retired standalone layout attribute; consolidate into `@repr(…)`",
            "consolidate layout attributes into `@repr(…)`",
        );
    }

    if (has_retired_link and link_count > 0) {
        var name_arg: ?[]const u8 = null;
        var section_arg: ?[]const u8 = null;
        for (link_recs[0..link_count]) |rec| {
            switch (rec.kind) {
                .link_name => {
                    if (rec.inner_args_slice.len > 0) name_arg = rec.inner_args_slice;
                },
                .link_section => {
                    if (rec.inner_args_slice.len > 0) section_arg = rec.inner_args_slice;
                },
                .link => {
                    var part_iter = std.mem.splitScalar(u8, rec.inner_args_slice, ',');
                    while (part_iter.next()) |raw_part| {
                        const part = std.mem.trim(u8, raw_part, " \t\r\n");
                        if (std.mem.startsWith(u8, part, "name")) {
                            if (std.mem.indexOfAny(u8, part, ":=")) |sep_pos| {
                                name_arg = std.mem.trim(u8, part[sep_pos + 1 ..], " \t");
                            }
                        } else if (std.mem.startsWith(u8, part, "section")) {
                            if (std.mem.indexOfAny(u8, part, ":=")) |sep_pos| {
                                section_arg = std.mem.trim(u8, part[sep_pos + 1 ..], " \t");
                            }
                        }
                    }
                },
                else => {},
            }
        }

        var link_buf: std.ArrayListUnmanaged(u8) = .empty;
        try link_buf.appendSlice(arena_alloc, "@link(");
        var has_any_link = false;
        if (name_arg) |nm_val| {
            try link_buf.appendSlice(arena_alloc, "name=");
            try link_buf.appendSlice(arena_alloc, nm_val);
            has_any_link = true;
        }
        if (section_arg) |sec_val| {
            if (has_any_link) try link_buf.appendSlice(arena_alloc, ", ");
            try link_buf.appendSlice(arena_alloc, "section=");
            try link_buf.appendSlice(arena_alloc, sec_val);
            has_any_link = true;
        }
        try link_buf.append(arena_alloc, ')');

        try emitCoalescedRetiredGroupDiagnostic(
            sink,
            interner,
            source,
            file_id,
            link_recs[0..link_count],
            link_buf.items,
            "standalone `@link_name` and `@link_section` attributes are retired; consolidate into `@link(name=…, section=…)`",
            "retired standalone link attribute; consolidate into `@link(…)`",
            "consolidate link attributes into `@link(…)`",
        );
    }
}

/// Extracts item header metadata with optional `StringInterner` for machine-applicable attribute migration fixes.
fn extractItemHeaderMetadataWithInterner(
    source: []const u8,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    item_cst: CstNodeIndex,
    main_token: TokenIndex,
    interner: ?*StringInterner,
    diagnostic_sink: ?*DiagnosticSink,
) !ItemHeaderMetadata {
    var meta = ItemHeaderMetadata{};
    if (item_cst.isNone() or item_cst.asInt() >= cst_arena.countNodes()) return meta;

    const start_idx: usize = item_cst.asInt();
    const root_rec = cst_arena.getNode(item_cst);
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, root_rec.subtree_size), 1),
        cst_arena.countNodes(),
    );

    var has_retired_layout = false;
    var has_retired_link = false;

    var cursor: usize = start_idx + 1;
    while (cursor < end_idx) : (cursor += 1) {
        const node = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
        if (!node.token.isNone() and !main_token.isNone() and node.token.asInt() >= main_token.asInt()) {
            break;
        }
        if (node.kind == .visibility_modifier) {
            meta.visibility = extractVisibilityFromCst(
                source,
                token_buffer,
                cst_arena,
                CstNodeIndex.fromInt(@intCast(cursor)),
            );
            meta.flags.is_pub = (meta.visibility == .public);
            if (node.subtree_size > 1) {
                cursor += @as(usize, node.subtree_size) - 1;
            }
            continue;
        }
        if (node.subtree_size <= 1 and !node.flags.is_bracketed and !node.token.isNone() and
            node.token.asInt() < token_buffer.countTokens())
        {
            const tok_kind_pre = token_buffer.getToken(node.token).kind;
            if (tok_kind_pre == .kw_comptime) {
                meta.flags.is_comptime = true;
                continue;
            }
            if (tok_kind_pre == .kw_extern) {
                meta.flags.is_extern = true;
                continue;
            }
        }
        if (node.kind == .attribute) {
            const attr_end = @min(cursor + @max(@as(usize, node.subtree_size), 1), end_idx);
            var at_tok: TokenIndex = .none;
            var attr_cur = cursor + 1;
            while (attr_cur < attr_end) : (attr_cur += 1) {
                const leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(attr_cur)));
                if (leaf.subtree_size <= 1 and !leaf.token.isNone() and
                    leaf.token.asInt() < token_buffer.countTokens())
                {
                    const tok_kind = token_buffer.getToken(leaf.token).kind;
                    if (tok_kind == .at and at_tok.isNone()) {
                        at_tok = leaf.token;
                        continue;
                    }
                    if (isIdentifierToken(tok_kind) or tok_kind == .kw_pub) {
                        const attr_name = extractTokenSlice(source, token_buffer, leaf.token);
                        if (std.mem.eql(u8, attr_name, "cfg")) {
                            meta.has_cfg_attr = true;
                        }
                        if (HEADER_ATTR_MAP.get(attr_name)) |attr_kind| {
                            switch (attr_kind) {
                                .overload => meta.flags.is_overload = true,
                                .must_use => meta.flags.is_must_use = true,
                                .from => meta.flags.is_from_error = true,
                                .soa => meta.flags.is_soa_annotated = true,
                                .extern_attr => meta.flags.is_extern = true,
                                .builder => meta.extra_flags.is_builder = true,
                                .builder_item => meta.extra_flags.is_builder_item = true,
                                .constructor => meta.extra_flags.is_constructor = true,
                                .no_alloc => meta.contract_flags.is_no_alloc = true,
                                .noalloc => {
                                    meta.contract_flags.is_no_alloc = true;
                                    if (diagnostic_sink) |sink| {
                                        try emitRetiredNoallocAttrDiagnostic(
                                            sink,
                                            interner,
                                            file_id,
                                            token_buffer,
                                            at_tok,
                                            leaf.token,
                                        );
                                    }
                                },
                                .no_panic => meta.contract_flags.is_no_panic = true,
                                .no_block => meta.contract_flags.is_no_block = true,
                                .no_fuzz_instrument => meta.sym_extra_flags.is_no_fuzz_instrument = true,
                                .cold => {
                                    meta.extra_flags.is_noinline = true;
                                    meta.layout_inline_flags.has_cold_or_noinline_attr = true;
                                    meta.layout_inline_flags.is_cold_attr = true;
                                },
                                .noinline_attr => {
                                    meta.extra_flags.is_noinline = true;
                                    meta.layout_inline_flags.has_cold_or_noinline_attr = true;
                                },
                                .inline_attr => extractInlineAttr(
                                    source,
                                    token_buffer,
                                    cst_arena,
                                    attr_cur + 1,
                                    attr_end,
                                    &meta,
                                ),
                                .interior_mutable => meta.flags.is_interior_mutable = true,
                                .not_send => meta.extra_flags.is_not_send = true,
                                .not_sync => meta.extra_flags.is_not_sync = true,
                                .linear => meta.contract_flags.is_linear = true,
                                .zero_pad => {
                                    meta.contract_flags.is_zero_pad = true;
                                    has_retired_layout = true;
                                },
                                .secret => meta.contract_flags.is_secret = true,
                                .export_attr => meta.contract_flags.is_export = true,
                                .local => meta.contract_flags.is_local_only = true,
                                .cache_aligned => {
                                    meta.contract_flags.is_cache_aligned = true;
                                    has_retired_layout = true;
                                },
                                .packed_attr => {
                                    meta.contract_flags.is_repr_c = true;
                                    meta.contract_flags.is_packed = true;
                                    if (meta.layout_inline_flags.packed_align_log2_plus1 == 0) {
                                        meta.layout_inline_flags.packed_align_log2_plus1 = 1;
                                    }
                                    has_retired_layout = true;
                                },
                                .repr_c => {
                                    meta.contract_flags.is_repr_c = true;
                                    if (meta.repr_tag_bits == 0) meta.repr_tag_bits = 32;
                                    has_retired_layout = true;
                                },
                                .trusted => {
                                    meta.is_trusted = true;
                                    meta.extra_flags.is_trusted_ffi = true;
                                },
                                .thread_local => {
                                    meta.is_thread_local = true;
                                    meta.extra_flags.is_thread_local = true;
                                },
                                .link => try extractLinkAttr(
                                    source,
                                    file_id,
                                    token_buffer,
                                    cst_arena,
                                    attr_cur + 1,
                                    attr_end,
                                    &meta,
                                    diagnostic_sink,
                                ),
                                .link_lib => extractSingleStringAttrIntoBuf(
                                    source,
                                    token_buffer,
                                    cst_arena,
                                    attr_cur + 1,
                                    attr_end,
                                    &meta.link_lib_buf,
                                    &meta.link_lib_len,
                                ),
                                .wasm_export => extractSingleStringAttrIntoBuf(
                                    source,
                                    token_buffer,
                                    cst_arena,
                                    attr_cur + 1,
                                    attr_end,
                                    &meta.wasm_export_buf,
                                    &meta.wasm_export_len,
                                ),
                                .wasm_import => extractWasmImportAttr(
                                    source,
                                    token_buffer,
                                    cst_arena,
                                    attr_cur + 1,
                                    attr_end,
                                    &meta,
                                ),
                                .align_attr => {
                                    has_retired_layout = true;
                                    extractAlignAttr(
                                        source,
                                        token_buffer,
                                        cst_arena,
                                        attr_cur + 1,
                                        attr_end,
                                        &meta,
                                    );
                                },
                                .allow_attr => {
                                    const parsed_allow = try extractAndValidateAllowAttrRange(
                                        source,
                                        file_id,
                                        token_buffer,
                                        cst_arena,
                                        at_tok,
                                        leaf.token,
                                        attr_cur + 1,
                                        attr_end,
                                        diagnostic_sink,
                                    );
                                    meta.allow_mask = meta.allow_mask.merge(parsed_allow);
                                },
                                .deprecated => {
                                    meta.extra_flags.is_deprecated = true;
                                    try parseDeprecatedOrFixInlineAttrRange(
                                        source,
                                        file_id,
                                        token_buffer,
                                        cst_arena,
                                        interner,
                                        false,
                                        at_tok,
                                        leaf.token,
                                        attr_cur + 1,
                                        attr_end,
                                        &meta.deprecated_meta,
                                        &meta.has_deprecated_meta,
                                    );
                                },
                                .fix_inline => {
                                    try parseDeprecatedOrFixInlineAttrRange(
                                        source,
                                        file_id,
                                        token_buffer,
                                        cst_arena,
                                        interner,
                                        true,
                                        at_tok,
                                        leaf.token,
                                        attr_cur + 1,
                                        attr_end,
                                        &meta.deprecated_meta,
                                        &meta.has_deprecated_meta,
                                    );
                                },
                                .link_name => {
                                    has_retired_link = true;
                                    extractLinkNameAttr(
                                        source,
                                        token_buffer,
                                        cst_arena,
                                        attr_cur + 1,
                                        attr_end,
                                        &meta,
                                    );
                                },
                                .ifunc => {
                                    meta.contract_flags.is_ifunc = true;
                                    if (diagnostic_sink) |sink| {
                                        const ifunc_span = token_buffer.getTokenSpan(file_id, leaf.token);
                                        const labels = [1]LabeledSpan{
                                            .{
                                                .span = ifunc_span,
                                                .label = "dynamic loader resolver bypasses `main(ctx)` capability root",
                                                .style = .primary,
                                            },
                                        };
                                        _ = try sink.emit(.{
                                            .code = .e0327_forbidden_sandbox_bypass_attribute,
                                            .severity = .err,
                                            .primary_span = ifunc_span,
                                            .message = "forbidden `@ifunc` indirect function resolver attribute",
                                            .labels = &labels,
                                        });
                                    }
                                },
                                .link_section => {
                                    has_retired_link = true;
                                    try extractLinkSectionAttr(
                                        source,
                                        file_id,
                                        token_buffer,
                                        cst_arena,
                                        attr_cur + 1,
                                        attr_end,
                                        &meta,
                                        diagnostic_sink,
                                    );
                                },
                                .max_stack => try extractMaxStackAttr(
                                    source,
                                    file_id,
                                    token_buffer,
                                    cst_arena,
                                    leaf.token,
                                    attr_cur + 1,
                                    attr_end,
                                    &meta,
                                    diagnostic_sink,
                                ),
                                .std_cap_boundary => {
                                    meta.contract_flags.is_std_cap_boundary = true;
                                    try extractStdCapBoundaryMasks(
                                        source,
                                        file_id,
                                        token_buffer,
                                        cst_arena,
                                        leaf.token,
                                        attr_cur + 1,
                                        attr_end,
                                        &meta.cap_emits_mask,
                                        &meta.cap_clears_mask,
                                        diagnostic_sink,
                                    );
                                },
                                .repr => try extractReprAttr(
                                    source,
                                    file_id,
                                    token_buffer,
                                    cst_arena,
                                    interner,
                                    attr_cur + 1,
                                    attr_end,
                                    &meta,
                                    diagnostic_sink,
                                ),
                                .derive => {
                                    var arg_cur = attr_cur + 1;
                                    while (arg_cur < attr_end) : (arg_cur += 1) {
                                        const arg_leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(arg_cur)));
                                        if (arg_leaf.subtree_size <= 1 and !arg_leaf.token.isNone() and
                                            arg_leaf.token.asInt() < token_buffer.countTokens())
                                        {
                                            const arg_kind = token_buffer.getToken(arg_leaf.token).kind;
                                            if (isIdentifierToken(arg_kind)) {
                                                const trait_lex = extractTokenSlice(source, token_buffer, arg_leaf.token);
                                                if (DERIVE_TRAIT_MAP.get(trait_lex)) |trait_bit| {
                                                    meta.derive_mask = @bitCast(
                                                        @as(u16, @bitCast(meta.derive_mask)) |
                                                            @as(u16, @bitCast(trait_bit)),
                                                    );
                                                }
                                            }
                                        }
                                    }
                                },
                                .attribute_schema => {
                                    meta.flags.is_attribute_schema = true;
                                    meta.attr_target_mask = try extractAttributeSchemaTargets(
                                        source,
                                        file_id,
                                        token_buffer,
                                        cst_arena,
                                        attr_cur + 1,
                                        attr_end,
                                        diagnostic_sink,
                                    );
                                },
                            }
                        }
                        break;
                    }
                }
            }
            if (node.subtree_size > 1) {
                cursor += @as(usize, node.subtree_size) - 1;
            }
        }
    }

    if (has_retired_layout or has_retired_link) {
        if (diagnostic_sink) |sink| {
            try emitCoalescedRetiredHeaderAttrs(
                sink,
                interner,
                source,
                file_id,
                token_buffer,
                cst_arena,
                start_idx,
                end_idx,
                main_token,
                has_retired_layout,
                has_retired_link,
            );
        }
    }
    return meta;
}

/// Extracts `@overload`, `@must_use`, `@from`, and `#soa` flags from CST `.attribute` nodes inside `item_cst`.
pub fn extractItemAttributesAndVisibility(
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    item_cst: CstNodeIndex,
    main_token: TokenIndex,
) SymbolFlags {
    return extractItemHeaderMetadata(source, token_buffer, cst_arena, item_cst, main_token).flags;
}

/// Returns `true` if `item_cst` contains a direct leaf token of `target_kind`.
fn hasKeywordInCst(
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    item_cst: CstNodeIndex,
    target_kind: TokenKind,
) bool {
    if (item_cst.isNone() or item_cst.asInt() >= cst_arena.countNodes()) return false;
    const start_idx: usize = item_cst.asInt();
    const root_rec = cst_arena.getNode(item_cst);
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, root_rec.subtree_size), 1),
        cst_arena.countNodes(),
    );
    var cursor: usize = start_idx + 1;
    while (cursor < end_idx) : (cursor += 1) {
        const node = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
        const is_leaf = node.subtree_size <= 1 and !node.flags.is_bracketed;
        if (!is_leaf or node.flags.is_missing_or_injected or node.token.isNone()) continue;
        if (node.token.asInt() >= token_buffer.countTokens()) continue;
        if (token_buffer.getToken(node.token).kind == target_kind) return true;
    }
    return false;
}

/// Finds the primary declaration identifier token inside `item_cst` right after `main_token`.
pub fn findItemNameToken(
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    item_cst: CstNodeIndex,
    main_token: TokenIndex,
) TokenIndex {
    if (!main_token.isNone() and main_token.asInt() < token_buffer.countTokens()) {
        const main_kind = token_buffer.getToken(main_token).kind;
        if (main_kind == .kw_subscript or main_kind == .string_lit) return main_token;
    }
    if (item_cst.isNone() or item_cst.asInt() >= cst_arena.countNodes()) return main_token;
    const start_idx: usize = item_cst.asInt();
    const root_rec = cst_arena.getNode(item_cst);
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, root_rec.subtree_size), 1),
        cst_arena.countNodes(),
    );

    var cursor: usize = start_idx + 1;
    while (cursor < end_idx) : (cursor += 1) {
        const node = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
        if ((node.kind == .visibility_modifier or node.kind == .attribute or node.kind == .type_params) and
            node.subtree_size > 1)
        {
            cursor += @as(usize, node.subtree_size) - 1;
            continue;
        }
        const is_leaf = node.subtree_size <= 1 and !node.flags.is_bracketed;
        if (!is_leaf or node.flags.is_missing_or_injected or node.token.isNone()) continue;
        if (!main_token.isNone() and node.token.asInt() <= main_token.asInt()) continue;
        if (node.token.asInt() >= token_buffer.countTokens()) continue;

        const tok_kind = token_buffer.getToken(node.token).kind;
        if (tok_kind == .lbrace or tok_kind == .semi or tok_kind == .eq or
            tok_kind == .colon or tok_kind == .lparen or tok_kind == .lbracket)
        {
            break;
        }
        if (isIdentifierToken(tok_kind)) {
            return node.token;
        }
    }
    return main_token;
}

/// Extracts `FnParamSpec` zone (`/`, `*`), `var`, `@builder`, `@caller_location()`, and `...` metadata from `item_cst`.
pub fn extractFnParamSpecsFromItemCst(
    allocator: std.mem.Allocator,
    interner: *StringInterner,
    file_id: FileId,
    owner_def_id: DefId,
    item_cst: CstNodeIndex,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
) !ExtractedFnParams {
    var specs: std.ArrayListUnmanaged(FnParamSpec) = .empty;
    errdefer specs.deinit(allocator);
    var is_variadic = false;

    if (item_cst.isNone() or item_cst.asInt() >= cst_arena.countNodes()) {
        return .{ .specs = try specs.toOwnedSlice(allocator), .is_variadic = false };
    }
    const start_idx: usize = item_cst.asInt();
    const root_rec = cst_arena.getNode(item_cst);
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, root_rec.subtree_size), 1),
        cst_arena.countNodes(),
    );

    var cursor: usize = start_idx + 1;
    while (cursor < end_idx) : (cursor += 1) {
        const node = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
        if (node.kind == .block or node.kind == .fn_expr_body or
            node.kind == .where_clause or node.kind == .subscript_arm)
        {
            break;
        }
        if ((node.kind == .attribute or node.kind == .type_params or node.kind == .visibility_modifier) and
            node.subtree_size > 1)
        {
            cursor += @as(usize, node.subtree_size) - 1;
            continue;
        }
        if (node.kind != .param_list) continue;

        const plist_end = @min(cursor + @max(@as(usize, node.subtree_size), 1), end_idx);
        var is_in_keyword_only_zone = false;
        var child_cur: usize = cursor + 1;
        while (child_cur < plist_end) {
            const child = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(child_cur)));
            const child_end = @min(child_cur + @max(@as(usize, child.subtree_size), 1), plist_end);

            if (child.kind == .param_zone_sep) {
                var sep_cur = child_cur;
                while (sep_cur < child_end) : (sep_cur += 1) {
                    const sep_leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(sep_cur)));
                    if (sep_leaf.subtree_size > 1 or sep_leaf.token.isNone() or
                        sep_leaf.token.asInt() >= token_buffer.countTokens())
                    {
                        continue;
                    }
                    const sep_kind = token_buffer.getToken(sep_leaf.token).kind;
                    if (sep_kind == .slash) {
                        for (specs.items) |*prev_spec| {
                            if (!std.mem.eql(u8, prev_spec.name_text, "self")) {
                                prev_spec.is_positional_only = true;
                            }
                        }
                    } else if (sep_kind == .star) {
                        is_in_keyword_only_zone = true;
                    }
                }
                child_cur = child_end;
                continue;
            }

            const is_direct_dotdotdot = child.subtree_size <= 1 and !child.token.isNone() and
                child.token.asInt() < token_buffer.countTokens() and
                token_buffer.getToken(child.token).kind == .dotdotdot;
            if (child.kind == .variadic_param or is_direct_dotdotdot) {
                is_variadic = true;
                try specs.append(allocator, .{
                    .decl_file_id = file_id,
                    .owner_def_id = owner_def_id,
                    .is_variadic = true,
                });
                child_cur = child_end;
                continue;
            }

            if (child.kind == .fn_param) {
                var name_tok: TokenIndex = .none;
                var is_self_param = false;
                var is_local_var = false;
                var is_builder_param = false;
                var colon_pos: ?usize = null;

                var param_cur = child_cur + 1;
                while (param_cur < child_end) : (param_cur += 1) {
                    const sub = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(param_cur)));
                    if (sub.kind == .attribute) {
                        const attr_end = @min(param_cur + @max(@as(usize, sub.subtree_size), 1), child_end);
                        if (hasBuilderAttributeInCstRange(source, token_buffer, cst_arena, param_cur, attr_end)) {
                            is_builder_param = true;
                        }
                        if (sub.subtree_size > 1) param_cur += @as(usize, sub.subtree_size) - 1;
                        continue;
                    }
                    const is_leaf = sub.subtree_size <= 1 and !sub.flags.is_bracketed;
                    if (!is_leaf or sub.flags.is_missing_or_injected or sub.token.isNone() or
                        sub.token.asInt() >= token_buffer.countTokens())
                    {
                        continue;
                    }
                    const tok_kind = token_buffer.getToken(sub.token).kind;
                    if (tok_kind == .colon) {
                        colon_pos = param_cur;
                        break;
                    }
                    if (tok_kind == .kw_var) {
                        is_local_var = true;
                    } else if (name_tok.isNone() and
                        (isIdentifierToken(tok_kind) or tok_kind == .kw_self_val or tok_kind == .underscore))
                    {
                        name_tok = sub.token;
                        if (tok_kind == .kw_self_val) is_self_param = true;
                    }
                }

                var eq_pos: ?usize = null;
                var eq_scan = if (colon_pos) |col_idx| col_idx + 1 else child_cur + 1;
                while (eq_scan < child_end) {
                    const sub = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(eq_scan)));
                    const step: usize = @max(@as(usize, sub.subtree_size), 1);
                    if (sub.kind == .closure_type) {
                        if (hasBuilderAttributeInCstRange(source, token_buffer, cst_arena, eq_scan, eq_scan + step)) {
                            is_builder_param = true;
                        }
                    } else if (step == 1 and !sub.flags.is_bracketed and !sub.flags.is_missing_or_injected and
                        !sub.token.isNone() and sub.token.asInt() < token_buffer.countTokens() and
                        token_buffer.getToken(sub.token).kind == .eq)
                    {
                        eq_pos = eq_scan;
                        break;
                    }
                    eq_scan += step;
                }

                var is_caller_location_default = false;
                if (eq_pos) |eq_idx| {
                    var has_seen_at = false;
                    var def_cur = eq_idx + 1;
                    while (def_cur < child_end) : (def_cur += 1) {
                        const def_leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(def_cur)));
                        if (def_leaf.subtree_size > 1 or def_leaf.token.isNone() or
                            def_leaf.token.asInt() >= token_buffer.countTokens())
                        {
                            continue;
                        }
                        const def_kind = token_buffer.getToken(def_leaf.token).kind;
                        if (def_kind == .at) {
                            has_seen_at = true;
                        } else if (has_seen_at and isIdentifierToken(def_kind)) {
                            if (std.mem.eql(u8, extractTokenSlice(source, token_buffer, def_leaf.token), "caller_location")) {
                                is_caller_location_default = true;
                            }
                            break;
                        } else {
                            has_seen_at = false;
                        }
                    }
                }

                const param_lex = if (!name_tok.isNone())
                    extractTokenSlice(source, token_buffer, name_tok)
                else
                    "";
                const param_sym: SymbolId = if (param_lex.len > 0)
                    try interner.intern(param_lex)
                else
                    .empty;

                try specs.append(allocator, .{
                    .name = param_sym,
                    .name_text = if (param_sym != .empty) interner.get(param_sym) else "",
                    .has_default = (eq_pos != null),
                    .decl_file_id = file_id,
                    .owner_def_id = owner_def_id,
                    .is_keyword_only = (!is_self_param and is_in_keyword_only_zone),
                    .is_local_var = is_local_var,
                    .is_builder = is_builder_param,
                    .is_caller_location_default = is_caller_location_default,
                });
                child_cur = child_end;
                continue;
            }
            child_cur += 1;
        }
        break;
    }

    return .{
        .specs = try specs.toOwnedSlice(allocator),
        .is_variadic = is_variadic,
    };
}

/// Extracts `GenericParamSpec` entries (including `SE-10` generic defaults) from `.type_params` inside `item_cst`.
pub fn extractGenericParamSpecsFromItemCst(
    allocator: std.mem.Allocator,
    interner: *StringInterner,
    item_cst: CstNodeIndex,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
) ![]GenericParamSpec {
    var specs: std.ArrayListUnmanaged(GenericParamSpec) = .empty;
    errdefer specs.deinit(allocator);

    if (item_cst.isNone() or item_cst.asInt() >= cst_arena.countNodes()) {
        return specs.toOwnedSlice(allocator);
    }
    const start_idx: usize = item_cst.asInt();
    const root_rec = cst_arena.getNode(item_cst);
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, root_rec.subtree_size), 1),
        cst_arena.countNodes(),
    );

    var cursor: usize = start_idx + 1;
    while (cursor < end_idx) {
        const node = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
        if (node.kind == .param_list or node.kind == .where_clause or
            node.kind == .block or node.kind == .fn_expr_body or node.kind == .subscript_arm or
            node.kind == .trait_member or node.kind == .impl_member or
            node.kind == .struct_field or node.kind == .enum_variant)
        {
            break;
        }
        if (node.subtree_size <= 1 and !node.flags.is_bracketed and
            !node.flags.is_missing_or_injected and !node.token.isNone() and
            node.token.asInt() < token_buffer.countTokens() and
            token_buffer.getToken(node.token).kind == .lbrace)
        {
            break;
        }
        if ((node.kind == .attribute or node.kind == .visibility_modifier) and node.subtree_size > 1) {
            cursor += @max(@as(usize, node.subtree_size), 1);
            continue;
        }
        if (node.kind == .type_param) {
            const tp_end = @min(cursor + @max(@as(usize, node.subtree_size), 1), end_idx);
            var is_const_param = false;
            var is_inline_predicate = false;
            var name_tok: TokenIndex = .none;
            var has_default = false;
            var has_explicit_bound = false;
            var bracket_depth: u32 = 0;
            var paren_depth: u32 = 0;
            var default_hasher = std.hash.Wyhash.init(0x5345_3130_4445_4654);
            var default_leaf_count: u32 = 0;
            var single_default_tok: TokenIndex = .none;

            var tp_cur = cursor + 1;
            while (tp_cur < tp_end) : (tp_cur += 1) {
                const sub = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(tp_cur)));
                if (!has_default and !has_explicit_bound and sub.kind == .named_type) {
                    is_inline_predicate = true;
                    break;
                }
                const is_leaf = sub.subtree_size <= 1 and !sub.flags.is_bracketed;
                if (!is_leaf or sub.flags.is_missing_or_injected or sub.token.isNone() or
                    sub.token.asInt() >= token_buffer.countTokens())
                {
                    continue;
                }
                const tok_kind = token_buffer.getToken(sub.token).kind;
                if (!has_default) {
                    if (tok_kind == .lbracket) {
                        bracket_depth += 1;
                    } else if (tok_kind == .rbracket) {
                        bracket_depth -|= 1;
                    } else if (tok_kind == .lparen) {
                        paren_depth += 1;
                    } else if (tok_kind == .rparen) {
                        paren_depth -|= 1;
                    } else if (tok_kind == .eq and bracket_depth == 0 and paren_depth == 0) {
                        has_default = true;
                        continue;
                    } else if (bracket_depth == 0 and paren_depth == 0) {
                        if (!has_explicit_bound and (tok_kind == .kw_self_type or tok_kind == .dot)) {
                            is_inline_predicate = true;
                            break;
                        }
                        if (tok_kind == .kw_const) {
                            is_const_param = true;
                        } else if (tok_kind == .colon) {
                            has_explicit_bound = true;
                        } else if (!has_explicit_bound and name_tok.isNone() and isIdentifierToken(tok_kind)) {
                            name_tok = sub.token;
                        }
                    }
                } else {
                    const kind_tag: u8 = @backingInt(tok_kind);
                    default_hasher.update(&.{kind_tag});
                    const def_lex = extractTokenSlice(source, token_buffer, sub.token);
                    default_hasher.update(def_lex);
                    default_hasher.update(&.{0xFF});
                    default_leaf_count += 1;
                    if (default_leaf_count == 1) single_default_tok = sub.token;
                }
            }

            if (!is_inline_predicate and !name_tok.isNone()) {
                const name_lex = extractTokenSlice(source, token_buffer, name_tok);
                if (name_lex.len > 0) {
                    const name_sym = try interner.intern(name_lex);
                    var default_ty: TypeId = .err_ty;
                    var default_ty_sym: SymbolId = .empty;
                    if (has_default and !is_const_param and default_leaf_count == 1 and !single_default_tok.isNone()) {
                        const single_lex = extractTokenSlice(source, token_buffer, single_default_tok);
                        const single_kind = token_buffer.getToken(single_default_tok).kind;
                        if (BUILTIN_TYPE_AND_GROUP_MAP.get(single_lex)) |builtin_ty| {
                            default_ty = builtin_ty;
                        } else if (isIdentifierToken(single_kind)) {
                            default_ty_sym = try interner.intern(single_lex);
                        }
                    }
                    try specs.append(allocator, .{
                        .name = name_sym,
                        .name_text = interner.get(name_sym),
                        .is_const = is_const_param,
                        .has_default = has_default,
                        .has_explicit_bound = has_explicit_bound,
                        .default_type_id = default_ty,
                        .default_type_sym = default_ty_sym,
                        .default_syntax_hash = if (has_default) default_hasher.final() else 0,
                    });
                }
            }
            cursor = tp_end;
            continue;
        }
        cursor += 1;
    }

    return specs.toOwnedSlice(allocator);
}

/// Parses a `@cfg` unsigned integer literal (`32`, `64`, `16_u16`) without heap allocation.
fn extractCfgUnsignedInt(lexeme: []const u8) ?u64 {
    if (lexeme.len == 0) return null;
    var accum: u64 = 0;
    var has_digit = false;
    var i: usize = 0;
    while (i < lexeme.len) : (i += 1) {
        const byte_ch = lexeme[i];
        if (byte_ch == '_') continue;
        if (byte_ch == 'u' or byte_ch == 'i') break;
        if (byte_ch < '0' or byte_ch > '9') return null;
        has_digit = true;
        accum = std.math.mul(u64, accum, 10) catch return null;
        accum = std.math.add(u64, accum, byte_ch - '0') catch return null;
    }
    return if (has_digit) accum else null;
}

/// Emits an `E0435` (`e0435_invalid_cfg_predicate`) diagnostic when `diagnostic_sink` is active.
fn emitCfgPredicateDiagnostic(
    diagnostic_sink: ?*DiagnosticSink,
    span: Span,
    message: []const u8,
    primary_label: []const u8,
) !void {
    const sink = diagnostic_sink orelse return;
    const arena_alloc = sink.arena.asAllocator();
    const msg_owned = try arena_alloc.dupe(u8, message);
    const label_owned = try arena_alloc.dupe(u8, primary_label);
    const labels = [1]LabeledSpan{
        .{ .span = span, .label = label_owned, .style = .primary },
    };
    _ = try sink.emit(.{
        .code = .e0435_invalid_cfg_predicate,
        .severity = .err,
        .primary_span = span,
        .message = msg_owned,
        .labels = &labels,
    });
}

/// Validates `feat_name` against declared package features (`E0435`) and returns whether it is enabled.
fn evaluateCfgFeatureFlag(
    cfg_env: *const CfgEnv,
    feat_name: []const u8,
    span: Span,
    has_err: *bool,
    diagnostic_sink: ?*DiagnosticSink,
) !bool {
    var is_enabled = false;
    if (cfg_env.enabled_feature_set) |en_set| {
        is_enabled = en_set.contains(feat_name);
    }
    if (!is_enabled) {
        if (cfg_env.sym_table_features) |st_features| {
            if (st_features.isPackageFeatureEnabled(cfg_env.owner_pkg_id, feat_name)) {
                is_enabled = true;
            }
        }
    }

    var has_manifest = false;
    var is_declared = false;
    if (cfg_env.declared_feature_set) |decl_set| {
        has_manifest = true;
        is_declared = decl_set.contains(feat_name);
    } else if (cfg_env.sym_table_features) |st_features| {
        if (st_features.has_package_feature_manifest.contains(cfg_env.owner_pkg_id)) {
            has_manifest = true;
            is_declared = st_features.isPackageFeatureDeclared(cfg_env.owner_pkg_id, feat_name);
        }
    }

    if (has_manifest and !is_declared and !has_err.*) {
        has_err.* = true;
        if (diagnostic_sink) |sink| {
            const arena_alloc = sink.arena.asAllocator();
            const msg_owned = try std.fmt.allocPrint(
                arena_alloc,
                "undeclared feature `{s}` in `@cfg(…)` predicate",
                .{feat_name},
            );
            const labels = [1]LabeledSpan{
                .{
                    .span = span,
                    .label = "feature is not declared in package `[features]`",
                    .style = .primary,
                },
            };
            _ = try sink.emit(.{
                .code = DiagnosticCode.e0435_unknown_cfg_feature,
                .severity = .err,
                .primary_span = span,
                .message = msg_owned,
                .labels = &labels,
            });
        }
    }
    return is_enabled;
}

/// Evaluates a single `.attribute` CST range `[attr_start .. attr_end)` if it is `@cfg(…)`.
fn evaluateSingleCfgAttrRangeWithEnv(
    cfg_env: *const CfgEnv,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    attr_start: usize,
    attr_end: usize,
    diagnostic_sink: ?*DiagnosticSink,
) anyerror!bool {
    var tokens: [128]TokenIndex = undefined;
    var tok_count: usize = 0;
    var attr_name_tok: TokenIndex = .none;
    var has_seen_lparen = false;
    var paren_depth: u32 = 0;

    var cur = attr_start + 1;
    while (cur < attr_end) : (cur += 1) {
        const leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cur)));
        if (leaf.subtree_size > 1 or leaf.flags.is_missing_or_injected or
            leaf.token.isNone() or leaf.token.asInt() >= token_buffer.countTokens())
        {
            continue;
        }
        const tok = leaf.token;
        const kind = token_buffer.getToken(tok).kind;
        if (kind == .at) continue;
        if (attr_name_tok.isNone()) {
            attr_name_tok = tok;
            if (!std.mem.eql(u8, extractTokenSlice(source, token_buffer, tok), "cfg")) return true;
            continue;
        }
        if (!has_seen_lparen) {
            if (kind == .lparen) {
                has_seen_lparen = true;
                paren_depth = 1;
            }
            continue;
        }
        if (kind == .lparen) {
            paren_depth += 1;
        } else if (kind == .rparen) {
            if (paren_depth == 1) {
                paren_depth = 0;
                break;
            }
            if (paren_depth > 0) paren_depth -= 1;
        }
        if (tok_count < tokens.len) {
            tokens[tok_count] = tok;
            tok_count += 1;
        }
    }

    const attr_span = if (!attr_name_tok.isNone())
        token_buffer.getTokenSpan(file_id, attr_name_tok)
    else
        Span.init(file_id, 0, 0);

    return evaluateCfgTokenSliceWithEnv(
        cfg_env,
        file_id,
        source,
        token_buffer,
        tokens[0..tok_count],
        has_seen_lparen,
        attr_span,
        diagnostic_sink,
    );
}

/// Evaluates a pre-extracted slice of `@cfg(…)` predicate tokens against `cfg_env` (`SE-18`, `SW-029`).
pub fn evaluateCfgTokenSliceWithEnv(
    cfg_env: *const CfgEnv,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    tokens: []const TokenIndex,
    has_seen_lparen: bool,
    fallback_span: Span,
    diagnostic_sink: ?*DiagnosticSink,
) anyerror!bool {
    if (!has_seen_lparen or tokens.len == 0) {
        try emitCfgPredicateDiagnostic(
            diagnostic_sink,
            fallback_span,
            "`@cfg(…)` requires a non-empty boolean target or feature predicate",
            "expected `@cfg(…)` boolean predicate",
        );
        return true;
    }

    var stack_buf: [4096]u8 = undefined;
    var fba = std.heap.FixedBufferAllocator.init(&stack_buf);
    var local_enabled_set: std.StringHashMapUnmanaged(void) = .empty;
    var local_declared_set: std.StringHashMapUnmanaged(void) = .empty;
    var indexed_env = cfg_env.*;
    if (indexed_env.enabled_feature_set == null and indexed_env.enabled_features.len > 0) {
        const fba_alloc = fba.allocator();
        for (indexed_env.enabled_features) |en_feat| {
            local_enabled_set.put(fba_alloc, en_feat, {}) catch break;
        }
        indexed_env.enabled_feature_set = &local_enabled_set;
    }
    if (indexed_env.declared_feature_set == null) {
        if (indexed_env.declared_features) |decl_feats| {
            const fba_alloc = fba.allocator();
            for (decl_feats) |decl_feat| {
                local_declared_set.put(fba_alloc, decl_feat, {}) catch break;
            }
            indexed_env.declared_feature_set = &local_declared_set;
        }
    }

    var pos: usize = 0;
    var has_cfg_err = false;
    const result = try parseCfgOrExprWithEnv(
        &indexed_env,
        file_id,
        source,
        token_buffer,
        tokens,
        &pos,
        &has_cfg_err,
        diagnostic_sink,
    );
    if (!has_cfg_err and pos + 1 == tokens.len and
        token_buffer.getToken(tokens[pos]).kind == .comma)
    {
        pos += 1;
    }
    if (!has_cfg_err and pos < tokens.len) {
        try emitCfgPredicateDiagnostic(
            diagnostic_sink,
            token_buffer.getTokenSpan(file_id, tokens[pos]),
            "unexpected trailing token in `@cfg(…)` predicate",
            "invalid token in `@cfg` expression",
        );
        return true;
    }
    return if (has_cfg_err) true else result;
}

/// Parses `OrExpr = AndExpr { "or" AndExpr }` inside `@cfg(…)` (`SE-18`).
fn parseCfgOrExprWithEnv(
    cfg_env: *const CfgEnv,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    tokens: []const TokenIndex,
    pos: *usize,
    has_err: *bool,
    diagnostic_sink: ?*DiagnosticSink,
) anyerror!bool {
    var lhs = try parseCfgAndExprWithEnv(
        cfg_env,
        file_id,
        source,
        token_buffer,
        tokens,
        pos,
        has_err,
        diagnostic_sink,
    );
    while (pos.* < tokens.len) {
        const tok = tokens[pos.*];
        const kind = token_buffer.getToken(tok).kind;
        if (kind == .kw_or) {
            pos.* += 1;
            const rhs = try parseCfgAndExprWithEnv(
                cfg_env,
                file_id,
                source,
                token_buffer,
                tokens,
                pos,
                has_err,
                diagnostic_sink,
            );
            lhs = lhs or rhs;
        } else if (kind == .pipepipe) {
            if (!has_err.*) {
                has_err.* = true;
                try emitCfgPredicateDiagnostic(
                    diagnostic_sink,
                    token_buffer.getTokenSpan(file_id, tok),
                    "`||` is retired in `@cfg(…)`; write `or` instead",
                    "use `or` in `@cfg` predicate",
                );
            }
            pos.* += 1;
            const rhs = try parseCfgAndExprWithEnv(
                cfg_env,
                file_id,
                source,
                token_buffer,
                tokens,
                pos,
                has_err,
                diagnostic_sink,
            );
            lhs = lhs or rhs;
        } else {
            break;
        }
    }
    return lhs;
}

/// Parses `AndExpr = UnaryExpr { "and" UnaryExpr }` inside `@cfg(…)` (`SE-18`).
fn parseCfgAndExprWithEnv(
    cfg_env: *const CfgEnv,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    tokens: []const TokenIndex,
    pos: *usize,
    has_err: *bool,
    diagnostic_sink: ?*DiagnosticSink,
) anyerror!bool {
    var lhs = try parseCfgUnaryExprWithEnv(
        cfg_env,
        file_id,
        source,
        token_buffer,
        tokens,
        pos,
        has_err,
        diagnostic_sink,
    );
    while (pos.* < tokens.len) {
        const tok = tokens[pos.*];
        const kind = token_buffer.getToken(tok).kind;
        if (kind == .kw_and) {
            pos.* += 1;
            const rhs = try parseCfgUnaryExprWithEnv(
                cfg_env,
                file_id,
                source,
                token_buffer,
                tokens,
                pos,
                has_err,
                diagnostic_sink,
            );
            lhs = lhs and rhs;
        } else if (kind == .amp and pos.* + 1 < tokens.len and
            token_buffer.getToken(tokens[pos.* + 1]).kind == .amp)
        {
            if (!has_err.*) {
                has_err.* = true;
                try emitCfgPredicateDiagnostic(
                    diagnostic_sink,
                    token_buffer.getTokenSpan(file_id, tok),
                    "`&&` is retired in `@cfg(…)`; write `and` instead",
                    "use `and` in `@cfg` predicate",
                );
            }
            pos.* += 2;
            const rhs = try parseCfgUnaryExprWithEnv(
                cfg_env,
                file_id,
                source,
                token_buffer,
                tokens,
                pos,
                has_err,
                diagnostic_sink,
            );
            lhs = lhs and rhs;
        } else {
            break;
        }
    }
    return lhs;
}

/// Parses `UnaryExpr = "not" UnaryExpr | AtomExpr` inside `@cfg(…)` (`SE-18`).
fn parseCfgUnaryExprWithEnv(
    cfg_env: *const CfgEnv,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    tokens: []const TokenIndex,
    pos: *usize,
    has_err: *bool,
    diagnostic_sink: ?*DiagnosticSink,
) anyerror!bool {
    if (pos.* >= tokens.len) {
        has_err.* = true;
        return true;
    }
    const tok = tokens[pos.*];
    const kind = token_buffer.getToken(tok).kind;
    if (kind == .kw_not) {
        pos.* += 1;
        return !(try parseCfgUnaryExprWithEnv(
            cfg_env,
            file_id,
            source,
            token_buffer,
            tokens,
            pos,
            has_err,
            diagnostic_sink,
        ));
    }
    if (kind == .bang) {
        if (!has_err.*) {
            has_err.* = true;
            try emitCfgPredicateDiagnostic(
                diagnostic_sink,
                token_buffer.getTokenSpan(file_id, tok),
                "`!` negation is retired in `@cfg(…)`; write `not` instead",
                "use `not` in `@cfg` predicate",
            );
        }
        pos.* += 1;
        return !(try parseCfgUnaryExprWithEnv(
            cfg_env,
            file_id,
            source,
            token_buffer,
            tokens,
            pos,
            has_err,
            diagnostic_sink,
        ));
    }
    return parseCfgAtomExprWithEnv(
        cfg_env,
        file_id,
        source,
        token_buffer,
        tokens,
        pos,
        has_err,
        diagnostic_sink,
    );
}

/// Parses a primary `@cfg` predicate (`target.os == …`, `target.os is (…)`, `cfg.feature.<name>`, `debug`, `test`).
fn parseCfgAtomExprWithEnv(
    cfg_env: *const CfgEnv,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    tokens: []const TokenIndex,
    pos: *usize,
    has_err: *bool,
    diagnostic_sink: ?*DiagnosticSink,
) anyerror!bool {
    if (pos.* >= tokens.len) {
        has_err.* = true;
        return true;
    }
    const start_tok = tokens[pos.*];
    const start_kind = token_buffer.getToken(start_tok).kind;
    const start_span = token_buffer.getTokenSpan(file_id, start_tok);

    if (start_kind == .lparen) {
        pos.* += 1;
        const inner = try parseCfgOrExprWithEnv(
            cfg_env,
            file_id,
            source,
            token_buffer,
            tokens,
            pos,
            has_err,
            diagnostic_sink,
        );
        if (pos.* < tokens.len and token_buffer.getToken(tokens[pos.*]).kind == .rparen) {
            pos.* += 1;
        } else if (!has_err.*) {
            has_err.* = true;
            try emitCfgPredicateDiagnostic(
                diagnostic_sink,
                start_span,
                "unclosed `(` in `@cfg(…)` predicate",
                "missing `)` in `@cfg` predicate",
            );
        }
        return inner;
    }
    if (start_kind == .kw_true) {
        pos.* += 1;
        return true;
    }
    if (start_kind == .kw_false) {
        pos.* += 1;
        return false;
    }

    var segs: [4][]const u8 = undefined;
    var seg_spans: [4]Span = undefined;
    var seg_count: usize = 0;
    if (isIdentifierToken(start_kind) or start_kind == .kw_pub or start_kind == .prim_type) {
        segs[0] = extractTokenSlice(source, token_buffer, start_tok);
        seg_spans[0] = start_span;
        seg_count = 1;
        pos.* += 1;
        while (seg_count < segs.len and pos.* + 1 < tokens.len and
            token_buffer.getToken(tokens[pos.*]).kind == .dot)
        {
            const next_tok = tokens[pos.* + 1];
            const next_kind = token_buffer.getToken(next_tok).kind;
            if (!isIdentifierToken(next_kind)) break;
            segs[seg_count] = extractTokenSlice(source, token_buffer, next_tok);
            seg_spans[seg_count] = token_buffer.getTokenSpan(file_id, next_tok);
            seg_count += 1;
            pos.* += 2;
        }
    } else {
        if (!has_err.*) {
            has_err.* = true;
            try emitCfgPredicateDiagnostic(
                diagnostic_sink,
                start_span,
                "invalid expression in `@cfg(…)` predicate",
                "expected `@cfg` key (`os`, `arch`, `abi`, `endian`, `ptr_width`, `debug`, `test`, or `feature`)",
            );
        }
        pos.* += 1;
        return true;
    }

    var eff_segs: []const []const u8 = segs[0..seg_count];
    var eff_spans: []const Span = seg_spans[0..seg_count];
    if (eff_segs.len >= 2 and std.mem.eql(u8, eff_segs[0], "core")) {
        eff_segs = eff_segs[1..];
        eff_spans = eff_spans[1..];
    }
    if (eff_segs.len >= 2 and (std.mem.eql(u8, eff_segs[0], "target") or std.mem.eql(u8, eff_segs[0], "cfg"))) {
        eff_segs = eff_segs[1..];
        eff_spans = eff_spans[1..];
    }

    if (eff_segs.len == 2 and std.mem.eql(u8, eff_segs[0], "feature")) {
        return evaluateCfgFeatureFlag(cfg_env, eff_segs[1], eff_spans[1], has_err, diagnostic_sink);
    }
    if (eff_segs.len != 1) {
        if (!has_err.*) {
            has_err.* = true;
            try emitCfgPredicateDiagnostic(
                diagnostic_sink,
                start_span,
                "unknown target or configuration path in `@cfg(…)` predicate",
                "unknown `@cfg` path",
            );
        }
        return true;
    }

    const key = eff_segs[0];

    if (std.mem.eql(u8, key, "feature")) {
        if (pos.* + 2 < tokens.len and
            token_buffer.getToken(tokens[pos.*]).kind == .lparen and
            token_buffer.getToken(tokens[pos.* + 1]).kind == .string_lit and
            token_buffer.getToken(tokens[pos.* + 2]).kind == .rparen)
        {
            const lit_tok = tokens[pos.* + 1];
            const raw_lit = extractTokenSlice(source, token_buffer, lit_tok);
            pos.* += 3;
            const feat_name = if (raw_lit.len >= 2) raw_lit[1 .. raw_lit.len - 1] else "";
            return evaluateCfgFeatureFlag(
                cfg_env,
                feat_name,
                token_buffer.getTokenSpan(file_id, lit_tok),
                has_err,
                diagnostic_sink,
            );
        }
        if (!has_err.*) {
            has_err.* = true;
            try emitCfgPredicateDiagnostic(
                diagnostic_sink,
                start_span,
                "`feature(…)` in `@cfg` requires a single string literal argument (`feature(\"name\")`)",
                "invalid `feature(…)` syntax in `@cfg`",
            );
        }
        return true;
    }
    if (std.mem.eql(u8, key, "cpu_has")) {
        if (pos.* + 2 < tokens.len and
            token_buffer.getToken(tokens[pos.*]).kind == .lparen and
            token_buffer.getToken(tokens[pos.* + 1]).kind == .string_lit and
            token_buffer.getToken(tokens[pos.* + 2]).kind == .rparen)
        {
            const raw_cpu_lit = extractTokenSlice(source, token_buffer, tokens[pos.* + 1]);
            pos.* += 3;
            const cpu_feat = if (raw_cpu_lit.len >= 2) raw_cpu_lit[1 .. raw_cpu_lit.len - 1] else "";
            for (cfg_env.enabled_cpu_features) |enabled_cpu| {
                if (std.mem.eql(u8, enabled_cpu, cpu_feat)) return true;
            }
            return false;
        }
        if (pos.* < tokens.len and token_buffer.getToken(tokens[pos.*]).kind == .lparen) {
            var depth: u32 = 1;
            pos.* += 1;
            while (pos.* < tokens.len and depth > 0) : (pos.* += 1) {
                const tok_kind = token_buffer.getToken(tokens[pos.*]).kind;
                if (tok_kind == .lparen) {
                    depth += 1;
                } else if (tok_kind == .rparen) {
                    depth -= 1;
                }
            }
            return false;
        }
    }

    if (std.mem.eql(u8, key, "debug") or std.mem.eql(u8, key, "test") or
        std.mem.eql(u8, key, "test_mode") or std.mem.eql(u8, key, "sim_mode") or
        std.mem.eql(u8, key, "fuzz_mode"))
    {
        const flag_val = if (std.mem.eql(u8, key, "debug"))
            cfg_env.is_debug
        else if (std.mem.eql(u8, key, "test") or std.mem.eql(u8, key, "test_mode"))
            cfg_env.is_test_mode
        else if (std.mem.eql(u8, key, "sim_mode"))
            cfg_env.is_sim_mode
        else if (std.mem.eql(u8, key, "fuzz_mode"))
            cfg_env.is_fuzz_mode
        else
            false;

        if (pos.* < tokens.len) {
            const op_kind = token_buffer.getToken(tokens[pos.*]).kind;
            if (op_kind == .eqeq or op_kind == .bang_eq) {
                pos.* += 1;
                if (pos.* < tokens.len) {
                    const rhs_kind = token_buffer.getToken(tokens[pos.*]).kind;
                    if (rhs_kind == .kw_true or rhs_kind == .kw_false) {
                        pos.* += 1;
                        const rhs_bool = (rhs_kind == .kw_true);
                        return if (op_kind == .eqeq) flag_val == rhs_bool else flag_val != rhs_bool;
                    }
                }
                if (!has_err.*) {
                    has_err.* = true;
                    try emitCfgPredicateDiagnostic(
                        diagnostic_sink,
                        start_span,
                        "boolean `@cfg` flag can only be compared against `true` or `false`",
                        "expected `true` or `false`",
                    );
                }
                return true;
            }
        }
        return flag_val;
    }

    if (std.mem.eql(u8, key, "ptr_width")) {
        if (pos.* + 1 < tokens.len) {
            const op_kind = token_buffer.getToken(tokens[pos.*]).kind;
            const val_tok = tokens[pos.* + 1];
            if ((op_kind == .eqeq or op_kind == .bang_eq) and
                token_buffer.getToken(val_tok).kind == .int_lit)
            {
                const lex = extractTokenSlice(source, token_buffer, val_tok);
                pos.* += 2;
                if (extractCfgUnsignedInt(lex)) |parsed_val| {
                    const is_eq = (parsed_val == @as(u64, cfg_env.ptr_width));
                    return if (op_kind == .eqeq) is_eq else !is_eq;
                }
            }
        }
        if (!has_err.*) {
            has_err.* = true;
            try emitCfgPredicateDiagnostic(
                diagnostic_sink,
                start_span,
                "`ptr_width` in `@cfg` requires `==` or `!=` with an integer literal (`32` or `64`)",
                "expected `ptr_width == 64` or `ptr_width == 32`",
            );
        }
        return true;
    }

    if (std.mem.eql(u8, key, "os") or std.mem.eql(u8, key, "arch") or
        std.mem.eql(u8, key, "abi") or std.mem.eql(u8, key, "endian"))
    {
        if (pos.* < tokens.len) {
            const op_kind = token_buffer.getToken(tokens[pos.*]).kind;
            if (op_kind == .eqeq or op_kind == .bang_eq) {
                pos.* += 1;
                const matched = try matchCfgSingleTargetValueWithEnv(
                    cfg_env,
                    file_id,
                    source,
                    token_buffer,
                    key,
                    tokens,
                    pos,
                    has_err,
                    start_span,
                    diagnostic_sink,
                );
                return if (op_kind == .eqeq) matched else !matched;
            }
            if (op_kind == .kw_is) {
                pos.* += 1;
                var is_negated = false;
                if (pos.* < tokens.len and token_buffer.getToken(tokens[pos.*]).kind == .kw_not) {
                    is_negated = true;
                    pos.* += 1;
                }
                const has_paren = pos.* < tokens.len and token_buffer.getToken(tokens[pos.*]).kind == .lparen;
                if (has_paren) pos.* += 1;
                var has_any_matched = false;
                while (pos.* < tokens.len) {
                    if (try matchCfgSingleTargetValueWithEnv(
                        cfg_env,
                        file_id,
                        source,
                        token_buffer,
                        key,
                        tokens,
                        pos,
                        has_err,
                        start_span,
                        diagnostic_sink,
                    )) {
                        has_any_matched = true;
                    }
                    if (pos.* < tokens.len and token_buffer.getToken(tokens[pos.*]).kind == .pipe) {
                        pos.* += 1;
                    } else {
                        break;
                    }
                }
                if (has_paren and pos.* < tokens.len and
                    token_buffer.getToken(tokens[pos.*]).kind == .rparen)
                {
                    pos.* += 1;
                }
                return if (is_negated) !has_any_matched else has_any_matched;
            }
        }
        if (!has_err.*) {
            has_err.* = true;
            try emitCfgPredicateDiagnostic(
                diagnostic_sink,
                start_span,
                "`@cfg` target property requires `==`, `!=`, or `is` comparison",
                "expected `==`, `!=`, or `is` after target property",
            );
        }
        return true;
    }

    if (!has_err.*) {
        has_err.* = true;
        var msg_buf: [160]u8 = undefined;
        const msg = std.fmt.bufPrint(
            &msg_buf,
            "unknown `@cfg` predicate key `{s}`",
            .{key},
        ) catch "unknown `@cfg` predicate key";
        try emitCfgPredicateDiagnostic(
            diagnostic_sink,
            start_span,
            msg,
            "unknown `@cfg` key; expected `os`, `arch`, `abi`, `endian`, `ptr_width`, `debug`, `test`, or `feature`",
        );
    }
    return true;
}

/// Matches one string literal (`"linux"`) or contextual variant (`.Linux`) against `cfg_env` for `key`.
fn matchCfgSingleTargetValueWithEnv(
    cfg_env: *const CfgEnv,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    key: []const u8,
    tokens: []const TokenIndex,
    pos: *usize,
    has_err: *bool,
    fallback_span: Span,
    diagnostic_sink: ?*DiagnosticSink,
) anyerror!bool {
    if (pos.* >= tokens.len) {
        if (!has_err.*) {
            has_err.* = true;
            try emitCfgPredicateDiagnostic(
                diagnostic_sink,
                fallback_span,
                "missing target value in `@cfg` comparison",
                "expected string literal or enum variant",
            );
        }
        return false;
    }
    var raw_val: []const u8 = "";
    const tok = tokens[pos.*];
    const kind = token_buffer.getToken(tok).kind;
    const val_span = token_buffer.getTokenSpan(file_id, tok);
    if (kind == .string_lit) {
        const lit = extractTokenSlice(source, token_buffer, tok);
        raw_val = if (lit.len >= 2) lit[1 .. lit.len - 1] else "";
        pos.* += 1;
    } else if (kind == .dot and pos.* + 1 < tokens.len and
        isIdentifierToken(token_buffer.getToken(tokens[pos.* + 1]).kind))
    {
        raw_val = extractTokenSlice(source, token_buffer, tokens[pos.* + 1]);
        pos.* += 2;
    } else {
        if (!has_err.*) {
            has_err.* = true;
            try emitCfgPredicateDiagnostic(
                diagnostic_sink,
                val_span,
                "`@cfg` target comparison requires a string literal or `.Variant`",
                "invalid `@cfg` target value",
            );
        }
        pos.* += 1;
        return false;
    }

    if (std.mem.eql(u8, key, "os")) {
        if (std.ascii.eqlIgnoreCase(raw_val, "linux")) return cfg_env.os == .linux;
        if (std.ascii.eqlIgnoreCase(raw_val, "windows")) return cfg_env.os == .windows;
        if (std.ascii.eqlIgnoreCase(raw_val, "macos")) return cfg_env.os == .macos;
        if (std.ascii.eqlIgnoreCase(raw_val, "wasi")) return cfg_env.os == .wasi;
        if (std.ascii.eqlIgnoreCase(raw_val, "freestanding")) return cfg_env.os == .freestanding;
    } else if (std.mem.eql(u8, key, "arch")) {
        if (std.ascii.eqlIgnoreCase(raw_val, "x86_64")) return cfg_env.arch == .x86_64;
        if (std.ascii.eqlIgnoreCase(raw_val, "aarch64")) return cfg_env.arch == .aarch64;
        if (std.ascii.eqlIgnoreCase(raw_val, "riscv64")) return cfg_env.arch == .riscv64;
        if (std.ascii.eqlIgnoreCase(raw_val, "wasm32")) return cfg_env.arch == .wasm32;
    } else if (std.mem.eql(u8, key, "abi")) {
        if (std.ascii.eqlIgnoreCase(raw_val, "gnu")) return cfg_env.abi == .gnu;
        if (std.ascii.eqlIgnoreCase(raw_val, "musl")) return cfg_env.abi == .musl;
        if (std.ascii.eqlIgnoreCase(raw_val, "msvc")) return cfg_env.abi == .msvc;
        if (std.ascii.eqlIgnoreCase(raw_val, "apple")) return cfg_env.abi == .apple;
        if (std.ascii.eqlIgnoreCase(raw_val, "wasi")) return cfg_env.abi == .wasi;
        if (std.ascii.eqlIgnoreCase(raw_val, "none")) return cfg_env.abi == .none;
    } else if (std.mem.eql(u8, key, "endian")) {
        if (std.ascii.eqlIgnoreCase(raw_val, "little")) return cfg_env.endian == .little;
        if (std.ascii.eqlIgnoreCase(raw_val, "big")) return cfg_env.endian == .big;
    }

    if (!has_err.*) {
        has_err.* = true;
        var msg_buf: [160]u8 = undefined;
        const msg = std.fmt.bufPrint(
            &msg_buf,
            "unknown `{s}` target value `{s}` in `@cfg(…)`",
            .{ key, raw_val },
        ) catch "unknown target value in `@cfg(…)`";
        try emitCfgPredicateDiagnostic(
            diagnostic_sink,
            val_span,
            msg,
            "unrecognized target value for `@cfg` key",
        );
    }
    return false;
}

/// Emits `E0423` (`e0423_invalid_bitfield_or_enum_cast`) when retired `@repr(Int)` is written on an `enum` (`ADR-22D`).
fn emitRetiredEnumReprIntDiagnostic(
    sink: *DiagnosticSink,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    enum_name: []const u8,
    repr_int_token: TokenIndex,
) !void {
    if (repr_int_token.isNone() or repr_int_token.asInt() >= token_buffer.countTokens()) return;
    const repr_span = token_buffer.getTokenSpan(file_id, repr_int_token);
    const int_lex = extractTokenSlice(source, token_buffer, repr_int_token);
    const arena_alloc = sink.arena.asAllocator();
    const main_msg = try std.fmt.allocPrint(
        arena_alloc,
        "`@repr({s})` on `enum {s}` has been retired; specify the backing integer inline as `enum {s}: {s}`",
        .{ int_lex, enum_name, enum_name, int_lex },
    );
    const label_msg = try std.fmt.allocPrint(
        arena_alloc,
        "retired `@repr({s})` on `enum`; write `enum {s}: {s}` instead",
        .{ int_lex, enum_name, int_lex },
    );
    const labels = [1]LabeledSpan{
        .{ .span = repr_span, .label = label_msg, .style = .primary },
    };
    const notes = [1][]const u8{
        "help: integer-backed enums declare `: Int` on the header (`@repr(C)` remains valid for C ABI enums)",
    };
    _ = try sink.emit(.{
        .code = .e0423_invalid_bitfield_or_enum_cast,
        .severity = .err,
        .primary_span = repr_span,
        .message = main_msg,
        .labels = &labels,
        .notes = &notes,
    });
}

/// Removes parser `W0201` `PascalCase` warnings on the 13 canonical C primitive type aliases (`c_char`..`c_void`).
pub fn suppressCPrimitiveTypeCasingWarnings(
    diagnostic_sink: ?*DiagnosticSink,
    file_id: FileId,
    source: []const u8,
) void {
    const sink = diagnostic_sink orelse return;
    if (file_id.isNone()) return;
    var write_idx: usize = 0;
    for (sink.diagnostics.items) |diag_item| {
        var is_exempt_c_alias = false;
        if (diag_item.code == .w0201_non_canonical_identifier_case and
            diag_item.primary_span.file_id == file_id and
            diag_item.primary_span.start_byte < diag_item.primary_span.end_byte and
            diag_item.primary_span.end_byte <= source.len)
        {
            const is_pascal_expectation = if (diag_item.labels.len > 0)
                std.mem.indexOf(u8, diag_item.labels[0].label, "PascalCase") != null
            else
                true;
            if (is_pascal_expectation) {
                const span_lexeme = source[diag_item.primary_span.start_byte..diag_item.primary_span.end_byte];
                is_exempt_c_alias = C_PRIMITIVE_TYPE_ALIAS_MAP.has(span_lexeme);
            }
        }
        if (is_exempt_c_alias) {
            if (diag_item.severity == .warning) {
                sink.warning_count -|= 1;
            } else if (diag_item.severity == .err) {
                sink.error_count -|= 1;
                if (sink.error_count < sink.max_errors) {
                    sink.has_reached_limit = false;
                }
            }
        } else {
            sink.diagnostics.items[write_idx] = diag_item;
            write_idx += 1;
        }
    }
    sink.diagnostics.items.len = write_idx;
}

/// Enforces `DR-17` pre-`@cfg` sandbox and package hygiene (`E0327`, `E0218`, `E0013`) across all CST nodes.
pub fn enforceExternalPackageCstHygiene(
    sym_table: *const SymbolTable,
    interner: *StringInterner,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    diagnostic_sink: ?*DiagnosticSink,
) !void {
    const is_external_pkg = sym_table.getFilePackageId(file_id).asInt() >= 2;
    const is_stdlib_privileged = sym_table.isCoreAllowedForFile(file_id);
    if (is_stdlib_privileged and !is_external_pkg) return;
    const sink = diagnostic_sink orelse return;
    const file_cfg = sym_table.resolveCfgEnvForFile(file_id);
    const total_nodes = cst_arena.countNodes();
    const total_tokens = token_buffer.countTokens();

    var cursor: usize = 0;
    while (cursor < total_nodes) : (cursor += 1) {
        const node_idx = CstNodeIndex.fromInt(@intCast(cursor));
        const node = cst_arena.getNode(node_idx);

        if (node.kind == .attribute) {
            const attr_end = @min(cursor + @max(@as(usize, node.subtree_size), 1), total_nodes);
            var attr_cur = cursor + 1;
            while (attr_cur < attr_end) : (attr_cur += 1) {
                const leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(attr_cur)));
                if (leaf.subtree_size > 1 or leaf.flags.is_missing_or_injected or
                    leaf.token.isNone() or leaf.token.asInt() >= total_tokens)
                {
                    continue;
                }
                const tok_kind = token_buffer.getToken(leaf.token).kind;
                if (tok_kind == .at) continue;
                if (isIdentifierToken(tok_kind)) {
                    const attr_name = extractTokenSlice(source, token_buffer, leaf.token);
                    if (is_external_pkg and FORBIDDEN_EXTERNAL_PKG_ATTR_MAP.has(attr_name)) {
                        const attr_span = token_buffer.getTokenSpan(file_id, leaf.token);
                        if (!hasDiagnosticAtSpan(sink, .e0327_forbidden_sandbox_bypass_attribute, attr_span)) {
                            const arena_alloc = sink.arena.asAllocator();
                            const msg = try std.fmt.allocPrint(
                                arena_alloc,
                                "forbidden sandbox-bypass attribute `@{s}` inside external package",
                                .{attr_name},
                            );
                            const labels = [1]LabeledSpan{.{
                                .span = attr_span,
                                .label = "privileged capability/linker attribute is forbidden in external dependencies",
                                .style = .primary,
                            }};
                            _ = try sink.emit(.{
                                .code = .e0327_forbidden_sandbox_bypass_attribute,
                                .severity = .err,
                                .primary_span = attr_span,
                                .message = msg,
                                .labels = &labels,
                            });
                        }
                    } else if (std.mem.eql(u8, attr_name, "link") or std.mem.eql(u8, attr_name, "link_section")) {
                        // Enforce `E0327` on `@link(section=…)` in external packages AND forbidden loader/TLS sections everywhere:
                        const is_standalone_sec = std.mem.eql(u8, attr_name, "link_section");
                        var link_depth: u32 = 0;
                        var is_in_sec_val = is_standalone_sec;
                        var link_scan = attr_cur + 1;
                        while (link_scan < attr_end) : (link_scan += 1) {
                            const sub_leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(link_scan)));
                            if (sub_leaf.subtree_size > 1 or sub_leaf.flags.is_missing_or_injected or
                                sub_leaf.token.isNone() or sub_leaf.token.asInt() >= total_tokens)
                            {
                                continue;
                            }
                            const sub_kind = token_buffer.getToken(sub_leaf.token).kind;
                            if (sub_kind == .lparen) {
                                link_depth += 1;
                                continue;
                            } else if (sub_kind == .rparen) {
                                if (link_depth <= 1) break;
                                link_depth -= 1;
                                continue;
                            } else if (link_depth != 1) {
                                continue;
                            } else if (sub_kind == .comma) {
                                is_in_sec_val = false;
                                continue;
                            }
                            if (!is_standalone_sec and !is_in_sec_val and isIdentifierToken(sub_kind)) {
                                const key_lex = extractTokenSlice(source, token_buffer, sub_leaf.token);
                                const next_tok = peekNextAttrLeafToken(token_buffer, cst_arena, link_scan + 1, attr_end);
                                const next_kind: TokenKind = if (!next_tok.isNone()) token_buffer.getToken(next_tok).kind else .eof;
                                if (std.mem.eql(u8, key_lex, "section") and (next_kind == .colon or next_kind == .eq)) {
                                    is_in_sec_val = true;
                                    if (is_external_pkg) {
                                        const sec_key_span = token_buffer.getTokenSpan(file_id, sub_leaf.token);
                                        if (!hasDiagnosticAtSpan(sink, .e0327_forbidden_sandbox_bypass_attribute, sec_key_span)) {
                                            const labels = [1]LabeledSpan{.{
                                                .span = sec_key_span,
                                                .label = "privileged custom object section is forbidden in external dependencies",
                                                .style = .primary,
                                            }};
                                            _ = try sink.emit(.{
                                                .code = .e0327_forbidden_sandbox_bypass_attribute,
                                                .severity = .err,
                                                .primary_span = sec_key_span,
                                                .message = "forbidden sandbox-bypass `@link(section=…)` attribute inside external package",
                                                .labels = &labels,
                                            });
                                        }
                                    }
                                }
                                continue;
                            }
                            if (is_in_sec_val and (sub_kind == .string_lit or sub_kind == .byte_string_lit)) {
                                var sec_unesc: [256]u8 = undefined;
                                const sec_val = unquoteAttrStringLexeme(
                                    extractTokenSlice(source, token_buffer, sub_leaf.token),
                                    &sec_unesc,
                                );
                                if (isForbiddenExecutableSection(sec_val)) {
                                    const val_span = token_buffer.getTokenSpan(file_id, sub_leaf.token);
                                    if (!hasDiagnosticAtSpan(sink, .e0327_forbidden_sandbox_bypass_attribute, val_span)) {
                                        const msg = try std.fmt.allocPrint(
                                            sink.arena.asAllocator(),
                                            "forbidden executable/constructor section `{s}` in `@{s}`",
                                            .{ sec_val, attr_name },
                                        );
                                        const labels = [1]LabeledSpan{.{
                                            .span = val_span,
                                            .label = "constructor/destructor/TLS section bypasses `main(ctx)` capability root",
                                            .style = .primary,
                                        }};
                                        _ = try sink.emit(.{
                                            .code = .e0327_forbidden_sandbox_bypass_attribute,
                                            .severity = .err,
                                            .primary_span = val_span,
                                            .message = msg,
                                            .labels = &labels,
                                        });
                                    }
                                }
                                is_in_sec_val = false;
                            }
                        }
                    } else if (!is_stdlib_privileged and
                        (std.mem.eql(u8, attr_name, "std_cap_boundary") or
                            std.mem.eql(u8, attr_name, "interior_mutable")))
                    {
                        const attr_span = token_buffer.getTokenSpan(file_id, leaf.token);
                        if (!hasDiagnosticAtSpan(sink, .e0327_forbidden_sandbox_bypass_attribute, attr_span)) {
                            const is_int_mut = std.mem.eql(u8, attr_name, "interior_mutable");
                            const labels = [1]LabeledSpan{.{
                                .span = attr_span,
                                .label = if (is_int_mut)
                                    "forbidden interior-mutability primitive attribute in user code"
                                else
                                    "forbidden capability-boundary attribute in user code",
                                .style = .primary,
                            }};
                            _ = try sink.emit(.{
                                .code = .e0327_forbidden_sandbox_bypass_attribute,
                                .severity = .err,
                                .primary_span = attr_span,
                                .message = if (is_int_mut)
                                    "`@interior_mutable` is restricted to privileged `cx` / `core` library modules"
                                else
                                    "`@std_cap_boundary` is restricted to privileged `cx` / `core` library modules",
                                .labels = &labels,
                            });
                        }
                    }
                }
                break;
            }
            continue;
        }

        if (!is_external_pkg) continue;

        if (node.kind == .use_item) {
            if (parser.extractInlineUseDeclView(source, file_id, token_buffer, cst_arena, node_idx, .none)) |inline_view| {
                if (!hasDiagnosticAtSpan(sink, .e0013_invalid_manifest_or_pkg_name, inline_view.spec_span)) {
                    const labels = [1]LabeledSpan{.{
                        .span = inline_view.spec_span,
                        .label = "inline package imports are only permitted in the root workspace or scripts",
                        .style = .primary,
                    }};
                    _ = try sink.emit(.{
                        .code = .e0013_invalid_manifest_or_pkg_name,
                        .severity = .err,
                        .primary_span = inline_view.spec_span,
                        .message = "external package cannot use inline string `use \"…\" as …;` imports; declare dependencies in `corex.toml`",
                        .labels = &labels,
                    });
                }
                continue;
            }

            const item_end = @min(cursor + @max(@as(usize, node.subtree_size), 1), total_nodes);
            var item_cur = cursor + 1;
            while (item_cur < item_end) : (item_cur += 1) {
                const sub_idx = CstNodeIndex.fromInt(@intCast(item_cur));
                const sub_kind = cst_arena.getNode(sub_idx).kind;
                if (isUseSymbolTreeKind(sub_kind) or sub_kind == .use_module_spec) {
                    try checkExternalUseTreeCoreImports(
                        interner,
                        file_id,
                        source,
                        token_buffer,
                        cst_arena,
                        sub_idx,
                        true,
                        sink,
                    );
                    break;
                }
            }
            continue;
        }

        // Also enforce `E0218` on qualified `core.<ident>` path roots inside `@cfg`-disabled subtrees:
        if (hasFalseLeadingCfgOnCstNode(&file_cfg, file_id, source, token_buffer, cst_arena, node_idx)) {
            const subtree_end = @min(cursor + @max(@as(usize, node.subtree_size), 1), total_nodes);
            var scan_cur = cursor + 1;
            while (scan_cur < subtree_end) {
                const sub_rec = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(scan_cur)));
                if (sub_rec.kind == .attribute or sub_rec.kind == .use_item) {
                    scan_cur += @max(@as(usize, sub_rec.subtree_size), 1);
                    continue;
                }
                if (sub_rec.subtree_size <= 1 and !sub_rec.flags.is_bracketed and
                    !sub_rec.flags.is_missing_or_injected and !sub_rec.token.isNone() and
                    sub_rec.token.asInt() < total_tokens)
                {
                    const tok_idx = sub_rec.token;
                    const tok_rec = token_buffer.getToken(tok_idx);
                    if (!tok_rec.flags.is_synthesized and tok_rec.kind == .ident and
                        std.mem.eql(u8, extractTokenSlice(source, token_buffer, tok_idx), "core"))
                    {
                        var prev_kind: TokenKind = .eof;
                        var back_i = tok_idx.asInt();
                        while (back_i > 0) {
                            back_i -= 1;
                            const prev_rec = token_buffer.getToken(TokenIndex.fromInt(back_i));
                            if (!prev_rec.flags.is_synthesized) {
                                prev_kind = prev_rec.kind;
                                break;
                            }
                        }
                        if (prev_kind != .dot and prev_kind != .slash and prev_kind != .kw_use) {
                            var fwd_i = tok_idx.asInt() + 1;
                            while (fwd_i < total_tokens and token_buffer.getToken(TokenIndex.fromInt(fwd_i)).flags.is_synthesized) {
                                fwd_i += 1;
                            }
                            if (fwd_i < total_tokens and token_buffer.getToken(TokenIndex.fromInt(fwd_i)).kind == .dot) {
                                var seg_i = fwd_i + 1;
                                while (seg_i < total_tokens and token_buffer.getToken(TokenIndex.fromInt(seg_i)).flags.is_synthesized) {
                                    seg_i += 1;
                                }
                                if (seg_i < total_tokens) {
                                    const seg_kind = token_buffer.getToken(TokenIndex.fromInt(seg_i)).kind;
                                    if (isIdentifierToken(seg_kind) or isModuleSegmentExtraToken(seg_kind)) {
                                        const core_span = token_buffer.getTokenSpan(file_id, tok_idx);
                                        if (!hasDiagnosticAtSpan(sink, .e0218_direct_core_import_forbidden, core_span)) {
                                            try emitDirectCoreImportDiagnostic(sink, interner, core_span);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                scan_cur += 1;
            }
        }
    }
}

/// Computes the bounding source `Span` of `cst_node` across all non-injected leaf tokens in its subtree.
pub fn computeCstSubtreeSpan(
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    cst_node: CstNodeIndex,
) ?Span {
    if (cst_node.isNone() or cst_node.asInt() >= cst_arena.countNodes()) return null;
    const start_idx: usize = cst_node.asInt();
    const root_rec = cst_arena.getNode(cst_node);
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, root_rec.subtree_size), 1),
        cst_arena.countNodes(),
    );
    const tok_count = token_buffer.countTokens();
    var min_byte: u32 = std.math.maxInt(u32);
    var max_byte: u32 = 0;
    var has_tok = false;
    var cur = start_idx;
    while (cur < end_idx) : (cur += 1) {
        const sub = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cur)));
        if (sub.subtree_size <= 1 and !sub.flags.is_missing_or_injected and
            !sub.token.isNone() and sub.token.asInt() < tok_count)
        {
            const tok_rec = token_buffer.getToken(sub.token);
            if (tok_rec.flags.is_synthesized or tok_rec.kind == .eof) continue;
            const tok_span = token_buffer.getTokenSpan(file_id, sub.token);
            min_byte = @min(min_byte, tok_span.start_byte);
            max_byte = @max(max_byte, tok_span.end_byte);
            has_tok = true;
        }
    }
    if (!has_tok or min_byte > max_byte) return null;
    return Span.init(file_id, min_byte, max_byte);
}

/// Retires legacy `E0403` `@allow` validation; `Parser` (`E0240`) and `SuppressionTable` are now sole authorities (`DR-25`).
pub fn extractAndValidateAllowAttrRange(
    source: []const u8,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    at_token: TokenIndex,
    name_token: TokenIndex,
    arg_start: usize,
    attr_end: usize,
    diagnostic_sink: ?*DiagnosticSink,
) !AllowLintMask {
    _ = source;
    _ = file_id;
    _ = token_buffer;
    _ = cst_arena;
    _ = at_token;
    _ = name_token;
    _ = arg_start;
    _ = attr_end;
    _ = diagnostic_sink;
    return AllowLintMask{};
}

/// Parses `@deprecated` and `@fix_inline` arguments inside `[arg_start .. attr_end)` into `meta_io` (`DR-14` §2.2).
pub fn parseDeprecatedOrFixInlineAttrRange(
    source: []const u8,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    interner_opt: ?*StringInterner,
    is_fix_inline: bool,
    at_token: TokenIndex,
    name_token: TokenIndex,
    arg_start: usize,
    attr_end: usize,
    meta_io: *DeprecatedMeta,
    has_meta_io: *bool,
) !void {
    var end_tok = name_token;
    var scan_cur = arg_start;
    while (scan_cur < attr_end) : (scan_cur += 1) {
        const sub = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(scan_cur)));
        if (sub.subtree_size <= 1 and !sub.flags.is_missing_or_injected and
            !sub.token.isNone() and sub.token.asInt() < token_buffer.countTokens())
        {
            if (!token_buffer.getToken(sub.token).flags.is_synthesized) end_tok = sub.token;
        }
    }
    const attr_span: Span = if (!file_id.isNone() and !name_token.isNone() and
        name_token.asInt() < token_buffer.countTokens())
    blk: {
        const start_tok = if (!at_token.isNone() and at_token.asInt() < token_buffer.countTokens())
            at_token
        else
            name_token;
        const start_sp = token_buffer.getTokenSpan(file_id, start_tok);
        const end_sp = token_buffer.getTokenSpan(file_id, end_tok);
        break :blk Span.init(file_id, start_sp.start_byte, @max(start_sp.end_byte, end_sp.end_byte));
    } else Span.ZERO;

    if (!has_meta_io.*) {
        meta_io.* = .{
            .attr_span = attr_span,
            .is_deprecated = !is_fix_inline,
        };
        has_meta_io.* = true;
    } else {
        if (!is_fix_inline) {
            meta_io.is_deprecated = true;
            meta_io.attr_span = attr_span;
        } else if (meta_io.attr_span.file_id.isNone()) {
            meta_io.attr_span = attr_span;
        }
    }

    const first_tok = peekNextAttrLeafToken(token_buffer, cst_arena, arg_start, attr_end);
    if (first_tok.isNone() or token_buffer.getToken(first_tok).kind != .lparen) return;

    var pending_key: []const u8 = "";
    var has_key_sep = false;
    var positional_index: u32 = 0;
    var paren_depth: u32 = 0;
    var cur = arg_start;
    while (cur < attr_end) : (cur += 1) {
        const leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cur)));
        if (leaf.subtree_size > 1 or leaf.flags.is_missing_or_injected or
            leaf.token.isNone() or leaf.token.asInt() >= token_buffer.countTokens())
        {
            continue;
        }
        const tok_kind = token_buffer.getToken(leaf.token).kind;
        if (tok_kind == .lparen) {
            paren_depth += 1;
            continue;
        } else if (tok_kind == .rparen) {
            if (paren_depth <= 1) break;
            paren_depth -= 1;
            continue;
        } else if (paren_depth != 1) {
            continue;
        } else if (tok_kind == .comma) {
            pending_key = "";
            has_key_sep = false;
            continue;
        } else if ((tok_kind == .colon or tok_kind == .eq) and pending_key.len > 0) {
            has_key_sep = true;
            continue;
        } else if (!has_key_sep and isIdentifierToken(tok_kind)) {
            const next_tok = peekNextAttrLeafToken(token_buffer, cst_arena, cur + 1, attr_end);
            const next_kind: TokenKind = if (!next_tok.isNone()) token_buffer.getToken(next_tok).kind else .eof;
            if (next_kind == .colon or next_kind == .eq) {
                pending_key = extractTokenSlice(source, token_buffer, leaf.token);
                continue;
            }
        } else if (tok_kind == .string_lit) {
            const interned_val = try internDecodedAttrStringToken(source, token_buffer, leaf.token, interner_opt);
            if (has_key_sep) {
                if (is_fix_inline) {
                    if (std.mem.eql(u8, pending_key, "template") or std.mem.eql(u8, pending_key, "upgrade")) {
                        meta_io.upgrade_sym = interned_val;
                    }
                } else if (std.mem.eql(u8, pending_key, "since")) {
                    meta_io.since_sym = interned_val;
                } else if (std.mem.eql(u8, pending_key, "reason")) {
                    meta_io.reason_sym = interned_val;
                } else if (std.mem.eql(u8, pending_key, "upgrade")) {
                    meta_io.upgrade_sym = interned_val;
                }
            } else if (positional_index == 0) {
                if (is_fix_inline) {
                    meta_io.upgrade_sym = interned_val;
                } else {
                    meta_io.reason_sym = interned_val;
                }
                positional_index += 1;
            }
            pending_key = "";
            has_key_sep = false;
        }
    }
}

/// Retires legacy CST `@allow` pre-filtering so `SuppressionTable` in `CompilerDb` is sole authority (`DR-25`).
pub fn collectAllowedSpansFromCst(
    allocator: std.mem.Allocator,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
) ![]AllowedSpanEntry {
    _ = allocator;
    _ = file_id;
    _ = source;
    _ = token_buffer;
    _ = cst_arena;
    return &.{};
}

/// Returns the combined `AllowLintMask` covering `target_span` across `entries`.
pub fn getAllowedMaskAtSpan(entries: []const AllowedSpanEntry, target_span: Span) AllowLintMask {
    var combined = AllowLintMask{};
    if (target_span.file_id.isNone()) return combined;
    for (entries) |entry| {
        if (entry.span.file_id == target_span.file_id and
            entry.span.start_byte <= target_span.start_byte and
            target_span.end_byte <= entry.span.end_byte)
        {
            combined = combined.merge(entry.mask);
        }
    }
    return combined;
}

/// Human-readable noun describing `kind` in `W0403` diagnostics.
pub fn describeDeprecatedSymbolKind(kind: SymbolKind) []const u8 {
    return switch (kind) {
        .module_sym => "module",
        .fn_sym, .overload_group_sym => "function",
        .struct_sym => "struct",
        .enum_sym => "enum",
        .union_sym => "union",
        .bit_field_sym => "bit_field",
        .trait_sym => "trait",
        .type_alias_sym, .distinct_type_sym, .refined_type_sym, .type_group_sym => "type",
        .const_sym => "constant",
        .extern_static_sym => "static",
        .field_sym => "field",
        .enum_variant_sym => "variant",
        else => "symbol",
    };
}

/// Formats and emits a `W0403` (`w0403_deprecated_symbol`) warning into `sink` with optional `suggested_fix`.
pub fn emitDeprecatedSymbolWarning(
    sink: *DiagnosticSink,
    interner: *const StringInterner,
    sym: *const SymbolRecord,
    meta: DeprecatedMeta,
    ref_span: Span,
    suggested_fix: ?SuggestedFix,
) !void {
    if (!meta.is_deprecated or ref_span.file_id.isNone()) return;
    const arena_alloc = sink.arena.asAllocator();
    const kind_noun = describeDeprecatedSymbolKind(sym.kind);
    const since_str = if (meta.since_sym != .empty) interner.get(meta.since_sym) else "";
    const reason_str = if (meta.reason_sym != .empty) interner.get(meta.reason_sym) else "";
    const upgrade_str = if (meta.upgrade_sym != .empty) interner.get(meta.upgrade_sym) else "";

    const message = if (since_str.len > 0 and reason_str.len > 0)
        try std.fmt.allocPrint(
            arena_alloc,
            "use of deprecated {s} `{s}` (since {s}): {s}",
            .{ kind_noun, sym.name_text, since_str, reason_str },
        )
    else if (reason_str.len > 0)
        try std.fmt.allocPrint(
            arena_alloc,
            "use of deprecated {s} `{s}`: {s}",
            .{ kind_noun, sym.name_text, reason_str },
        )
    else if (since_str.len > 0)
        try std.fmt.allocPrint(
            arena_alloc,
            "use of deprecated {s} `{s}` (since {s})",
            .{ kind_noun, sym.name_text, since_str },
        )
    else
        try std.fmt.allocPrint(
            arena_alloc,
            "use of deprecated {s} `{s}`",
            .{ kind_noun, sym.name_text },
        );

    const primary_label = try std.fmt.allocPrint(
        arena_alloc,
        "deprecated `{s}` referenced here",
        .{sym.name_text},
    );

    const has_same_file_decl = !sym.decl_span.file_id.isNone() and
        sym.decl_span.file_id == ref_span.file_id and
        (sym.decl_span.start_byte != ref_span.start_byte or sym.decl_span.end_byte != ref_span.end_byte);
    const labels_slice: []const LabeledSpan = if (has_same_file_decl) blk_lbl: {
        const two = try arena_alloc.alloc(LabeledSpan, 2);
        two[0] = .{ .span = ref_span, .label = primary_label, .style = .primary };
        two[1] = .{ .span = sym.decl_span, .label = "declared `@deprecated` here", .style = .secondary };
        break :blk_lbl two;
    } else blk_lbl: {
        const one = try arena_alloc.alloc(LabeledSpan, 1);
        one[0] = .{ .span = ref_span, .label = primary_label, .style = .primary };
        break :blk_lbl one;
    };

    var notes_slice: []const []const u8 = &.{};
    if (suggested_fix == null and upgrade_str.len > 0) {
        const note_text = try std.fmt.allocPrint(
            arena_alloc,
            "help: migrate using template `{s}`",
            .{upgrade_str},
        );
        const notes_arr = try arena_alloc.alloc([]const u8, 1);
        notes_arr[0] = note_text;
        notes_slice = notes_arr;
    }

    var fixes_slice: []const SuggestedFix = &.{};
    if (suggested_fix) |fix_val| {
        const duped_edits = try arena_alloc.dupe(TextEdit, fix_val.edits);
        const duped_msg = try arena_alloc.dupe(u8, fix_val.message);
        const fix_arr = try arena_alloc.alloc(SuggestedFix, 1);
        fix_arr[0] = .{
            .message = duped_msg,
            .applicability = fix_val.applicability,
            .priority = fix_val.priority,
            .edits = duped_edits,
        };
        fixes_slice = fix_arr;
    }

    _ = try sink.emit(.{
        .code = .w0403_deprecated_symbol,
        .severity = .warning,
        .primary_span = ref_span,
        .message = message,
        .labels = labels_slice,
        .notes = notes_slice,
        .suggestions = fixes_slice,
    });
}

/// Recursively checks `.use_tree` root segments in an external package (`PackageId >= 2`) for `core` (`E0218`).
fn checkExternalUseTreeCoreImports(
    interner: *StringInterner,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    tree_cst: CstNodeIndex,
    is_at_root_segment: bool,
    sink: *DiagnosticSink,
) !void {
    const start_idx: usize = tree_cst.asInt();
    const end_idx = @min(
        start_idx + @max(@as(usize, cst_arena.getNode(tree_cst).subtree_size), 1),
        cst_arena.countNodes(),
    );
    var has_consumed_segment = false;

    var cur = start_idx + 1;
    while (cur < end_idx) {
        const sub_idx = CstNodeIndex.fromInt(@intCast(cur));
        const sub = cst_arena.getNode(sub_idx);
        if (isUseSymbolTreeKind(sub.kind) or sub.kind == .use_module_spec) {
            try checkExternalUseTreeCoreImports(
                interner,
                file_id,
                source,
                token_buffer,
                cst_arena,
                sub_idx,
                is_at_root_segment and !has_consumed_segment,
                sink,
            );
            cur += @max(@as(usize, sub.subtree_size), 1);
            continue;
        }
        if (sub.subtree_size <= 1 and !sub.flags.is_bracketed and !sub.flags.is_missing_or_injected and
            !sub.token.isNone() and sub.token.asInt() < token_buffer.countTokens())
        {
            if (isIdentifierToken(token_buffer.getToken(sub.token).kind)) {
                if (is_at_root_segment and !has_consumed_segment) {
                    if (std.mem.eql(u8, extractTokenSlice(source, token_buffer, sub.token), "core")) {
                        const core_span = token_buffer.getTokenSpan(file_id, sub.token);
                        if (!hasDiagnosticAtSpan(sink, .e0218_direct_core_import_forbidden, core_span)) {
                            try emitDirectCoreImportDiagnostic(sink, interner, core_span);
                        }
                    }
                }
                has_consumed_segment = true;
            }
        }
        cur += 1;
    }
}

/// Collects all top-level items inside `file_id` (and nested inline `mod` blocks) into `sym_table`.
pub fn collectFileModuleItems(
    sym_table: *SymbolTable,
    interner: *StringInterner,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    ast_arena: *const AstArena,
    diagnostic_sink: ?*DiagnosticSink,
) !ScopeId {
    suppressCPrimitiveTypeCasingWarnings(diagnostic_sink, file_id, source);
    try enforceExternalPackageCstHygiene(
        sym_table,
        interner,
        file_id,
        source,
        token_buffer,
        cst_arena,
        diagnostic_sink,
    );

    var write_idx: usize = 0;
    for (sym_table.pending_imports.items) |pending_imp| {
        if (pending_imp.file_id != file_id) {
            sym_table.pending_imports.items[write_idx] = pending_imp;
            write_idx += 1;
        }
    }
    sym_table.pending_imports.items.len = write_idx;

    var stale_def_keys: std.ArrayListUnmanaged(u32) = .empty;
    defer stale_def_keys.deinit(sym_table.allocator);
    var def_key_iter = sym_table.def_to_symbol.keyIterator();
    while (def_key_iter.next()) |raw_def_ptr| {
        if (DefId.fromInt(raw_def_ptr.*).fileId() == file_id) {
            try stale_def_keys.append(sym_table.allocator, raw_def_ptr.*);
        }
    }
    for (stale_def_keys.items) |stale_def_raw| {
        _ = sym_table.def_to_symbol.remove(stale_def_raw);
    }
    sym_table.clearFileOwnerDefMembers(file_id);

    var stale_from_keys: std.ArrayListUnmanaged(u64) = .empty;
    defer stale_from_keys.deinit(sym_table.allocator);
    var from_iter = sym_table.from_error_fn_defs.iterator();
    while (from_iter.next()) |from_entry| {
        if (from_entry.value_ptr.fileId() == file_id) {
            try stale_from_keys.append(sym_table.allocator, from_entry.key_ptr.*);
        }
    }
    for (stale_from_keys.items) |stale_pair_key| {
        _ = sym_table.from_error_fn_defs.remove(stale_pair_key);
        _ = sym_table.from_error_fn_syms.remove(stale_pair_key);
        _ = sym_table.from_error_pairs.remove(stale_pair_key);
    }

    const file_scope = try sym_table.scope_arena.allocScope(
        .module_scope,
        sym_table.prelude_scope,
        .NONE,
        file_id,
        .{},
    );
    sym_table.scope_arena.setScopePackageId(file_scope, sym_table.getFilePackageId(file_id));
    try sym_table.file_module_scopes.put(sym_table.allocator, file_id.asInt(), file_scope);

    if (ast_arena.countNodes() == 0) return file_scope;
    const extra_ends = try syntax_arenas.computeAstNodeExtraEnds(sym_table.allocator, ast_arena);
    defer sym_table.allocator.free(extra_ends);
    const root_node = ast_arena.getNode(.root);
    if (root_node.lhs.tag == .extra and root_node.rhs.tag == .extra and root_node.rhs.payload > 0) {
        const item_slice = ast_arena.getExtraSlice(
            ExtraIndex.fromInt(root_node.lhs.payload),
            root_node.rhs.payload,
        );
        if (item_slice.len > 0) {
            const first_id = NodeIndex.fromInt(item_slice[0]);
            if (first_id.asInt() < ast_arena.countNodes() and
                ast_arena.getNode(first_id).tag == .file_cfg_decl)
            {
                const file_cfg_env = sym_table.resolveCfgEnvForFile(file_id);
                const is_file_cfg_active = evaluateFileCfgFromTokens(
                    &file_cfg_env,
                    file_id,
                    token_buffer,
                    source,
                    diagnostic_sink,
                );
                if (!is_file_cfg_active and !sym_table.is_ide_lossless_mode) {
                    return file_scope;
                }
            }
        }
        try collectItemSliceInScope(
            sym_table,
            interner,
            file_id,
            file_scope,
            true,
            .NONE,
            item_slice,
            source,
            token_buffer,
            cst_arena,
            ast_arena,
            extra_ends,
            diagnostic_sink,
        );
        try pruneScopeMapWithCfgEnvQuiet(
            sym_table,
            file_id,
            source,
            token_buffer,
            cst_arena,
            file_scope,
            0,
        );
    }
    return file_scope;
}

/// Extracts all function-like AST/CST handles in `ast_arena` (including tests/benches) in `collectFileModuleItems` DFS order.
pub fn collectFileFnDeclHandles(
    allocator: std.mem.Allocator,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    ast_arena: *const AstArena,
) std.mem.Allocator.Error![]FnDeclSyntaxHandle {
    return collectFileFnDeclHandlesWithOptions(
        allocator,
        source,
        token_buffer,
        cst_arena,
        ast_arena,
        true,
    );
}

/// Extracts function-like AST/CST handles in `ast_arena` with explicit `is_including_tests` filtering (`SE-16`).
pub fn collectFileFnDeclHandlesWithOptions(
    allocator: std.mem.Allocator,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    ast_arena: *const AstArena,
    is_including_tests: bool,
) std.mem.Allocator.Error![]FnDeclSyntaxHandle {
    var handles: std.ArrayListUnmanaged(FnDeclSyntaxHandle) = .empty;
    errdefer handles.deinit(allocator);
    if (ast_arena.countNodes() > 0) {
        const extra_ends = try syntax_arenas.computeAstNodeExtraEnds(allocator, ast_arena);
        defer allocator.free(extra_ends);
        const root_node = ast_arena.getNode(.root);
        if (root_node.lhs.tag == .extra and root_node.rhs.tag == .extra and root_node.rhs.payload > 0) {
            try collectFnDeclHandlesInSlice(
                allocator,
                ast_arena.getExtraSlice(ExtraIndex.fromInt(root_node.lhs.payload), root_node.rhs.payload),
                source,
                token_buffer,
                cst_arena,
                ast_arena,
                extra_ends,
                is_including_tests,
                &handles,
                0,
            );
        }
    }
    return handles.toOwnedSlice(allocator);
}

/// Collects a slice of AST item indices into `enclosing_scope`.
fn collectItemSliceInScope(
    sym_table: *SymbolTable,
    interner: *StringInterner,
    file_id: FileId,
    enclosing_scope: ScopeId,
    is_file_top_level: bool,
    enclosing_owner_def: DefId,
    item_slice: []const u32,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    ast_arena: *const AstArena,
    extra_ends: []const u32,
    diagnostic_sink: ?*DiagnosticSink,
) anyerror!void {
    var root_top_ordinal: u12 = 0;
    return collectItemSliceInScopeWithOrdinal(
        sym_table,
        interner,
        file_id,
        enclosing_scope,
        if (is_file_top_level) &root_top_ordinal else null,
        enclosing_owner_def,
        item_slice,
        source,
        token_buffer,
        cst_arena,
        ast_arena,
        extra_ends,
        diagnostic_sink,
    );
}

/// Returns the exact `rhs` `extra_data` slice of `node_idx` matching `computeAstNodeExtraEnds` without overrunning.
fn computeRhsExtraSliceWithEnds(
    ast_arena: *const AstArena,
    node_idx: NodeIndex,
    extra_ends_opt: ?[]const u32,
) []const u32 {
    if (node_idx.isNone() or node_idx.asInt() >= ast_arena.countNodes()) return &.{};
    const ast_node = ast_arena.getNode(node_idx);
    if (ast_node.rhs.tag != .extra) return &.{};
    const extra_len = ast_arena.extra_data.items.len;
    const start_extra: usize = ast_node.rhs.payload;
    if (start_extra >= extra_len) return &.{};
    if (extra_ends_opt) |extra_ends| {
        if (node_idx.asInt() < extra_ends.len) {
            const end_extra = @min(@as(usize, extra_ends[node_idx.asInt()]), extra_len);
            if (start_extra >= end_extra) return &.{};
            return ast_arena.extra_data.items[start_extra..end_extra];
        }
    }
    var best_end: usize = extra_len;
    const node_count = ast_arena.countNodes();
    for (0..node_count) |cand_idx| {
        const cand_node = ast_arena.getNode(NodeIndex.fromInt(@intCast(cand_idx)));
        if (cand_node.lhs.tag == .extra and cand_node.rhs.tag == .extra) {
            const start_pos: usize = cand_node.lhs.payload;
            const end_pos: usize = start_pos +| @as(usize, cand_node.rhs.payload);
            if (cand_node.rhs.payload > 0 and start_pos > start_extra and start_pos < best_end) {
                best_end = start_pos;
            }
            if (end_pos > start_extra and end_pos < best_end) {
                best_end = end_pos;
            }
        } else if (cand_node.lhs.tag == .extra) {
            const start_pos: usize = cand_node.lhs.payload;
            if (start_pos > start_extra and start_pos < best_end) {
                best_end = start_pos;
            }
        } else if (cand_node.rhs.tag == .extra) {
            const start_pos: usize = cand_node.rhs.payload;
            if (start_pos > start_extra and start_pos < best_end) {
                best_end = start_pos;
            }
        }
    }
    return ast_arena.extra_data.items[start_extra..best_end];
}

/// Extracts the slice of member AST node indices from an `impl_decl` node (`ADR-26B` single or multi-target).
pub fn extractImplMemberItems(ast_arena: *const AstArena, impl_node_idx: NodeIndex) []const u32 {
    return ast_arena.getImplDeclView(impl_node_idx, null).members;
}

/// Target member scope and optional implemented `trait_sym` resolved for an `impl` header.
const ImplTargetResolution = struct {
    /// Member scope receiving `impl` methods.
    target_scope: ScopeId,
    /// Implemented `.trait_sym` when `impl Trait for Type` is resolved (`SymbolIndex.none` for inherent `impl Type`).
    trait_sym_idx: SymbolIndex,
};

/// Extracts nominal/primitive path tokens from a `Type` AST node (skipping generic `[…]` arguments).
fn extractTypeAstPathTokens(
    ast_arena: *const AstArena,
    cst_arena: *const LosslessCstArena,
    token_buffer: *const TokenBuffer,
    type_node_idx: NodeIndex,
    out_toks: *[16]TokenIndex,
) usize {
    if (type_node_idx.isNone() or type_node_idx.asInt() >= ast_arena.countNodes()) return 0;
    const type_tag = ast_arena.getNode(type_node_idx).tag;
    if (type_tag != .prim_type and type_tag != .named_type and type_tag != .generic_type) return 0;
    const type_cst = ast_arena.getCstOrigin(type_node_idx);
    if (!type_cst.isNone() and type_cst.asInt() < cst_arena.countNodes()) {
        const start_idx: usize = type_cst.asInt();
        const root_rec = cst_arena.getNode(type_cst);
        const end_idx: usize = @min(
            start_idx + @max(@as(usize, root_rec.subtree_size), 1),
            cst_arena.countNodes(),
        );
        var count: usize = 0;
        var cursor: usize = start_idx;
        while (cursor < end_idx) : (cursor += 1) {
            const node = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
            if ((node.kind == .type_args or node.kind == .type_params or node.kind == .where_clause) and
                node.subtree_size > 1)
            {
                cursor += @as(usize, node.subtree_size) - 1;
                continue;
            }
            const is_leaf = node.subtree_size <= 1 and !node.flags.is_bracketed;
            if (!is_leaf or node.flags.is_missing_or_injected or node.token.isNone()) continue;
            if (node.token.asInt() >= token_buffer.countTokens()) continue;
            const tok_kind = token_buffer.getToken(node.token).kind;
            if (isIdentifierToken(tok_kind) or isModuleSegmentExtraToken(tok_kind)) {
                if (count < out_toks.len) {
                    out_toks[count] = node.token;
                    count += 1;
                }
            }
        }
        if (count > 0) return count;
    }
    const main_tok = ast_arena.getNode(type_node_idx).main_token;
    if (!main_tok.isNone() and main_tok.asInt() < token_buffer.countTokens()) {
        const tok_kind = token_buffer.getToken(main_tok).kind;
        if (isIdentifierToken(tok_kind) or isModuleSegmentExtraToken(tok_kind)) {
            out_toks[0] = main_tok;
            return 1;
        }
    }
    return 0;
}

/// Resolves the member `ScopeId` and optional implemented `trait_sym` for a specific target in `impl [Trait for] T_0 | …`.
fn resolveImplTargetScopeForTargetNode(
    sym_table: *SymbolTable,
    interner: *StringInterner,
    file_id: FileId,
    enclosing_scope: ScopeId,
    def_id: DefId,
    item_cst: CstNodeIndex,
    ast_node: syntax_arenas.AstNode,
    trait_type_node: NodeIndex,
    target_type_node: NodeIndex,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    ast_arena: *const AstArena,
) !ImplTargetResolution {
    if (target_type_node.isNone()) {
        return resolveImplTargetScope(
            sym_table,
            interner,
            file_id,
            enclosing_scope,
            def_id,
            item_cst,
            ast_node,
            source,
            token_buffer,
            cst_arena,
            ast_arena,
        );
    }

    var trait_sym_idx: SymbolIndex = .none;
    if (!trait_type_node.isNone()) {
        var trait_toks: [16]TokenIndex = undefined;
        const trait_len = extractTypeAstPathTokens(ast_arena, cst_arena, token_buffer, trait_type_node, &trait_toks);
        if (trait_len > 0) {
            const trait_tok = trait_toks[trait_len - 1];
            const trait_lex = extractTokenSlice(source, token_buffer, trait_tok);
            if (trait_lex.len > 0) {
                const trait_id = try interner.intern(trait_lex);
                const trait_lookup: LookupResult = if (trait_len > 1) blk_tr: {
                    const mod_scope = try resolveModulePathSegments(
                        sym_table,
                        interner,
                        file_id,
                        enclosing_scope,
                        enclosing_scope,
                        trait_toks[0 .. trait_len - 1],
                        source,
                        token_buffer,
                        null,
                    );
                    if (mod_scope.isNone()) break :blk_tr .not_found;
                    break :blk_tr sym_table.lookupInTargetScope(
                        mod_scope,
                        enclosing_scope,
                        trait_id,
                        NamespaceMask.TYPE_ONLY,
                    );
                } else sym_table.lookupLexical(enclosing_scope, trait_id, NamespaceMask.TYPE_ONLY);
                switch (trait_lookup) {
                    .found => |found_trait| {
                        if (trait_len > 1) {
                            sym_table.markTargetScopeSymbolUsed(enclosing_scope, found_trait);
                        } else {
                            sym_table.markLexicalSymbolUsed(enclosing_scope, trait_id, found_trait);
                        }
                        const unwrapped_trait = sym_table.unwrapAliasSymbolIdx(found_trait);
                        if (!unwrapped_trait.isNone() and sym_table.getSymbol(unwrapped_trait).kind == .trait_sym) {
                            trait_sym_idx = unwrapped_trait;
                        }
                    },
                    else => {},
                }
            }
        }
    }

    // Route privileged `stdlib` `impl [u8]` and `impl[T] [T]` blocks into shared slice inherent scopes (`SW-041`):
    if (trait_type_node.isNone() and sym_table.isCoreAllowedForFile(file_id) and
        target_type_node.asInt() < ast_arena.countNodes())
    {
        const target_ast = ast_arena.getNode(target_type_node);
        if (target_ast.tag == .slice_type) {
            var is_u8_elem = false;
            if (target_ast.lhs.tag == .node) {
                const elem_idx = NodeIndex.fromInt(target_ast.lhs.payload);
                if (!elem_idx.isNone() and elem_idx.asInt() < ast_arena.countNodes()) {
                    const elem_ast = ast_arena.getNode(elem_idx);
                    if ((elem_ast.tag == .prim_type or elem_ast.tag == .named_type) and
                        std.mem.eql(u8, extractTokenSlice(source, token_buffer, elem_ast.main_token), "u8"))
                    {
                        is_u8_elem = true;
                    }
                }
            }
            const slice_scope_ptr = if (is_u8_elem)
                &sym_table.u8_slice_inherent_scope
            else
                &sym_table.generic_slice_inherent_scope;
            if (slice_scope_ptr.*.isNone()) {
                const parent_sc = if (!sym_table.prelude_scope.isNone())
                    sym_table.prelude_scope
                else
                    enclosing_scope;
                slice_scope_ptr.* = try sym_table.scope_arena.allocScope(
                    .nominal_type_scope,
                    parent_sc,
                    .NONE,
                    .none,
                    .{},
                );
            }
            return .{
                .target_scope = slice_scope_ptr.*,
                .trait_sym_idx = .none,
            };
        }
    }

    var target_toks_buf: [16]TokenIndex = undefined;
    const target_len = extractTypeAstPathTokens(
        ast_arena,
        cst_arena,
        token_buffer,
        target_type_node,
        &target_toks_buf,
    );
    const target_toks = target_toks_buf[0..target_len];
    if (target_toks.len > 0) {
        const target_tok = target_toks[target_toks.len - 1];
        const target_type_name = extractTokenSlice(source, token_buffer, target_tok);
        if (target_type_name.len > 0) {
            const target_sym_id = try interner.intern(target_type_name);
            const lookup: LookupResult = if (target_toks.len > 1) blk_tg: {
                const mod_scope = try resolveModulePathSegments(
                    sym_table,
                    interner,
                    file_id,
                    enclosing_scope,
                    enclosing_scope,
                    target_toks[0 .. target_toks.len - 1],
                    source,
                    token_buffer,
                    null,
                );
                if (mod_scope.isNone()) break :blk_tg .not_found;
                break :blk_tg sym_table.lookupInTargetScope(
                    mod_scope,
                    enclosing_scope,
                    target_sym_id,
                    NamespaceMask.TYPE_ONLY,
                );
            } else sym_table.lookupLexical(enclosing_scope, target_sym_id, NamespaceMask.TYPE_ONLY);
            switch (lookup) {
                .found => |raw_sym_idx| {
                    const unwrapped_target = sym_table.unwrapAliasSymbolIdx(raw_sym_idx);
                    var sym_idx = if (!unwrapped_target.isNone()) unwrapped_target else raw_sym_idx;
                    const raw_sym = sym_table.getSymbol(sym_idx).*;
                    if (raw_sym.has_cfg_attr and !raw_sym.scope_id.isNone()) {
                        const impl_cfg_env = sym_table.resolveCfgEnvForFile(file_id);
                        const is_impl_active = if (!item_cst.isNone())
                            (evaluateCstNodeCfgWithEnv(
                                &impl_cfg_env,
                                file_id,
                                source,
                                token_buffer,
                                cst_arena,
                                item_cst,
                                null,
                            ) catch true)
                        else
                            true;
                        const target_cfg_env = sym_table.resolveCfgEnvForFile(raw_sym.decl_span.file_id);
                        for (sym_table.getScopeMembers(raw_sym.scope_id)) |cand_idx| {
                            const cand = sym_table.getSymbol(cand_idx).*;
                            if (cand.name != raw_sym.name or cand.namespace != .type_ns) continue;
                            const is_cand_active = if (cand.has_cfg_attr and !cand.cst_node.isNone() and
                                cand.decl_span.file_id == file_id)
                                (evaluateCstNodeCfgWithEnv(
                                    &target_cfg_env,
                                    file_id,
                                    source,
                                    token_buffer,
                                    cst_arena,
                                    cand.cst_node,
                                    null,
                                ) catch true)
                            else
                                !cand.flags.is_cfg_disabled;
                            if (is_cand_active == is_impl_active) {
                                sym_idx = cand_idx;
                                break;
                            }
                        }
                    }
                    const sym = sym_table.getSymbol(sym_idx).*;
                    const chosen_scope = if (!sym.target_scope.isNone())
                        sym.target_scope
                    else blk_mk_scope: {
                        const created_scope = try sym_table.scope_arena.allocScope(
                            .nominal_type_scope,
                            enclosing_scope,
                            if (!sym.def_id.isNone()) sym.def_id else def_id,
                            file_id,
                            .{},
                        );
                        sym_table.getSymbolMut(sym_idx).target_scope = created_scope;
                        sym_table.scope_arena.setScopeOwnerSymbol(created_scope, sym_idx);
                        break :blk_mk_scope created_scope;
                    };
                    if (!sym.type_id.isError() and sym.type_id.toU32() < sym_table.prim_inherent_scopes.len) {
                        sym_table.prim_inherent_scopes[sym.type_id.toU32()] = chosen_scope;
                    }
                    if (!sym.type_id.isError()) {
                        const self_kw_id = try interner.intern("Self");
                        if (sym_table.lookupInScopeDirect(chosen_scope, self_kw_id, NamespaceMask.TYPE_ONLY).isNone()) {
                            _ = try sym_table.defineSymbol(.{
                                .name = self_kw_id,
                                .name_text = interner.get(self_kw_id),
                                .kind = .type_alias_sym,
                                .namespace = .type_ns,
                                .visibility = .private,
                                .flags = .{ .is_used = true, .is_builtin = true },
                                .scope_id = chosen_scope,
                                .type_id = sym.type_id,
                            }, null);
                        }
                    }
                    return .{
                        .target_scope = chosen_scope,
                        .trait_sym_idx = trait_sym_idx,
                    };
                },
                else => {},
            }
        }
    }

    return .{
        .target_scope = try sym_table.scope_arena.allocScope(
            .impl_scope,
            enclosing_scope,
            def_id,
            file_id,
            .{},
        ),
        .trait_sym_idx = trait_sym_idx,
    };
}

/// Finds or creates the member `ScopeId` and implemented `trait_sym` for an `impl` block.
fn resolveImplTargetScope(
    sym_table: *SymbolTable,
    interner: *StringInterner,
    file_id: FileId,
    enclosing_scope: ScopeId,
    def_id: DefId,
    item_cst: CstNodeIndex,
    ast_node: syntax_arenas.AstNode,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    ast_arena: *const AstArena,
) !ImplTargetResolution {
    _ = ast_arena;
    var trait_sym_idx: SymbolIndex = .none;
    if (!item_cst.isNone() and item_cst.asInt() < cst_arena.countNodes()) {
        const start_idx: usize = item_cst.asInt();
        const root_rec = cst_arena.getNode(item_cst);
        const end_idx: usize = @min(
            start_idx + @max(@as(usize, root_rec.subtree_size), 1),
            cst_arena.countNodes(),
        );

        var before_for_toks: [16]TokenIndex = undefined;
        var before_for_len: usize = 0;
        var after_for_toks: [16]TokenIndex = undefined;
        var after_for_len: usize = 0;
        var has_seen_for = false;

        var cursor: usize = start_idx + 1;
        while (cursor < end_idx) : (cursor += 1) {
            const node = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
            if ((node.kind == .type_params or node.kind == .type_args or node.kind == .where_clause) and
                node.subtree_size > 1)
            {
                cursor += @as(usize, node.subtree_size) - 1;
                continue;
            }
            const is_leaf = node.subtree_size <= 1 and !node.flags.is_bracketed;
            if (!is_leaf or node.flags.is_missing_or_injected or node.token.isNone()) continue;
            if (!ast_node.main_token.isNone() and node.token.asInt() <= ast_node.main_token.asInt()) continue;
            if (node.token.asInt() >= token_buffer.countTokens()) continue;

            const tok_kind = token_buffer.getToken(node.token).kind;
            if (tok_kind == .lbrace or tok_kind == .kw_where or tok_kind == .semi) break;
            if (tok_kind == .kw_for) {
                has_seen_for = true;
                continue;
            }
            if (isIdentifierToken(tok_kind) or isModuleSegmentExtraToken(tok_kind)) {
                if (!has_seen_for) {
                    if (before_for_len < before_for_toks.len) {
                        before_for_toks[before_for_len] = node.token;
                        before_for_len += 1;
                    }
                } else {
                    if (after_for_len < after_for_toks.len) {
                        after_for_toks[after_for_len] = node.token;
                        after_for_len += 1;
                    }
                }
            }
        }

        if (has_seen_for and before_for_len > 0) {
            const trait_tok = before_for_toks[before_for_len - 1];
            const trait_lex = extractTokenSlice(source, token_buffer, trait_tok);
            if (trait_lex.len > 0) {
                const trait_id = try interner.intern(trait_lex);
                const trait_lookup: LookupResult = if (before_for_len > 1) blk: {
                    const mod_scope = try resolveModulePathSegments(
                        sym_table,
                        interner,
                        file_id,
                        enclosing_scope,
                        enclosing_scope,
                        before_for_toks[0 .. before_for_len - 1],
                        source,
                        token_buffer,
                        null,
                    );
                    if (mod_scope.isNone()) break :blk .not_found;
                    break :blk sym_table.lookupInTargetScope(
                        mod_scope,
                        enclosing_scope,
                        trait_id,
                        NamespaceMask.TYPE_ONLY,
                    );
                } else sym_table.lookupLexical(enclosing_scope, trait_id, NamespaceMask.TYPE_ONLY);
                switch (trait_lookup) {
                    .found => |found_trait| {
                        if (before_for_len > 1) {
                            sym_table.markTargetScopeSymbolUsed(enclosing_scope, found_trait);
                        } else {
                            sym_table.markLexicalSymbolUsed(enclosing_scope, trait_id, found_trait);
                        }
                        const unwrapped_trait = sym_table.unwrapAliasSymbolIdx(found_trait);
                        if (!unwrapped_trait.isNone() and sym_table.getSymbol(unwrapped_trait).kind == .trait_sym) {
                            trait_sym_idx = unwrapped_trait;
                        }
                    },
                    else => {},
                }
            }
        }

        const target_toks = if (has_seen_for and after_for_len > 0)
            after_for_toks[0..after_for_len]
        else
            before_for_toks[0..before_for_len];

        if (target_toks.len > 0) {
            const target_tok = target_toks[target_toks.len - 1];
            const target_type_name = extractTokenSlice(source, token_buffer, target_tok);
            if (target_type_name.len > 0) {
                const target_sym_id = try interner.intern(target_type_name);
                const lookup: LookupResult = if (target_toks.len > 1) blk: {
                    const mod_scope = try resolveModulePathSegments(
                        sym_table,
                        interner,
                        file_id,
                        enclosing_scope,
                        enclosing_scope,
                        target_toks[0 .. target_toks.len - 1],
                        source,
                        token_buffer,
                        null,
                    );
                    if (mod_scope.isNone()) break :blk .not_found;
                    break :blk sym_table.lookupInTargetScope(
                        mod_scope,
                        enclosing_scope,
                        target_sym_id,
                        NamespaceMask.TYPE_ONLY,
                    );
                } else sym_table.lookupLexical(enclosing_scope, target_sym_id, NamespaceMask.TYPE_ONLY);
                switch (lookup) {
                    .found => |raw_sym_idx| {
                        const unwrapped_target = sym_table.unwrapAliasSymbolIdx(raw_sym_idx);
                        var sym_idx = if (!unwrapped_target.isNone()) unwrapped_target else raw_sym_idx;
                        const raw_sym = sym_table.getSymbol(sym_idx).*;
                        if (raw_sym.has_cfg_attr and !raw_sym.scope_id.isNone()) {
                            const impl_cfg_env = sym_table.resolveCfgEnvForFile(file_id);
                            const is_impl_active = if (!item_cst.isNone())
                                (evaluateCstNodeCfgWithEnv(
                                    &impl_cfg_env,
                                    file_id,
                                    source,
                                    token_buffer,
                                    cst_arena,
                                    item_cst,
                                    null,
                                ) catch true)
                            else
                                true;
                            const target_cfg_env = sym_table.resolveCfgEnvForFile(raw_sym.decl_span.file_id);
                            for (sym_table.getScopeMembers(raw_sym.scope_id)) |cand_idx| {
                                const cand = sym_table.getSymbol(cand_idx).*;
                                if (cand.name != raw_sym.name or cand.namespace != .type_ns) continue;
                                const is_cand_active = if (cand.has_cfg_attr and !cand.cst_node.isNone() and
                                    cand.decl_span.file_id == file_id)
                                    (evaluateCstNodeCfgWithEnv(
                                        &target_cfg_env,
                                        file_id,
                                        source,
                                        token_buffer,
                                        cst_arena,
                                        cand.cst_node,
                                        null,
                                    ) catch true)
                                else
                                    !cand.flags.is_cfg_disabled;
                                if (is_cand_active == is_impl_active) {
                                    sym_idx = cand_idx;
                                    break;
                                }
                            }
                        }
                        const sym = sym_table.getSymbol(sym_idx).*;
                        const chosen_scope = if (!sym.target_scope.isNone())
                            sym.target_scope
                        else blk_mk_scope: {
                            const created_scope = try sym_table.scope_arena.allocScope(
                                .nominal_type_scope,
                                enclosing_scope,
                                if (!sym.def_id.isNone()) sym.def_id else def_id,
                                file_id,
                                .{},
                            );
                            sym_table.getSymbolMut(sym_idx).target_scope = created_scope;
                            sym_table.scope_arena.setScopeOwnerSymbol(created_scope, sym_idx);
                            break :blk_mk_scope created_scope;
                        };
                        if (!sym.type_id.isError() and sym.type_id.toU32() < sym_table.prim_inherent_scopes.len) {
                            sym_table.prim_inherent_scopes[sym.type_id.toU32()] = chosen_scope;
                        }
                        if (!sym.type_id.isError()) {
                            const self_kw_id = try interner.intern("Self");
                            if (sym_table.lookupInScopeDirect(chosen_scope, self_kw_id, NamespaceMask.TYPE_ONLY).isNone()) {
                                _ = try sym_table.defineSymbol(.{
                                    .name = self_kw_id,
                                    .name_text = interner.get(self_kw_id),
                                    .kind = .type_alias_sym,
                                    .namespace = .type_ns,
                                    .visibility = .private,
                                    .flags = .{ .is_used = true, .is_builtin = true },
                                    .scope_id = chosen_scope,
                                    .type_id = sym.type_id,
                                }, null);
                            }
                        }
                        return .{
                            .target_scope = chosen_scope,
                            .trait_sym_idx = trait_sym_idx,
                        };
                    },
                    else => {},
                }
            }
        }
    }

    return .{
        .target_scope = try sym_table.scope_arena.allocScope(
            .impl_scope,
            enclosing_scope,
            def_id,
            file_id,
            .{},
        ),
        .trait_sym_idx = trait_sym_idx,
    };
}

/// Collects `.struct_field` / `.bit_field_member` CST nodes inside `struct`, `union`, or `bit_field` into `member_scope`.
fn collectStructOrBitFieldMembers(
    sym_table: *SymbolTable,
    interner: *StringInterner,
    file_id: FileId,
    member_scope: ScopeId,
    owner_def_id: DefId,
    item_cst: CstNodeIndex,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    diagnostic_sink: ?*DiagnosticSink,
) !void {
    return collectStructOrBitFieldMembersWithDefaults(
        sym_table,
        interner,
        file_id,
        member_scope,
        owner_def_id,
        item_cst,
        source,
        token_buffer,
        cst_arena,
        .private,
        false,
        diagnostic_sink,
    );
}

/// Collects `.struct_field`, `.tuple_struct_field`, and `.bit_field_member` CST nodes into `member_scope` (`ADR-31C`).
fn collectStructOrBitFieldMembersWithDefaults(
    sym_table: *SymbolTable,
    interner: *StringInterner,
    file_id: FileId,
    member_scope: ScopeId,
    owner_def_id: DefId,
    item_cst: CstNodeIndex,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    default_field_vis: Visibility,
    is_enum_variant_fields: bool,
    diagnostic_sink: ?*DiagnosticSink,
) !void {
    if (item_cst.isNone() or item_cst.asInt() >= cst_arena.countNodes()) return;
    const start_idx: usize = item_cst.asInt();
    const root_rec = cst_arena.getNode(item_cst);
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, root_rec.subtree_size), 1),
        cst_arena.countNodes(),
    );

    var ordinal: u16 = 0;
    var cursor: usize = start_idx + 1;
    while (cursor < end_idx) {
        const cst_id = CstNodeIndex.fromInt(@intCast(cursor));
        const node = cst_arena.getNode(cst_id);
        const is_tuple_field = (node.kind == .tuple_struct_field);
        if (node.kind == .struct_field or node.kind == .bit_field_member or is_tuple_field) {
            const field_end = @min(cursor + @max(@as(usize, node.subtree_size), 1), end_idx);
            var field_vis: Visibility = default_field_vis;
            var field_tok: TokenIndex = .none;
            var first_real_tok: TokenIndex = .none;
            var bit_width: u16 = 0;
            var has_seen_colon = false;
            var is_anon_padding = false;
            var has_seen_pipe = false;
            var has_field_cfg = false;
            var has_field_non_null = false;
            var field_allow_mask = AllowLintMask{};
            var field_dep_meta = DeprecatedMeta{};
            var has_field_dep = false;

            var inner_cur = cursor + 1;
            while (inner_cur < field_end) : (inner_cur += 1) {
                const sub = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(inner_cur)));
                if (sub.kind == .attribute) {
                    const attr_end = @min(inner_cur + @max(@as(usize, sub.subtree_size), 1), field_end);
                    var at_tok: TokenIndex = .none;
                    var attr_cur = inner_cur + 1;
                    while (attr_cur < attr_end) : (attr_cur += 1) {
                        const leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(attr_cur)));
                        if (leaf.subtree_size <= 1 and !leaf.token.isNone() and
                            leaf.token.asInt() < token_buffer.countTokens())
                        {
                            const lk = token_buffer.getToken(leaf.token).kind;
                            if (lk == .at and at_tok.isNone()) {
                                at_tok = leaf.token;
                                continue;
                            }
                            if (isIdentifierToken(lk)) {
                                const attr_lex = extractTokenSlice(source, token_buffer, leaf.token);
                                if (std.mem.eql(u8, attr_lex, "cfg")) {
                                    has_field_cfg = true;
                                } else if (std.mem.eql(u8, attr_lex, "allow")) {
                                    const parsed_allow = try extractAndValidateAllowAttrRange(
                                        source,
                                        file_id,
                                        token_buffer,
                                        cst_arena,
                                        at_tok,
                                        leaf.token,
                                        attr_cur + 1,
                                        attr_end,
                                        diagnostic_sink,
                                    );
                                    field_allow_mask = field_allow_mask.merge(parsed_allow);
                                } else if (std.mem.eql(u8, attr_lex, "deprecated")) {
                                    try parseDeprecatedOrFixInlineAttrRange(
                                        source,
                                        file_id,
                                        token_buffer,
                                        cst_arena,
                                        interner,
                                        false,
                                        at_tok,
                                        leaf.token,
                                        attr_cur + 1,
                                        attr_end,
                                        &field_dep_meta,
                                        &has_field_dep,
                                    );
                                } else if (std.mem.eql(u8, attr_lex, "fix_inline")) {
                                    try parseDeprecatedOrFixInlineAttrRange(
                                        source,
                                        file_id,
                                        token_buffer,
                                        cst_arena,
                                        interner,
                                        true,
                                        at_tok,
                                        leaf.token,
                                        attr_cur + 1,
                                        attr_end,
                                        &field_dep_meta,
                                        &has_field_dep,
                                    );
                                } else if (std.mem.eql(u8, attr_lex, "non_null")) {
                                    has_field_non_null = true;
                                }
                                break;
                            }
                        }
                    }
                    if (sub.subtree_size > 1) {
                        inner_cur += @as(usize, sub.subtree_size) - 1;
                    }
                    continue;
                }
                if (sub.kind == .visibility_modifier) {
                    field_vis = extractVisibilityFromCst(
                        source,
                        token_buffer,
                        cst_arena,
                        CstNodeIndex.fromInt(@intCast(inner_cur)),
                    );
                    if (sub.subtree_size > 1) {
                        inner_cur += @as(usize, sub.subtree_size) - 1;
                    }
                    continue;
                }
                const is_leaf = sub.subtree_size <= 1 and !sub.flags.is_bracketed;
                if (!is_leaf or sub.flags.is_missing_or_injected or sub.token.isNone()) continue;
                if (sub.token.asInt() >= token_buffer.countTokens()) continue;
                if (first_real_tok.isNone()) first_real_tok = sub.token;

                const tok_kind = token_buffer.getToken(sub.token).kind;
                if (!is_tuple_field) {
                    if (!has_seen_colon and tok_kind == .underscore) {
                        is_anon_padding = true;
                    } else if (tok_kind == .colon) {
                        has_seen_colon = true;
                    } else if (!has_seen_colon and !is_anon_padding and field_tok.isNone() and isIdentifierToken(tok_kind)) {
                        field_tok = sub.token;
                    } else if (tok_kind == .pipe) {
                        has_seen_pipe = true;
                    } else if (has_seen_pipe and tok_kind == .int_lit) {
                        const width_str = extractTokenSlice(source, token_buffer, sub.token);
                        var acc_width: u32 = 0;
                        var has_digit = false;
                        for (width_str) |ch| {
                            if (ch == '_') continue;
                            if (ch >= '0' and ch <= '9') {
                                has_digit = true;
                                acc_width = @min(acc_width *| 10 +| @as(u32, ch - '0'), @as(u32, std.math.maxInt(u16)));
                            } else {
                                break;
                            }
                        }
                        bit_width = if (has_digit) @intCast(acc_width) else std.math.maxInt(u16);
                        has_seen_pipe = false;
                    }
                }
            }

            if (is_tuple_field) {
                var ord_buf: [16]u8 = undefined;
                const ord_name = std.fmt.bufPrint(&ord_buf, "{d}", .{ordinal}) catch unreachable;
                const field_sym = try interner.intern(ord_name);
                const is_field_dep = has_field_dep and field_dep_meta.is_deprecated;
                const decl_span = if (!first_real_tok.isNone())
                    token_buffer.getTokenSpan(file_id, first_real_tok)
                else
                    Span.init(file_id, 0, 0);
                const field_sym_idx = try sym_table.defineSymbol(.{
                    .name = field_sym,
                    .name_text = interner.get(field_sym),
                    .kind = .field_sym,
                    .namespace = .value_ns,
                    .visibility = field_vis,
                    .flags = .{
                        .is_pub = (field_vis == .public),
                        .is_used = false,
                    },
                    .extra_flags = .{
                        .is_deprecated = is_field_dep,
                        .is_non_null = has_field_non_null,
                    },
                    .scope_id = member_scope,
                    .owner_def_id = owner_def_id,
                    .cst_node = cst_id,
                    .decl_span = decl_span,
                    .member_ordinal = ordinal,
                    .has_cfg_attr = has_field_cfg,
                }, diagnostic_sink);
                if (!field_allow_mask.isEmpty()) {
                    try sym_table.mergeSymbolAllowMask(field_sym_idx, field_allow_mask);
                }
                if (has_field_dep) {
                    try sym_table.setDeprecatedMeta(field_sym_idx, field_dep_meta);
                }
                ordinal +|= 1;
            } else if (!is_anon_padding and !field_tok.isNone()) {
                const field_name = extractTokenSlice(source, token_buffer, field_tok);
                if (field_name.len > 0) {
                    var has_field_default = false;
                    var direct_cur = cursor + 1;
                    while (direct_cur < field_end) {
                        const direct_sub = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(direct_cur)));
                        if (direct_sub.subtree_size > 1) {
                            direct_cur += direct_sub.subtree_size;
                            continue;
                        }
                        if (!direct_sub.flags.is_missing_or_injected and !direct_sub.token.isNone() and
                            direct_sub.token.asInt() < token_buffer.countTokens() and
                            token_buffer.getToken(direct_sub.token).kind == .eq)
                        {
                            has_field_default = true;
                            break;
                        }
                        direct_cur += 1;
                    }
                    const field_sym = try interner.intern(field_name);
                    const is_field_dep = has_field_dep and field_dep_meta.is_deprecated;
                    const field_sym_idx = try sym_table.defineSymbol(.{
                        .name = field_sym,
                        .name_text = interner.get(field_sym),
                        .kind = .field_sym,
                        .namespace = .value_ns,
                        .visibility = field_vis,
                        .flags = .{
                            .is_pub = (field_vis == .public),
                            .is_used = is_enum_variant_fields,
                        },
                        .extra_flags = .{
                            .is_deprecated = is_field_dep,
                            .is_non_null = has_field_non_null,
                        },
                        .sym_extra_flags = .{
                            .has_field_default = has_field_default,
                        },
                        .scope_id = member_scope,
                        .owner_def_id = owner_def_id,
                        .cst_node = cst_id,
                        .decl_span = token_buffer.getTokenSpan(file_id, field_tok),
                        .member_ordinal = ordinal,
                        .bit_width = bit_width,
                        .has_cfg_attr = has_field_cfg,
                    }, diagnostic_sink);
                    if (!field_allow_mask.isEmpty()) {
                        try sym_table.mergeSymbolAllowMask(field_sym_idx, field_allow_mask);
                    }
                    if (has_field_dep) {
                        try sym_table.setDeprecatedMeta(field_sym_idx, field_dep_meta);
                    }
                    ordinal +|= 1;
                }
            }
            cursor = field_end;
            continue;
        }
        cursor += 1;
    }
}

/// Collects `.enum_variant` CST nodes inside an `enum` declaration into `variant_scope`.
fn collectEnumVariants(
    sym_table: *SymbolTable,
    interner: *StringInterner,
    file_id: FileId,
    variant_scope: ScopeId,
    owner_def_id: DefId,
    enum_visibility: Visibility,
    item_cst: CstNodeIndex,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    diagnostic_sink: ?*DiagnosticSink,
) !void {
    if (item_cst.isNone() or item_cst.asInt() >= cst_arena.countNodes()) return;
    const start_idx: usize = item_cst.asInt();
    const root_rec = cst_arena.getNode(item_cst);
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, root_rec.subtree_size), 1),
        cst_arena.countNodes(),
    );

    var ordinal: u16 = 0;
    var cursor: usize = start_idx + 1;
    while (cursor < end_idx) {
        const cst_id = CstNodeIndex.fromInt(@intCast(cursor));
        const node = cst_arena.getNode(cst_id);
        if (node.kind == .enum_variant) {
            const var_end = @min(cursor + @max(@as(usize, node.subtree_size), 1), end_idx);
            var var_tok: TokenIndex = .none;
            var is_var_from_error = false;
            var has_var_cfg = false;
            var var_allow_mask = AllowLintMask{};
            var var_dep_meta = DeprecatedMeta{};
            var has_var_dep = false;

            var inner_cur = cursor + 1;
            while (inner_cur < var_end) : (inner_cur += 1) {
                const sub = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(inner_cur)));
                if (sub.kind == .attribute) {
                    const attr_end = @min(inner_cur + @max(@as(usize, sub.subtree_size), 1), var_end);
                    var at_tok: TokenIndex = .none;
                    var attr_cur = inner_cur + 1;
                    while (attr_cur < attr_end) : (attr_cur += 1) {
                        const leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(attr_cur)));
                        if (leaf.subtree_size <= 1 and !leaf.token.isNone() and
                            leaf.token.asInt() < token_buffer.countTokens())
                        {
                            const attr_tok_kind = token_buffer.getToken(leaf.token).kind;
                            if (attr_tok_kind == .at and at_tok.isNone()) {
                                at_tok = leaf.token;
                                continue;
                            }
                            if (isIdentifierToken(attr_tok_kind)) {
                                const attr_lex = extractTokenSlice(source, token_buffer, leaf.token);
                                if (std.mem.eql(u8, attr_lex, "from")) {
                                    is_var_from_error = true;
                                } else if (std.mem.eql(u8, attr_lex, "cfg")) {
                                    has_var_cfg = true;
                                } else if (std.mem.eql(u8, attr_lex, "allow")) {
                                    const parsed_allow = try extractAndValidateAllowAttrRange(
                                        source,
                                        file_id,
                                        token_buffer,
                                        cst_arena,
                                        at_tok,
                                        leaf.token,
                                        attr_cur + 1,
                                        attr_end,
                                        diagnostic_sink,
                                    );
                                    var_allow_mask = var_allow_mask.merge(parsed_allow);
                                } else if (std.mem.eql(u8, attr_lex, "deprecated")) {
                                    try parseDeprecatedOrFixInlineAttrRange(
                                        source,
                                        file_id,
                                        token_buffer,
                                        cst_arena,
                                        interner,
                                        false,
                                        at_tok,
                                        leaf.token,
                                        attr_cur + 1,
                                        attr_end,
                                        &var_dep_meta,
                                        &has_var_dep,
                                    );
                                } else if (std.mem.eql(u8, attr_lex, "fix_inline")) {
                                    try parseDeprecatedOrFixInlineAttrRange(
                                        source,
                                        file_id,
                                        token_buffer,
                                        cst_arena,
                                        interner,
                                        true,
                                        at_tok,
                                        leaf.token,
                                        attr_cur + 1,
                                        attr_end,
                                        &var_dep_meta,
                                        &has_var_dep,
                                    );
                                }
                                break;
                            }
                        }
                    }
                    if (sub.subtree_size > 1) {
                        inner_cur += @as(usize, sub.subtree_size) - 1;
                    }
                    continue;
                }
                const is_leaf = sub.subtree_size <= 1 and !sub.flags.is_bracketed;
                if (!is_leaf or sub.flags.is_missing_or_injected or sub.token.isNone()) continue;
                if (sub.token.asInt() >= token_buffer.countTokens()) continue;

                const tok_kind = token_buffer.getToken(sub.token).kind;
                if (isIdentifierToken(tok_kind)) {
                    var_tok = sub.token;
                    break;
                }
            }

            if (!var_tok.isNone()) {
                const var_name = extractTokenSlice(source, token_buffer, var_tok);
                if (var_name.len > 0) {
                    var has_struct_fields = false;
                    var scan_cur = cursor + 1;
                    while (scan_cur < var_end) : (scan_cur += 1) {
                        if (cst_arena.getNode(CstNodeIndex.fromInt(@intCast(scan_cur))).kind == .struct_field) {
                            has_struct_fields = true;
                            break;
                        }
                    }
                    const var_field_scope: ScopeId = if (has_struct_fields) blk_vf_sc: {
                        const created_vf_sc = try sym_table.scope_arena.allocScope(
                            .nominal_type_scope,
                            variant_scope,
                            owner_def_id,
                            file_id,
                            .{},
                        );
                        const enum_owner = sym_table.scope_arena.getScope(variant_scope).owner_symbol;
                        if (!enum_owner.isNone()) {
                            sym_table.scope_arena.setScopeOwnerSymbol(created_vf_sc, enum_owner);
                        }
                        break :blk_vf_sc created_vf_sc;
                    } else .none;

                    const var_sym = try interner.intern(var_name);
                    const is_var_dep = has_var_dep and var_dep_meta.is_deprecated;
                    const var_sym_idx = try sym_table.defineSymbol(.{
                        .name = var_sym,
                        .name_text = interner.get(var_sym),
                        .kind = .enum_variant_sym,
                        .namespace = .value_ns,
                        .visibility = enum_visibility,
                        .flags = .{
                            .is_pub = (enum_visibility == .public),
                            .is_from_error = is_var_from_error,
                        },
                        .extra_flags = .{ .is_deprecated = is_var_dep },
                        .scope_id = variant_scope,
                        .target_scope = var_field_scope,
                        .owner_def_id = owner_def_id,
                        .cst_node = cst_id,
                        .decl_span = token_buffer.getTokenSpan(file_id, var_tok),
                        .member_ordinal = ordinal,
                        .has_cfg_attr = has_var_cfg,
                    }, diagnostic_sink);
                    if (!var_field_scope.isNone()) {
                        try collectStructOrBitFieldMembersWithDefaults(
                            sym_table,
                            interner,
                            file_id,
                            var_field_scope,
                            owner_def_id,
                            cst_id,
                            source,
                            token_buffer,
                            cst_arena,
                            enum_visibility,
                            true,
                            diagnostic_sink,
                        );
                    }
                    if (!var_allow_mask.isEmpty()) {
                        try sym_table.mergeSymbolAllowMask(var_sym_idx, var_allow_mask);
                    }
                    if (has_var_dep) {
                        try sym_table.setDeprecatedMeta(var_sym_idx, var_dep_meta);
                    }
                    ordinal +|= 1;
                }
            }
            cursor = var_end;
            continue;
        }
        cursor += 1;
    }
}

/// Evaluates all leading `@cfg(…)` attributes on `cst_node` against `cfg_env` (`DR-22` `SE-18`).
pub fn evaluateCstNodeCfgWithEnv(
    cfg_env: *const CfgEnv,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    cst_node: CstNodeIndex,
    diagnostic_sink: ?*DiagnosticSink,
) anyerror!bool {
    if (cst_node.isNone() or cst_node.asInt() >= cst_arena.countNodes()) return true;
    const start_idx: usize = cst_node.asInt();
    const root_rec = cst_arena.getNode(cst_node);
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, root_rec.subtree_size), 1),
        cst_arena.countNodes(),
    );

    var is_all_enabled = true;
    var cursor: usize = start_idx + 1;
    while (cursor < end_idx) : (cursor += 1) {
        const sub = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
        if (sub.kind == .block or sub.kind == .fn_expr_body or sub.kind == .param_list or
            sub.kind == .type_params or sub.kind == .struct_introducer or
            sub.kind == .enum_introducer or sub.kind == .union_introducer or
            sub.kind == .use_module_spec or isUseSymbolTreeKind(sub.kind))
        {
            break;
        }
        if (sub.subtree_size <= 1 and !sub.token.isNone() and
            sub.token.asInt() < token_buffer.countTokens() and
            token_buffer.getToken(sub.token).kind == .lbrace)
        {
            break;
        }
        if (sub.kind == .attribute) {
            const attr_end = @min(cursor + @max(@as(usize, sub.subtree_size), 1), end_idx);
            const attr_enabled = try evaluateSingleCfgAttrRangeWithEnv(
                cfg_env,
                file_id,
                source,
                token_buffer,
                cst_arena,
                cursor,
                attr_end,
                diagnostic_sink,
            );
            if (!attr_enabled) is_all_enabled = false;
            if (sub.subtree_size > 1) cursor += @as(usize, sub.subtree_size) - 1;
        }
    }
    return is_all_enabled;
}

/// Evaluates a file-top `@cfg(expr);` directive from `token_buffer` (`ADR-30A.2` `11`-token Early Cutoff & `ADR-26A` `!=`).
pub fn evaluateFileCfgFromTokens(
    cfg_env: *const CfgEnv,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    source: []const u8,
    diagnostic_sink: ?*DiagnosticSink,
) bool {
    const tok_total = token_buffer.countTokens();
    if (tok_total == 0) return true;

    var lparen_pos: ?usize = null;
    var scan_i: usize = 0;
    while (scan_i + 2 < tok_total) : (scan_i += 1) {
        const tok0 = TokenIndex.fromInt(@intCast(scan_i));
        if (token_buffer.getToken(tok0).flags.is_synthesized) continue;
        if (token_buffer.getToken(tok0).kind != .at) continue;

        var cfg_i = scan_i + 1;
        while (cfg_i < tok_total and token_buffer.getToken(TokenIndex.fromInt(@intCast(cfg_i))).flags.is_synthesized) {
            cfg_i += 1;
        }
        if (cfg_i >= tok_total) break;
        const cfg_tok = TokenIndex.fromInt(@intCast(cfg_i));
        if (!isIdentifierToken(token_buffer.getToken(cfg_tok).kind) or
            !std.mem.eql(u8, extractTokenSlice(source, token_buffer, cfg_tok), "cfg"))
        {
            continue;
        }

        var paren_i = cfg_i + 1;
        while (paren_i < tok_total and token_buffer.getToken(TokenIndex.fromInt(@intCast(paren_i))).flags.is_synthesized) {
            paren_i += 1;
        }
        if (paren_i < tok_total and token_buffer.getToken(TokenIndex.fromInt(@intCast(paren_i))).kind == .lparen) {
            lparen_pos = paren_i;
            break;
        }
    }
    const open_idx = lparen_pos orelse return true;

    var inner_tokens: [128]TokenIndex = undefined;
    var inner_len: usize = 0;
    var paren_depth: u32 = 1;
    var cur_i = open_idx + 1;
    while (cur_i < tok_total and paren_depth > 0) : (cur_i += 1) {
        const cur_tok = TokenIndex.fromInt(@intCast(cur_i));
        const cur_rec = token_buffer.getToken(cur_tok);
        if (cur_rec.flags.is_synthesized) continue;
        if (cur_rec.kind == .lparen) {
            paren_depth += 1;
        } else if (cur_rec.kind == .rparen) {
            paren_depth -= 1;
            if (paren_depth == 0) break;
        }
        if (inner_len < inner_tokens.len) {
            inner_tokens[inner_len] = cur_tok;
            inner_len += 1;
        }
    }
    if (inner_len == 0) return true;

    var stack_buf: [4096]u8 = undefined;
    var fba = std.heap.FixedBufferAllocator.init(&stack_buf);
    var local_enabled_set: std.StringHashMapUnmanaged(void) = .empty;
    var local_declared_set: std.StringHashMapUnmanaged(void) = .empty;
    var indexed_env = cfg_env.*;
    if (indexed_env.enabled_feature_set == null and indexed_env.enabled_features.len > 0) {
        const fba_alloc = fba.allocator();
        for (indexed_env.enabled_features) |en_feat| {
            local_enabled_set.put(fba_alloc, en_feat, {}) catch break;
        }
        indexed_env.enabled_feature_set = &local_enabled_set;
    }
    if (indexed_env.declared_feature_set == null) {
        if (indexed_env.declared_features) |decl_feats| {
            const fba_alloc = fba.allocator();
            for (decl_feats) |decl_feat| {
                local_declared_set.put(fba_alloc, decl_feat, {}) catch break;
            }
            indexed_env.declared_feature_set = &local_declared_set;
        }
    }

    var pos: usize = 0;
    var has_cfg_err = false;
    const eval_res = parseCfgOrExprWithEnv(
        &indexed_env,
        file_id,
        source,
        token_buffer,
        inner_tokens[0..inner_len],
        &pos,
        &has_cfg_err,
        diagnostic_sink,
    ) catch true;
    if (has_cfg_err or pos < inner_len) return true;
    return eval_res;
}

/// Evaluates a file-top `@cfg(expr);` AST predicate (`ADR-30A.2` `11`-token Early Cutoff & `ADR-26A` `!=`).
pub fn evaluateFileCfgAstPredicate(
    cfg_env: *const CfgEnv,
    file_id: FileId,
    ast: *const AstArena,
    token_buffer: *const TokenBuffer,
    source: []const u8,
    pred_node: NodeIndex,
    diagnostic_sink: ?*DiagnosticSink,
) bool {
    _ = ast;
    _ = pred_node;
    return evaluateFileCfgFromTokens(cfg_env, file_id, token_buffer, source, diagnostic_sink);
}

/// Callback matching `ParserOptions.file_cfg_eval_fn` for `11`-token file-top `@cfg(…);` Early Cutoff.
pub fn fileCfgEvalParserCallback(
    ctx: ?*const anyopaque,
    ast: *const AstArena,
    tokens: *const TokenBuffer,
    source: []const u8,
    pred_node: NodeIndex,
) bool {
    const eval_ctx_ptr: *const FileCfgEvalContext = @ptrCast(@alignCast(ctx orelse return true));
    return evaluateFileCfgAstPredicate(
        &eval_ctx_ptr.cfg_env,
        eval_ctx_ptr.file_id,
        ast,
        tokens,
        source,
        pred_node,
        eval_ctx_ptr.diagnostic_sink,
    );
}

/// Returns `true` if `sink_opt` already holds a VFS/module error (`E0023`–`E0025`, `E0218`, `E0250`–`E0254`) overlapping `span`.
fn hasModuleResolutionErrorInSpan(sink_opt: ?*const DiagnosticSink, span: Span) bool {
    const sink = sink_opt orelse return false;
    for (sink.asSlice()) |diag_item| {
        if (diag_item.severity != .err or diag_item.primary_span.file_id != span.file_id) continue;
        const overlaps = diag_item.primary_span.start_byte <= span.end_byte and
            span.start_byte <= diag_item.primary_span.end_byte;
        if (!overlaps) continue;
        switch (diag_item.code) {
            .e0013_invalid_manifest_or_pkg_name,
            .e0023_invalid_or_missing_module_file,
            .e0024_module_root_escape_or_reexport_cycle,
            .e0025_private_or_jailed_module_import,
            .e0218_direct_core_import_forbidden,
            .e0250_retired_mod_declaration,
            .e0251_glob_import_forbidden,
            .e0252_invalid_use_placement_or_alias,
            .e0253_retired_use_tree_self_item,
            .e0254_retired_dot_or_super_module_path,
            => return true,
            else => {},
        }
    }
    return false;
}

/// Emits `E0025` (`e0025_private_or_jailed_module_import`) into `sink` when `verdict != .allowed`.
pub fn emitModuleImportAccessDiagnostic(
    sym_table: *const SymbolTable,
    sink: *DiagnosticSink,
    target_fid: FileId,
    verdict: ModuleImportAccessVerdict,
    spec_span: Span,
) !void {
    if (verdict == .allowed or spec_span.file_id.isNone()) return;
    if (hasDiagnosticAtSpan(sink, .e0025_private_or_jailed_module_import, spec_span)) return;

    const arena_alloc = sink.arena.asAllocator();
    const stem_raw = sym_table.getFileModStem(target_fid);
    const display_mod = if (stem_raw.len > 0) stem_raw else sym_table.getFileModRelPath(target_fid);
    const mod_label = if (display_mod.len > 0) display_mod else "<module>";

    const message: []const u8 = switch (verdict) {
        .allowed => unreachable,
        .jailed_internal => blk: {
            const owner_prefix = findInternalJailOwnerPrefix(stem_raw) orelse "";
            const owner_display = if (owner_prefix.len > 0) owner_prefix else "its owning package";
            break :blk try std.fmt.allocPrint(
                arena_alloc,
                "module `{s}` is internal to `{s}` and cannot be imported here",
                .{ mod_label, owner_display },
            );
        },
        .excluded_by_exports => try std.fmt.allocPrint(
            arena_alloc,
            "module `{s}` is excluded by the target package's `[package].exports` surface",
            .{mod_label},
        ),
        .zero_pub_external => try std.fmt.allocPrint(
            arena_alloc,
            "module `{s}` exports no `pub` items and cannot be imported outside its package",
            .{mod_label},
        ),
    };
    const primary_label: []const u8 = switch (verdict) {
        .allowed => unreachable,
        .jailed_internal => "`**/internal/**` module is jailed to its owning directory subtree",
        .excluded_by_exports => "subpath is not exported in `[package].exports`",
        .zero_pub_external => "external module exports zero `pub` declarations",
    };
    const labels = try arena_alloc.alloc(LabeledSpan, 1);
    labels[0] = .{
        .span = spec_span,
        .label = primary_label,
        .style = .primary,
    };
    _ = try sink.emit(.{
        .code = .e0025_private_or_jailed_module_import,
        .severity = .err,
        .primary_span = spec_span,
        .message = message,
        .labels = labels,
    });
}

/// Checks whether `(start_target_fid, start_wanted_sym)` forms a cyclic `[Vis] use` re-export chain (`E0024`).
fn isPartOfCyclicUseReexport(
    sym_table: *const SymbolTable,
    caller_fid: FileId,
    start_target_fid: FileId,
    start_wanted_sym: SymbolId,
) bool {
    if (caller_fid.isNone() or start_target_fid.isNone() or start_wanted_sym.isNone()) return false;
    if (sym_table.unresolved_use_edges.items.len == 0) return false;

    var visited_fids: [MAX_REEXPORT_DEPTH + 2]FileId = undefined;
    var visited_syms: [MAX_REEXPORT_DEPTH + 2]SymbolId = undefined;
    var visited_len: usize = 0;

    var cur_fid = start_target_fid;
    var cur_sym = start_wanted_sym;
    var depth: usize = 0;
    while (depth <= MAX_REEXPORT_DEPTH) : (depth += 1) {
        if (cur_fid == caller_fid and cur_sym == start_wanted_sym) return true;
        for (visited_fids[0..visited_len], visited_syms[0..visited_len]) |v_fid, v_sym| {
            if (v_fid == cur_fid and v_sym == cur_sym) return true;
        }
        if (visited_len < visited_fids.len) {
            visited_fids[visited_len] = cur_fid;
            visited_syms[visited_len] = cur_sym;
            visited_len += 1;
        }

        var next_edge: ?UnresolvedUseEdge = null;
        for (sym_table.unresolved_use_edges.items) |edge| {
            if (edge.caller_fid == cur_fid and edge.bound_sym == cur_sym) {
                next_edge = edge;
                break;
            }
        }
        const matched_edge = next_edge orelse return false;
        cur_fid = matched_edge.target_fid;
        cur_sym = matched_edge.wanted_sym;
    }
    return true;
}

/// Emits `E0024` (`e0024_module_root_escape_or_reexport_cycle`) for a cyclic `[Vis] use` re-export chain.
fn emitCyclicUseReexportDiagnostic(
    sink: *DiagnosticSink,
    sym_name: []const u8,
    span: Span,
) !void {
    if (span.file_id.isNone()) return;
    if (hasDiagnosticAtSpan(sink, .e0024_module_root_escape_or_reexport_cycle, span)) return;
    const arena_alloc = sink.arena.asAllocator();
    const labels = try arena_alloc.alloc(LabeledSpan, 1);
    labels[0] = .{
        .span = span,
        .label = "cyclic `use` re-export cannot be resolved",
        .style = .primary,
    };
    _ = try sink.emit(.{
        .code = .e0024_module_root_escape_or_reexport_cycle,
        .severity = .err,
        .primary_span = span,
        .message = try std.fmt.allocPrint(
            arena_alloc,
            "cyclic `use` re-export detected while resolving `{s}`",
            .{sym_name},
        ),
        .labels = labels,
    });
}

/// Resolves the target `.module_scope` and optional `FileId` for a `DR-30` `HeaderUseSpecView`.
fn resolveHeaderUseTargetModuleScope(
    sym_table: *SymbolTable,
    interner: *StringInterner,
    caller_fid: FileId,
    caller_mod_scope: ScopeId,
    view: *const HeaderUseSpecView,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    is_final_pass: bool,
    is_dep_suppressed: bool,
    diagnostic_sink: ?*DiagnosticSink,
) !struct { scope: ScopeId, imported_fid: FileId } {
    const active_sink: ?*DiagnosticSink = if (is_final_pass) diagnostic_sink else null;

    // [1] VFS-mounted exact `FileId` fast path (`ADR-30A`–`30B`):
    if (sym_table.lookupUseItemTargetFile(caller_fid, view.use_item_cst)) |mounted_fid| {
        const access_verdict = sym_table.classifyModuleImportAccess(caller_fid, mounted_fid);
        if (access_verdict != .allowed) {
            if (active_sink) |sink| {
                try emitModuleImportAccessDiagnostic(sym_table, sink, mounted_fid, access_verdict, view.spec_span);
            }
            return .{ .scope = .none, .imported_fid = mounted_fid };
        }
        const target_scope = sym_table.file_module_scopes.get(mounted_fid.asInt()) orelse ScopeId.none;
        return .{ .scope = target_scope, .imported_fid = mounted_fid };
    }

    // [2] Inline `"<pkg_or_url>@<ver>[/<sub>]"` string specifier fallback:
    if (view.kind == .inline_package_string) {
        if (sym_table.getFilePackageId(caller_fid).asInt() >= 2) {
            if (active_sink) |sink| {
                const str_span = token_buffer.getTokenSpan(caller_fid, view.string_spec_token);
                if (!hasDiagnosticAtSpan(sink, .e0013_invalid_manifest_or_pkg_name, str_span)) {
                    const labels = [1]LabeledSpan{.{
                        .span = str_span,
                        .label = "inline package imports are only permitted in the root workspace or scripts",
                        .style = .primary,
                    }};
                    _ = try sink.emit(.{
                        .code = .e0013_invalid_manifest_or_pkg_name,
                        .severity = .err,
                        .primary_span = str_span,
                        .message = "external package cannot use inline string `use \"…\"` imports; declare dependencies in `corex.toml`",
                        .labels = &labels,
                    });
                }
            }
            return .{ .scope = .none, .imported_fid = .none };
        }
        const split_spec = vfs_sourcemap.splitInlinePackageSpecSubpath(view.unquoted_string_spec);
        const alias_lex = if (!view.mod_alias_token.isNone())
            extractTokenSlice(source, token_buffer, view.mod_alias_token)
        else
            split_spec.base_spec;
        if (alias_lex.len > 0 and !std.mem.eql(u8, alias_lex, "_")) {
            const alias_sym_id = try interner.intern(alias_lex);
            if (sym_table.lookupExternalPackageScope(caller_fid, alias_sym_id)) |dep_scope| {
                const dep_fid = if (!dep_scope.isNone() and dep_scope.asInt() < sym_table.scope_arena.countScopes())
                    sym_table.scope_arena.getScope(dep_scope).file_id
                else
                    FileId.none;
                return .{ .scope = dep_scope, .imported_fid = dep_fid };
            }
        }
        if (active_sink) |sink| {
            if (!hasModuleResolutionErrorInSpan(sink, view.decl_span)) {
                try emitUnresolvedSymbolDiagnostic(sink, interner, view.unquoted_string_spec, view.spec_span, null);
            }
        }
        return .{ .scope = .none, .imported_fid = .none };
    }

    // [3] Rooted / built-in / standalone-scope path resolution (`cx`, `cx/meta`, `core`, `pkg`, `<dep>`):
    const segs = view.asSegmentTokens();
    if (view.kind != .rooted_path or segs.len == 0) {
        return .{ .scope = .none, .imported_fid = .none };
    }
    const seg0_tok = segs[0];
    const seg0_lex = extractTokenSlice(source, token_buffer, seg0_tok);
    const seg0_span = token_buffer.getTokenSpan(caller_fid, seg0_tok);

    if (std.mem.eql(u8, seg0_lex, "cx")) {
        if (segs.len == 2 and std.mem.eql(u8, extractTokenSlice(source, token_buffer, segs[1]), "meta")) {
            return .{ .scope = try sym_table.ensureCxMetaScope(interner), .imported_fid = .none };
        }
        const cx_root = try sym_table.resolveRootNamespaceScope(
            interner,
            caller_mod_scope,
            "cx",
            seg0_span,
            active_sink,
        );
        if (cx_root.isNone() or segs.len == 1) {
            const cx_fid = if (!cx_root.isNone() and cx_root.asInt() < sym_table.scope_arena.countScopes())
                sym_table.scope_arena.getScope(cx_root).file_id
            else
                FileId.none;
            return .{ .scope = cx_root, .imported_fid = cx_fid };
        }
        const sub_scope = try resolveModulePathSegmentsWithOpts(
            sym_table,
            interner,
            caller_fid,
            caller_mod_scope,
            cx_root,
            segs[1..],
            source,
            token_buffer,
            if (!hasModuleResolutionErrorInSpan(active_sink, view.decl_span)) active_sink else null,
            is_dep_suppressed,
        );
        const sub_fid = if (!sub_scope.isNone() and sub_scope.asInt() < sym_table.scope_arena.countScopes())
            sym_table.scope_arena.getScope(sub_scope).file_id
        else
            FileId.none;
        return .{ .scope = sub_scope, .imported_fid = sub_fid };
    }

    if (std.mem.eql(u8, seg0_lex, "core")) {
        const core_root = try sym_table.resolveRootNamespaceScope(
            interner,
            caller_mod_scope,
            "core",
            seg0_span,
            active_sink,
        );
        if (core_root.isNone() or segs.len == 1) {
            const core_fid = if (!core_root.isNone() and core_root.asInt() < sym_table.scope_arena.countScopes())
                sym_table.scope_arena.getScope(core_root).file_id
            else
                FileId.none;
            return .{ .scope = core_root, .imported_fid = core_fid };
        }
        const sub_scope = try resolveModulePathSegmentsWithOpts(
            sym_table,
            interner,
            caller_fid,
            caller_mod_scope,
            core_root,
            segs[1..],
            source,
            token_buffer,
            if (!hasModuleResolutionErrorInSpan(active_sink, view.decl_span)) active_sink else null,
            is_dep_suppressed,
        );
        const sub_fid = if (!sub_scope.isNone() and sub_scope.asInt() < sym_table.scope_arena.countScopes())
            sym_table.scope_arena.getScope(sub_scope).file_id
        else
            FileId.none;
        return .{ .scope = sub_scope, .imported_fid = sub_fid };
    }

    if (std.mem.eql(u8, seg0_lex, "pkg")) {
        const pkg_root = sym_table.resolveCallerPackageRootScope(caller_fid, caller_mod_scope);
        if (pkg_root.isNone() or segs.len == 1) {
            const pkg_fid = if (!pkg_root.isNone() and pkg_root.asInt() < sym_table.scope_arena.countScopes())
                sym_table.scope_arena.getScope(pkg_root).file_id
            else
                FileId.none;
            return .{ .scope = pkg_root, .imported_fid = pkg_fid };
        }
        const sub_scope = try resolveModulePathSegmentsWithOpts(
            sym_table,
            interner,
            caller_fid,
            caller_mod_scope,
            pkg_root,
            segs[1..],
            source,
            token_buffer,
            if (!hasModuleResolutionErrorInSpan(active_sink, view.decl_span)) active_sink else null,
            is_dep_suppressed,
        );
        const sub_fid = if (!sub_scope.isNone() and sub_scope.asInt() < sym_table.scope_arena.countScopes())
            sym_table.scope_arena.getScope(sub_scope).file_id
        else
            FileId.none;
        return .{ .scope = sub_scope, .imported_fid = sub_fid };
    }

    const seg0_id = try interner.intern(seg0_lex);
    var base_scope: ScopeId = sym_table.lookupExternalPackageScope(caller_fid, seg0_id) orelse .none;
    if (base_scope.isNone() and !sym_table.is_flat_named_module_scopes_suppressed) {
        base_scope = sym_table.named_module_scopes.get(seg0_id.asInt()) orelse .none;
    }
    if (!base_scope.isNone()) {
        const base_fid = if (base_scope.asInt() < sym_table.scope_arena.countScopes())
            sym_table.scope_arena.getScope(base_scope).file_id
        else
            FileId.none;
        if (!base_fid.isNone()) {
            const verdict = sym_table.classifyModuleImportAccess(caller_fid, base_fid);
            if (verdict != .allowed) {
                if (active_sink) |sink| {
                    try emitModuleImportAccessDiagnostic(sym_table, sink, base_fid, verdict, view.spec_span);
                }
                return .{ .scope = .none, .imported_fid = base_fid };
            }
        }
        if (segs.len == 1) return .{ .scope = base_scope, .imported_fid = base_fid };
        const sub_scope = try resolveModulePathSegmentsWithOpts(
            sym_table,
            interner,
            caller_fid,
            caller_mod_scope,
            base_scope,
            segs[1..],
            source,
            token_buffer,
            if (!hasModuleResolutionErrorInSpan(active_sink, view.decl_span)) active_sink else null,
            is_dep_suppressed,
        );
        const sub_fid = if (!sub_scope.isNone() and sub_scope.asInt() < sym_table.scope_arena.countScopes())
            sym_table.scope_arena.getScope(sub_scope).file_id
        else
            FileId.none;
        return .{ .scope = sub_scope, .imported_fid = sub_fid };
    }

    if (active_sink) |sink| {
        if (!hasModuleResolutionErrorInSpan(sink, view.decl_span)) {
            const suggestion = sym_table.suggestClosestSymbol(caller_mod_scope, seg0_lex, NamespaceMask.TYPE_OR_VALUE);
            try emitUnresolvedSymbolDiagnostic(sink, interner, seg0_lex, seg0_span, suggestion);
        }
    }
    return .{ .scope = .none, .imported_fid = .none };
}

/// Returns `true` if `dest_scope` already contains an imported binding named `(bind_sym_id, ns)` owned by `use_item_cst`.
fn hasExistingUseItemBinding(
    sym_table: *const SymbolTable,
    dest_scope: ScopeId,
    use_item_cst: CstNodeIndex,
    bind_sym_id: SymbolId,
    ns: Namespace,
) bool {
    const existing_idx = sym_table.scoped_map.get(packScopedSymbolKey(dest_scope, bind_sym_id, ns)) orelse return false;
    if (existing_idx.isNone() or existing_idx.asInt() >= sym_table.symbols.items.len) return false;
    const existing = sym_table.getSymbol(existing_idx);
    return existing.flags.is_imported and existing.cst_node == use_item_cst;
}

/// Recursively resolves a `DR-30` `.use_symbol_tree` CST subtree (`Sym [as Alias]`, `{A, B}`, or 1-level `Type.{Var1, fn1}`).
fn resolveDualAxisSymbolTreeCst(
    sym_table: *SymbolTable,
    interner: *StringInterner,
    file_id: FileId,
    dest_module_scope: ScopeId,
    lookup_scope: ScopeId,
    imported_fid: FileId,
    def_id: DefId,
    visibility: Visibility,
    use_item_cst: CstNodeIndex,
    has_use_cfg: bool,
    is_dep_suppressed: bool,
    use_header_meta: *const ItemHeaderMetadata,
    tree_cst: CstNodeIndex,
    nesting_depth: u8,
    is_final_pass: bool,
    did_bind_any: *bool,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    diagnostic_sink: ?*DiagnosticSink,
) anyerror!void {
    if (tree_cst.isNone() or tree_cst.asInt() >= cst_arena.countNodes()) return;
    const start_idx: usize = tree_cst.asInt();
    const tree_rec = cst_arena.getNode(tree_cst);
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, tree_rec.subtree_size), 1),
        cst_arena.countNodes(),
    );
    const tok_count = token_buffer.countTokens();
    const active_sink: ?*DiagnosticSink = if (is_final_pass) diagnostic_sink else null;

    var lead_toks: [4]TokenIndex = undefined;
    var lead_count: usize = 0;
    var has_seen_as = false;
    var alias_tok: TokenIndex = .none;
    var has_nested_trees = false;
    var resolved_owner_scope: ?ScopeId = null;

    var cursor: usize = start_idx + 1;
    while (cursor < end_idx) {
        const sub_id = CstNodeIndex.fromInt(@intCast(cursor));
        const sub = cst_arena.getNode(sub_id);
        const step_size: usize = @max(@as(usize, sub.subtree_size), 1);

        if (isUseSymbolTreeKind(sub.kind) or sub.kind == .use_module_spec) {
            has_nested_trees = true;
            var child_lookup_scope = lookup_scope;
            var child_depth = nesting_depth;

            if (lead_count > 0) {
                // 1-level `Type.{Variant1, Variant2 as V2, assoc_fn}` nominal unpacking (`ADR-30B`):
                child_depth = nesting_depth +| 1;
                if (resolved_owner_scope) |cached_owner| {
                    child_lookup_scope = cached_owner;
                } else {
                    const owner_tok = lead_toks[lead_count - 1];
                    const owner_lex = extractTokenSlice(source, token_buffer, owner_tok);
                    const owner_span = token_buffer.getTokenSpan(file_id, owner_tok);
                    if (nesting_depth >= 1) {
                        if (active_sink) |sink| {
                            if (!hasDiagnosticAtSpan(sink, .e0252_invalid_use_placement_or_alias, owner_span)) {
                                const labels = [1]LabeledSpan{.{
                                    .span = owner_span,
                                    .label = "nested symbol unpacking is limited to 1 nominal type level (`Type.{…}`)",
                                    .style = .primary,
                                }};
                                _ = try sink.emit(.{
                                    .code = .e0252_invalid_use_placement_or_alias,
                                    .severity = .err,
                                    .primary_span = owner_span,
                                    .message = "cannot nest `.{…}` deeper than 1 nominal type level in `use` symbol tree",
                                    .labels = &labels,
                                });
                            }
                        }
                        resolved_owner_scope = .none;
                        child_lookup_scope = .none;
                    } else if (owner_lex.len > 0) {
                        const owner_id = try interner.intern(owner_lex);
                        switch (sym_table.lookupInTargetScope(lookup_scope, dest_module_scope, owner_id, NamespaceMask.TYPE_OR_VALUE)) {
                            .found => |owner_idx| {
                                sym_table.markSymbolUsed(owner_idx);
                                sym_table.recordCrossModuleAccess(dest_module_scope, owner_idx);
                                const owner_rec = sym_table.getSymbol(owner_idx).*;
                                if (owner_rec.kind == .module_sym and owner_rec.ast_node.isNone()) {
                                    if (active_sink) |sink| {
                                        if (!hasDiagnosticAtSpan(sink, .e0254_retired_dot_or_super_module_path, owner_span)) {
                                            const labels = [1]LabeledSpan{.{
                                                .span = owner_span,
                                                .label = "navigate modules with `/` before `.` (`use pkg/sub.{…}`)",
                                                .style = .primary,
                                            }};
                                            _ = try sink.emit(.{
                                                .code = .e0254_retired_dot_or_super_module_path,
                                                .severity = .err,
                                                .primary_span = owner_span,
                                                .message = "module paths in `use` must use `/` separators rather than `.`",
                                                .labels = &labels,
                                            });
                                        }
                                    }
                                    child_lookup_scope = .none;
                                } else {
                                    child_lookup_scope = owner_rec.target_scope;
                                }
                                resolved_owner_scope = child_lookup_scope;
                            },
                            .private_error => |priv_idx| {
                                if (active_sink) |sink| {
                                    try emitPrivateAccessDiagnostic(sink, sym_table.getSymbol(priv_idx), owner_span);
                                }
                                resolved_owner_scope = .none;
                                child_lookup_scope = .none;
                            },
                            .not_found => {
                                if (!is_final_pass) {
                                    try sym_table.unresolved_use_edges.append(sym_table.allocator, .{
                                        .caller_fid = file_id,
                                        .bound_sym = owner_id,
                                        .target_fid = imported_fid,
                                        .wanted_sym = owner_id,
                                    });
                                } else if (active_sink) |sink| {
                                    if (isPartOfCyclicUseReexport(sym_table, file_id, imported_fid, owner_id)) {
                                        try emitCyclicUseReexportDiagnostic(sink, owner_lex, owner_span);
                                    } else {
                                        const suggestion = sym_table.suggestClosestInScope(
                                            lookup_scope,
                                            owner_lex,
                                            NamespaceMask.TYPE_OR_VALUE,
                                        );
                                        try emitUnresolvedSymbolDiagnostic(sink, interner, owner_lex, owner_span, suggestion);
                                    }
                                }
                                resolved_owner_scope = .none;
                                child_lookup_scope = .none;
                            },
                        }
                    }
                }
            }

            if (!child_lookup_scope.isNone()) {
                try resolveDualAxisSymbolTreeCst(
                    sym_table,
                    interner,
                    file_id,
                    dest_module_scope,
                    child_lookup_scope,
                    imported_fid,
                    def_id,
                    visibility,
                    use_item_cst,
                    has_use_cfg,
                    is_dep_suppressed,
                    use_header_meta,
                    sub_id,
                    child_depth,
                    is_final_pass,
                    did_bind_any,
                    source,
                    token_buffer,
                    cst_arena,
                    diagnostic_sink,
                );
            }
            cursor += step_size;
            continue;
        }

        if (sub.subtree_size <= 1 and !sub.flags.is_bracketed and !sub.flags.is_missing_or_injected and
            !sub.token.isNone() and sub.token.asInt() < tok_count)
        {
            const tok_kind = token_buffer.getToken(sub.token).kind;
            if (tok_kind == .kw_as) {
                has_seen_as = true;
            } else if (has_seen_as and (isIdentifierToken(tok_kind) or tok_kind == .underscore)) {
                alias_tok = sub.token;
            } else if (!has_seen_as and
                (isIdentifierToken(tok_kind) or tok_kind == .kw_self_type or isModuleSegmentExtraToken(tok_kind)))
            {
                if (lead_count < lead_toks.len) {
                    lead_toks[lead_count] = sub.token;
                    lead_count += 1;
                }
            }
        }
        cursor += 1;
    }

    if (has_nested_trees or lead_count == 0) return;

    // Handle single-leaf 1-level `Type.Variant [as Alias]` (when parser flattens `lead_count == 2` without inner braces):
    var target_scope_for_leaf = lookup_scope;
    var effective_depth = nesting_depth;
    if (lead_count == 2 and nesting_depth == 0) {
        const owner_tok = lead_toks[0];
        const owner_lex = extractTokenSlice(source, token_buffer, owner_tok);
        const owner_span = token_buffer.getTokenSpan(file_id, owner_tok);
        const owner_id = try interner.intern(owner_lex);
        switch (sym_table.lookupInTargetScope(lookup_scope, dest_module_scope, owner_id, NamespaceMask.TYPE_OR_VALUE)) {
            .found => |owner_idx| {
                sym_table.markSymbolUsed(owner_idx);
                sym_table.recordCrossModuleAccess(dest_module_scope, owner_idx);
                const owner_rec = sym_table.getSymbol(owner_idx).*;
                if (owner_rec.kind == .module_sym and owner_rec.ast_node.isNone()) {
                    if (active_sink) |sink| {
                        if (!hasDiagnosticAtSpan(sink, .e0254_retired_dot_or_super_module_path, owner_span)) {
                            const labels = [1]LabeledSpan{.{
                                .span = owner_span,
                                .label = "navigate modules with `/` before `.` (`use pkg/sub.Item`)",
                                .style = .primary,
                            }};
                            _ = try sink.emit(.{
                                .code = .e0254_retired_dot_or_super_module_path,
                                .severity = .err,
                                .primary_span = owner_span,
                                .message = "module paths in `use` must use `/` separators rather than `.`",
                                .labels = &labels,
                            });
                        }
                    }
                    return;
                }
                if (owner_rec.target_scope.isNone()) return;
                target_scope_for_leaf = owner_rec.target_scope;
                effective_depth = 1;
            },
            .private_error => |priv_idx| {
                if (active_sink) |sink| {
                    try emitPrivateAccessDiagnostic(sink, sym_table.getSymbol(priv_idx), owner_span);
                }
                return;
            },
            .not_found => {
                if (!is_final_pass) {
                    try sym_table.unresolved_use_edges.append(sym_table.allocator, .{
                        .caller_fid = file_id,
                        .bound_sym = owner_id,
                        .target_fid = imported_fid,
                        .wanted_sym = owner_id,
                    });
                } else if (active_sink) |sink| {
                    if (isPartOfCyclicUseReexport(sym_table, file_id, imported_fid, owner_id)) {
                        try emitCyclicUseReexportDiagnostic(sink, owner_lex, owner_span);
                    } else {
                        const suggestion = sym_table.suggestClosestInScope(lookup_scope, owner_lex, NamespaceMask.TYPE_OR_VALUE);
                        try emitUnresolvedSymbolDiagnostic(sink, interner, owner_lex, owner_span, suggestion);
                    }
                }
                return;
            },
        }
    }

    const final_tok = lead_toks[lead_count - 1];
    const final_lex = extractTokenSlice(source, token_buffer, final_tok);
    if (final_lex.len == 0) return;
    const final_span = token_buffer.getTokenSpan(file_id, final_tok);
    const final_sym_id = try interner.intern(final_lex);
    const bind_tok = if (!alias_tok.isNone()) alias_tok else final_tok;
    const bind_lex = extractTokenSlice(source, token_buffer, bind_tok);
    if (bind_lex.len == 0) return;

    var leaf_lookup = sym_table.lookupInTargetScope(target_scope_for_leaf, dest_module_scope, final_sym_id, NamespaceMask.ALL);
    if (leaf_lookup == .not_found and effective_depth == 0) {
        leaf_lookup = try sym_table.lookupAttributeSchemaInTargetScope(
            interner,
            target_scope_for_leaf,
            dest_module_scope,
            final_lex,
        );
    }
    switch (leaf_lookup) {
        .found => |resolved_idx| {
            const unwrapped_idx = sym_table.unwrapAliasSymbolIdx(resolved_idx);
            const target_idx = if (!unwrapped_idx.isNone()) unwrapped_idx else resolved_idx;
            const target_rec = sym_table.getSymbol(target_idx).*;

            if (effective_depth >= 1 and target_rec.kind == .field_sym) {
                if (active_sink) |sink| {
                    try emitUnresolvedSymbolDiagnostic(sink, interner, final_lex, final_span, null);
                }
                return;
            }

            if (std.mem.eql(u8, bind_lex, "_")) {
                if (is_final_pass and visibility == .private) {
                    sym_table.markSymbolUsed(target_idx);
                    sym_table.recordCrossModuleAccess(dest_module_scope, target_idx);
                    try sym_table.use_leaf_records.append(sym_table.allocator, .{
                        .file_id = file_id,
                        .def_id = def_id,
                        .scope_id = dest_module_scope,
                        .use_item_cst = use_item_cst,
                        .leaf_tree_cst = tree_cst,
                        .report_span = computeCstSubtreeTokenSpan(file_id, token_buffer, cst_arena, tree_cst),
                        .target_sym = target_idx,
                        .imported_fid = imported_fid,
                        .defining_fid = target_rec.decl_span.file_id,
                        .visibility = visibility,
                        .is_exempt_underscore = true,
                    });
                }
                return;
            }

            const bind_sym_id = try interner.intern(bind_lex);
            if (target_rec.flags.is_attribute_schema) {
                try internAttributeSchemaSnakeCandidates(interner, bind_lex);
                try internAttributeSchemaSnakeCandidates(interner, target_rec.name_text);
            }
            if (hasExistingUseItemBinding(sym_table, dest_module_scope, use_item_cst, bind_sym_id, target_rec.namespace)) {
                return;
            }

            sym_table.markSymbolUsed(target_idx);
            sym_table.recordCrossModuleAccess(dest_module_scope, target_idx);
            try emitUseOrPathDeprecatedIfNeeded(
                sym_table,
                interner,
                dest_module_scope,
                is_dep_suppressed,
                resolved_idx,
                final_span,
                diagnostic_sink,
            );

            var direct_idx = sym_table.lookupInScopeDirect(target_scope_for_leaf, final_sym_id, NamespaceMask.ALL);
            if (direct_idx.isNone()) {
                direct_idx = sym_table.lookupInScopeDirect(target_scope_for_leaf, target_rec.name, NamespaceMask.TYPE_ONLY);
            }
            const direct_vis_raw: u2 = if (!direct_idx.isNone() and !sym_table.getSymbol(direct_idx).flags.is_builtin)
                @backingInt(sym_table.getSymbol(direct_idx).visibility)
            else
                @backingInt(Visibility.public);
            const target_vis_raw: u2 = if (target_rec.flags.is_builtin)
                @backingInt(Visibility.public)
            else
                @backingInt(target_rec.visibility);
            const max_allowed_vis: Visibility = @fromBackingInt(@min(direct_vis_raw, target_vis_raw));

            const bind_span = token_buffer.getTokenSpan(file_id, bind_tok);
            var effective_alias_vis = visibility;
            if (visibility != .private and @backingInt(visibility) > @backingInt(max_allowed_vis)) {
                if (diagnostic_sink) |sink| {
                    try emitUseVisibilityEscalationDiagnostic(
                        sink,
                        &target_rec,
                        visibility,
                        max_allowed_vis,
                        bind_span,
                    );
                }
                effective_alias_vis = max_allowed_vis;
            }

            const alias_sym_idx = try sym_table.defineSymbol(.{
                .name = bind_sym_id,
                .name_text = interner.get(bind_sym_id),
                .kind = .use_alias_sym,
                .namespace = target_rec.namespace,
                .visibility = effective_alias_vis,
                .flags = .{
                    .is_pub = effective_alias_vis == .public,
                    .is_used = effective_alias_vis != .private,
                    .is_imported = true,
                },
                .extra_flags = .{
                    .is_deprecated = use_header_meta.extra_flags.is_deprecated,
                },
                .scope_id = dest_module_scope,
                .def_id = def_id,
                .cst_node = use_item_cst,
                .decl_span = bind_span,
                .type_id = target_rec.type_id,
                .target_symbol = target_idx,
                .target_scope = target_rec.target_scope,
                .has_cfg_attr = has_use_cfg,
            }, diagnostic_sink);
            did_bind_any.* = true;

            if (use_header_meta.has_deprecated_meta) {
                try sym_table.setDeprecatedMeta(alias_sym_idx, use_header_meta.deprecated_meta);
            }
            if (effective_alias_vis == .private and !alias_sym_idx.isNone()) {
                try sym_table.use_leaf_records.append(sym_table.allocator, .{
                    .file_id = file_id,
                    .def_id = def_id,
                    .scope_id = dest_module_scope,
                    .use_item_cst = use_item_cst,
                    .leaf_tree_cst = tree_cst,
                    .report_span = computeCstSubtreeTokenSpan(file_id, token_buffer, cst_arena, tree_cst),
                    .alias_sym = alias_sym_idx,
                    .target_sym = target_idx,
                    .bound_name = bind_sym_id,
                    .imported_fid = imported_fid,
                    .defining_fid = target_rec.decl_span.file_id,
                    .visibility = effective_alias_vis,
                });
                if (target_rec.kind == .trait_sym) {
                    const trait_key: u64 = (@as(u64, dest_module_scope.asInt()) << 32) | @as(u64, target_idx.asInt());
                    try sym_table.trait_alias_by_scope_and_target.put(sym_table.allocator, trait_key, alias_sym_idx);
                }
            }
        },
        .private_error => |priv_idx| {
            if (active_sink) |sink| {
                try emitPrivateAccessDiagnostic(sink, sym_table.getSymbol(priv_idx), final_span);
            }
        },
        .not_found => {
            const edge_bound_id = if (std.mem.eql(u8, bind_lex, "_")) final_sym_id else try interner.intern(bind_lex);
            if (!is_final_pass) {
                try sym_table.unresolved_use_edges.append(sym_table.allocator, .{
                    .caller_fid = file_id,
                    .bound_sym = edge_bound_id,
                    .target_fid = imported_fid,
                    .wanted_sym = final_sym_id,
                });
            } else if (active_sink) |sink| {
                if (isPartOfCyclicUseReexport(sym_table, file_id, imported_fid, final_sym_id)) {
                    try emitCyclicUseReexportDiagnostic(sink, final_lex, final_span);
                } else {
                    const suggestion = sym_table.suggestClosestInScope(target_scope_for_leaf, final_lex, NamespaceMask.ALL);
                    try emitUnresolvedSymbolDiagnostic(sink, interner, final_lex, final_span, suggestion);
                }
            }
        },
    }
}

/// Runs one fixed-point or final diagnostic pass of `PendingUseImport` resolution for `file_id`, returning `true` if new bindings were added.
pub fn resolveFileUseImportsPass(
    sym_table: *SymbolTable,
    interner: *StringInterner,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    is_clearing_leaf_records: bool,
    is_final_pass: bool,
    diagnostic_sink: ?*DiagnosticSink,
) !bool {
    if (is_clearing_leaf_records) {
        sym_table.clearFileUseLeafRecords(file_id);
    }
    var did_bind_any = false;
    const effective_cfg = sym_table.resolveCfgEnvForFile(file_id);
    const active_sink: ?*DiagnosticSink = if (is_final_pass) diagnostic_sink else null;

    var i: usize = 0;
    while (i < sym_table.pending_imports.items.len) : (i += 1) {
        const pending = sym_table.pending_imports.items[i];
        if (pending.file_id != file_id) continue;
        if (pending.cst_node.isNone() or pending.cst_node.asInt() >= cst_arena.countNodes()) continue;

        const use_header_meta = try extractItemHeaderMetadataWithInterner(
            source,
            pending.file_id,
            token_buffer,
            cst_arena,
            pending.cst_node,
            .none,
            interner,
            active_sink,
        );
        const has_use_cfg = use_header_meta.has_cfg_attr;
        if (has_use_cfg) {
            const is_use_enabled = try evaluateCstNodeCfgWithEnv(
                &effective_cfg,
                pending.file_id,
                source,
                token_buffer,
                cst_arena,
                pending.cst_node,
                active_sink,
            );
            if (!is_use_enabled) continue;
        }
        const is_dep_suppressed = use_header_meta.extra_flags.is_deprecated;

        if (extractHeaderUseSpecView(source, pending.file_id, token_buffer, cst_arena, pending.cst_node)) |hdr_view| {
            if (!hdr_view.is_legacy_use_tree) {
                const target_res = try resolveHeaderUseTargetModuleScope(
                    sym_table,
                    interner,
                    pending.file_id,
                    pending.module_scope,
                    &hdr_view,
                    source,
                    token_buffer,
                    is_final_pass,
                    is_dep_suppressed,
                    diagnostic_sink,
                );
                if (target_res.scope.isNone()) continue;

                // [1] Module binding (`as <mod_alias>`, or implicit trailing segment on module-only / `& .` dual imports):
                const has_explicit_mod_alias = !hdr_view.mod_alias_token.isNone();
                const should_bind_default_mod = hdr_view.bindsDefaultModule();
                if (has_explicit_mod_alias or should_bind_default_mod) {
                    const segs = hdr_view.asSegmentTokens();
                    const bind_tok: TokenIndex = if (has_explicit_mod_alias)
                        hdr_view.mod_alias_token
                    else if (segs.len > 0)
                        segs[segs.len - 1]
                    else
                        .none;

                    if (!bind_tok.isNone() and
                        !(should_bind_default_mod and hdr_view.hasDualAmp() and
                            token_buffer.getToken(bind_tok).kind == .kw_async))
                    {
                        const bind_lex = extractTokenSlice(source, token_buffer, bind_tok);
                        const bind_span = token_buffer.getTokenSpan(pending.file_id, bind_tok);
                        if (std.mem.eql(u8, bind_lex, "_")) {
                            if (is_final_pass and pending.visibility == .private) {
                                try sym_table.use_leaf_records.append(sym_table.allocator, .{
                                    .file_id = pending.file_id,
                                    .def_id = pending.def_id,
                                    .scope_id = pending.module_scope,
                                    .use_item_cst = pending.cst_node,
                                    .leaf_tree_cst = hdr_view.module_spec_cst,
                                    .report_span = bind_span,
                                    .imported_fid = target_res.imported_fid,
                                    .defining_fid = target_res.imported_fid,
                                    .visibility = pending.visibility,
                                    .is_exempt_underscore = true,
                                });
                            }
                        } else if (bind_lex.len > 0 and
                            !(should_bind_default_mod and std.mem.eql(u8, bind_lex, "pkg")))
                        {
                            const bind_sym_id = try interner.intern(bind_lex);
                            if (!hasExistingUseItemBinding(
                                sym_table,
                                pending.module_scope,
                                pending.cst_node,
                                bind_sym_id,
                                .value_ns,
                            )) {
                                const mod_sym_idx = try sym_table.defineSymbol(.{
                                    .name = bind_sym_id,
                                    .name_text = interner.get(bind_sym_id),
                                    .kind = .module_sym,
                                    .namespace = .value_ns,
                                    .visibility = pending.visibility,
                                    .flags = .{
                                        .is_pub = pending.visibility == .public,
                                        .is_used = pending.visibility != .private,
                                        .is_imported = true,
                                    },
                                    .scope_id = pending.module_scope,
                                    .def_id = pending.def_id,
                                    .cst_node = pending.cst_node,
                                    .decl_span = bind_span,
                                    .target_scope = target_res.scope,
                                    .has_cfg_attr = has_use_cfg,
                                }, diagnostic_sink);
                                did_bind_any = true;
                                if (pending.visibility == .private and !mod_sym_idx.isNone()) {
                                    const rep_span = if (!hdr_view.symbol_tree_cst.isNone())
                                        bind_span
                                    else
                                        hdr_view.spec_span;
                                    try sym_table.use_leaf_records.append(sym_table.allocator, .{
                                        .file_id = pending.file_id,
                                        .def_id = pending.def_id,
                                        .scope_id = pending.module_scope,
                                        .use_item_cst = pending.cst_node,
                                        .leaf_tree_cst = hdr_view.module_spec_cst,
                                        .report_span = rep_span,
                                        .alias_sym = mod_sym_idx,
                                        .bound_name = bind_sym_id,
                                        .imported_fid = target_res.imported_fid,
                                        .defining_fid = target_res.imported_fid,
                                        .visibility = pending.visibility,
                                    });
                                }
                            }
                        }
                    }
                }

                // [2] In-module `.use_symbol_tree` projections (`Sym`, `{A, B as C}`, `Type.{Var1, assoc_fn}`):
                if (!hdr_view.symbol_tree_cst.isNone()) {
                    try resolveDualAxisSymbolTreeCst(
                        sym_table,
                        interner,
                        pending.file_id,
                        pending.module_scope,
                        target_res.scope,
                        target_res.imported_fid,
                        pending.def_id,
                        pending.visibility,
                        pending.cst_node,
                        has_use_cfg,
                        is_dep_suppressed,
                        &use_header_meta,
                        hdr_view.symbol_tree_cst,
                        0,
                        is_final_pass,
                        &did_bind_any,
                        source,
                        token_buffer,
                        cst_arena,
                        diagnostic_sink,
                    );
                }
                continue;
            }
        }

        // Fallback for recovery/legacy `.use_tree` nodes without `.use_module_spec`:
        if (!is_final_pass) continue;
        const root_idx: usize = pending.cst_node.asInt();
        const root_rec = cst_arena.getNode(pending.cst_node);
        const end_idx: usize = @min(
            root_idx + @max(@as(usize, root_rec.subtree_size), 1),
            cst_arena.countNodes(),
        );
        var cursor: usize = root_idx + 1;
        while (cursor < end_idx) : (cursor += 1) {
            const node_id = CstNodeIndex.fromInt(@intCast(cursor));
            if (isUseSymbolTreeKind(cst_arena.getNode(node_id).kind)) {
                try resolveUseTreeCst(
                    sym_table,
                    interner,
                    pending.file_id,
                    pending.module_scope,
                    pending.module_scope,
                    .none,
                    pending.def_id,
                    pending.visibility,
                    pending.cst_node,
                    has_use_cfg,
                    is_dep_suppressed,
                    &use_header_meta,
                    node_id,
                    source,
                    token_buffer,
                    cst_arena,
                    diagnostic_sink,
                );
                break;
            }
        }
    }
    return did_bind_any;
}

/// Resolves all queued `PendingUseImport` entries in `sym_table` for `file_id`.
pub fn resolveFileUseImports(
    sym_table: *SymbolTable,
    interner: *StringInterner,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    diagnostic_sink: ?*DiagnosticSink,
) !void {
    _ = try resolveFileUseImportsPass(
        sym_table,
        interner,
        file_id,
        source,
        token_buffer,
        cst_arena,
        true,
        true,
        diagnostic_sink,
    );
}

/// Recursively resolves a `.use_tree` CST subtree (`path.to.{self, a, b as c}` or `path.*`).
fn resolveUseTreeCst(
    sym_table: *SymbolTable,
    interner: *StringInterner,
    file_id: FileId,
    dest_module_scope: ScopeId,
    current_lookup_scope: ScopeId,
    parent_mod_tok: TokenIndex,
    def_id: DefId,
    visibility: Visibility,
    use_item_cst: CstNodeIndex,
    has_use_cfg: bool,
    is_dep_suppressed: bool,
    use_header_meta: *const ItemHeaderMetadata,
    tree_cst: CstNodeIndex,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    diagnostic_sink: ?*DiagnosticSink,
) anyerror!void {
    const start_idx: usize = tree_cst.asInt();
    const tree_rec = cst_arena.getNode(tree_cst);
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, tree_rec.subtree_size), 1),
        cst_arena.countNodes(),
    );

    if (current_lookup_scope == dest_module_scope) {
        if (parser.extractInlineUseDeclView(
            source,
            file_id,
            token_buffer,
            cst_arena,
            use_item_cst,
            .none,
        )) |inline_view| {
            if (sym_table.getFilePackageId(file_id).asInt() >= 2) {
                if (diagnostic_sink) |sink| {
                    if (!hasDiagnosticAtSpan(sink, .e0013_invalid_manifest_or_pkg_name, inline_view.spec_span)) {
                        const labels = [1]LabeledSpan{.{
                            .span = inline_view.spec_span,
                            .label = "inline package imports are only permitted in the root workspace or scripts",
                            .style = .primary,
                        }};
                        _ = try sink.emit(.{
                            .code = .e0013_invalid_manifest_or_pkg_name,
                            .severity = .err,
                            .primary_span = inline_view.spec_span,
                            .message = "external package cannot use inline string `use \"…\" as …;` imports; " ++
                                "declare dependencies in `corex.toml`",
                            .labels = &labels,
                        });
                    }
                }
                return;
            }
            if (inline_view.alias_slice.len == 0 or
                parser.RESERVED_INLINE_USE_ALIAS_MAP.has(inline_view.alias_slice))
            {
                return;
            }
            const alias_sym_id = try interner.intern(inline_view.alias_slice);
            const is_pub_inline = (visibility == .public);
            if (sym_table.lookupExternalPackageScope(file_id, alias_sym_id)) |dep_scope| {
                const inline_sym_idx = try sym_table.defineSymbol(.{
                    .name = alias_sym_id,
                    .name_text = interner.get(alias_sym_id),
                    .kind = .module_sym,
                    .namespace = .value_ns,
                    .visibility = visibility,
                    .flags = .{ .is_pub = is_pub_inline, .is_used = visibility != .private, .is_imported = true },
                    .scope_id = dest_module_scope,
                    .def_id = def_id,
                    .cst_node = use_item_cst,
                    .decl_span = inline_view.alias_span,
                    .target_scope = dep_scope,
                    .has_cfg_attr = has_use_cfg,
                }, diagnostic_sink);
                if (visibility == .private and !inline_sym_idx.isNone()) {
                    try sym_table.use_leaf_records.append(sym_table.allocator, .{
                        .file_id = file_id,
                        .def_id = def_id,
                        .scope_id = dest_module_scope,
                        .use_item_cst = use_item_cst,
                        .leaf_tree_cst = tree_cst,
                        .report_span = inline_view.alias_span,
                        .alias_sym = inline_sym_idx,
                        .bound_name = alias_sym_id,
                    });
                }
                return;
            }
            if (diagnostic_sink) |sink| {
                try emitUnresolvedSymbolDiagnostic(
                    sink,
                    interner,
                    inline_view.alias_slice,
                    inline_view.alias_span,
                    null,
                );
            }
            return;
        }
    }

    var segments: [32]TokenIndex = undefined;
    var seg_count: usize = 0;
    var is_glob = false;
    var has_seen_as = false;
    var alias_tok: TokenIndex = .none;
    var has_nested_trees = false;
    var cached_prefix_scope: ?ScopeId = null;
    const is_pub_export = (visibility == .public);

    var cursor: usize = start_idx + 1;
    while (cursor < end_idx) {
        const sub_id = CstNodeIndex.fromInt(@intCast(cursor));
        const sub = cst_arena.getNode(sub_id);

        if (isUseSymbolTreeKind(sub.kind) or sub.kind == .use_module_spec) {
            has_nested_trees = true;
            // Resolve prefix `segments[0..seg_count]` once across all braced group children:
            const prefix_scope = if (cached_prefix_scope) |cached_scope|
                cached_scope
            else blk: {
                const resolved_scope = try resolveModulePathSegmentsWithOpts(
                    sym_table,
                    interner,
                    file_id,
                    dest_module_scope,
                    current_lookup_scope,
                    segments[0..seg_count],
                    source,
                    token_buffer,
                    diagnostic_sink,
                    is_dep_suppressed,
                );
                cached_prefix_scope = resolved_scope;
                break :blk resolved_scope;
            };
            const next_parent_tok = if (seg_count > 0) segments[seg_count - 1] else parent_mod_tok;
            if (!prefix_scope.isNone()) {
                try resolveUseTreeCst(
                    sym_table,
                    interner,
                    file_id,
                    dest_module_scope,
                    prefix_scope,
                    next_parent_tok,
                    def_id,
                    visibility,
                    use_item_cst,
                    has_use_cfg,
                    is_dep_suppressed,
                    use_header_meta,
                    sub_id,
                    source,
                    token_buffer,
                    cst_arena,
                    diagnostic_sink,
                );
            }
            cursor += @max(@as(usize, sub.subtree_size), 1);
            continue;
        }

        const is_leaf = sub.subtree_size <= 1 and !sub.flags.is_bracketed;
        if (is_leaf and !sub.flags.is_missing_or_injected and
            !sub.token.isNone() and sub.token.asInt() < token_buffer.countTokens())
        {
            const tok_kind = token_buffer.getToken(sub.token).kind;
            if (tok_kind == .star) {
                is_glob = true;
            } else if (tok_kind == .kw_as) {
                has_seen_as = true;
            } else if (has_seen_as and (isIdentifierToken(tok_kind) or tok_kind == .underscore)) {
                alias_tok = sub.token;
            } else if (!has_seen_as and
                (isIdentifierToken(tok_kind) or tok_kind == .kw_self_val or
                    tok_kind == .kw_self_type or isModuleSegmentExtraToken(tok_kind)))
            {
                if (seg_count < segments.len) {
                    segments[seg_count] = sub.token;
                    seg_count += 1;
                }
            }
        }
        cursor += 1;
    }

    if (has_nested_trees or seg_count == 0) return;

    // [1] Glob import (`use prefix.*;`):
    if (is_glob) {
        const target_scope = try resolveModulePathSegmentsWithOpts(
            sym_table,
            interner,
            file_id,
            dest_module_scope,
            current_lookup_scope,
            segments[0..seg_count],
            source,
            token_buffer,
            diagnostic_sink,
            is_dep_suppressed,
        );
        if (target_scope.isNone()) return;

        const members_snapshot = try sym_table.allocator.dupe(
            SymbolIndex,
            sym_table.getScopeMembers(target_scope),
        );
        defer sym_table.allocator.free(members_snapshot);

        for (members_snapshot) |member_idx| {
            const member = sym_table.getSymbol(member_idx).*;
            if (member.has_cfg_attr or member.flags.is_builtin) {
                const scoped_key = packScopedSymbolKey(target_scope, member.name, member.namespace);
                if (sym_table.scoped_map.get(scoped_key)) |active_idx| {
                    if (active_idx != member_idx and
                        sym_table.getSymbol(active_idx).kind != .overload_group_sym)
                    {
                        continue;
                    }
                } else {
                    continue;
                }
            }
            const vis_check = sym_table.checkSymbolVisibility(member_idx, dest_module_scope);
            if (vis_check != .found) continue;

            const resolved_member = sym_table.getSymbol(vis_check.found).*;
            var max_member_vis_raw: u2 = if (member.flags.is_builtin)
                @backingInt(Visibility.public)
            else
                @backingInt(member.visibility);
            if (!resolved_member.flags.is_builtin) {
                max_member_vis_raw = @min(max_member_vis_raw, @backingInt(resolved_member.visibility));
            }
            if (max_member_vis_raw == @backingInt(Visibility.pub_super)) {
                const member_mod = sym_table.scope_arena.getScope(member.scope_id).enclosing_module;
                const dest_mod = sym_table.scope_arena.getScope(dest_module_scope).enclosing_module;
                if (!member_mod.isNone() and
                    sym_table.scope_arena.findImmediateParentModule(member_mod) == dest_mod)
                {
                    max_member_vis_raw = @backingInt(Visibility.private);
                }
            }
            const clamped_vis: Visibility = @fromBackingInt(@min(@backingInt(visibility), max_member_vis_raw));
            sym_table.recordCrossModuleAccess(dest_module_scope, vis_check.found);

            const glob_alias_idx = try sym_table.defineSymbol(.{
                .name = member.name,
                .name_text = member.name_text,
                .kind = .use_alias_sym,
                .namespace = member.namespace,
                .visibility = clamped_vis,
                .flags = .{
                    .is_pub = clamped_vis == .public,
                    .is_used = visibility != .private,
                    .is_imported = true,
                    .is_glob_use_alias = true,
                },
                .scope_id = dest_module_scope,
                .def_id = def_id,
                .cst_node = tree_cst,
                .decl_span = member.decl_span,
                .type_id = member.type_id,
                .target_symbol = vis_check.found,
                .target_scope = member.target_scope,
                .has_cfg_attr = has_use_cfg,
            }, null);
            if (visibility == .private and !glob_alias_idx.isNone() and resolved_member.kind == .trait_sym) {
                const trait_key: u64 = (@as(u64, dest_module_scope.asInt()) << 32) | @as(u64, vis_check.found.asInt());
                try sym_table.trait_alias_by_scope_and_target.put(sym_table.allocator, trait_key, glob_alias_idx);
            }
        }
        if (visibility == .private) {
            try sym_table.use_leaf_records.append(sym_table.allocator, .{
                .file_id = file_id,
                .def_id = def_id,
                .scope_id = dest_module_scope,
                .use_item_cst = use_item_cst,
                .leaf_tree_cst = tree_cst,
                .report_span = computeCstSubtreeTokenSpan(file_id, token_buffer, cst_arena, tree_cst),
                .glob_target_scope = target_scope,
                .is_glob = true,
            });
        }
        return;
    }

    // [2] Group `self` import (`use cx.fs.{self, File};` or `use cx.fs.{self as fs_alias};`):
    const final_tok = segments[seg_count - 1];
    const final_lexeme = extractTokenSlice(source, token_buffer, final_tok);
    if (final_lexeme.len == 0) return;

    if (seg_count == 1 and std.mem.eql(u8, final_lexeme, "self") and current_lookup_scope != dest_module_scope) {
        const bind_name_tok = if (!alias_tok.isNone()) alias_tok else parent_mod_tok;
        if (bind_name_tok.isNone()) return;
        const bind_lexeme = extractTokenSlice(source, token_buffer, bind_name_tok);
        if (bind_lexeme.len == 0) return;
        const decl_tok = if (!alias_tok.isNone()) alias_tok else final_tok;
        const decl_span = token_buffer.getTokenSpan(file_id, decl_tok);
        if (std.mem.eql(u8, bind_lexeme, "_")) {
            if (visibility == .private) {
                try sym_table.use_leaf_records.append(sym_table.allocator, .{
                    .file_id = file_id,
                    .def_id = def_id,
                    .scope_id = dest_module_scope,
                    .use_item_cst = use_item_cst,
                    .leaf_tree_cst = tree_cst,
                    .report_span = decl_span,
                    .is_exempt_underscore = true,
                });
            }
            return;
        }
        const bind_sym_id = try interner.intern(bind_lexeme);
        var self_mod_vis = visibility;
        if (!parent_mod_tok.isNone()) {
            const parent_mod_lex = extractTokenSlice(source, token_buffer, parent_mod_tok);
            if (interner.lookup(parent_mod_lex)) |parent_sym_id| {
                const mod_parent_scope = sym_table.scope_arena.getScope(current_lookup_scope).parent;
                if (!mod_parent_scope.isNone()) {
                    const mod_sym_idx = sym_table.lookupInScopeDirect(
                        mod_parent_scope,
                        parent_sym_id,
                        NamespaceMask.VALUE_ONLY,
                    );
                    if (!mod_sym_idx.isNone()) {
                        sym_table.recordCrossModuleAccess(dest_module_scope, mod_sym_idx);
                        if (visibility != .private) {
                            const mod_sym = sym_table.getSymbol(mod_sym_idx).*;
                            if (!mod_sym.flags.is_builtin and @backingInt(visibility) > @backingInt(mod_sym.visibility)) {
                                if (diagnostic_sink) |sink| {
                                    try emitUseVisibilityEscalationDiagnostic(
                                        sink,
                                        &mod_sym,
                                        visibility,
                                        mod_sym.visibility,
                                        decl_span,
                                    );
                                }
                                self_mod_vis = mod_sym.visibility;
                            }
                        }
                    }
                }
            }
        }
        const self_sym_idx = try sym_table.defineSymbol(.{
            .name = bind_sym_id,
            .name_text = interner.get(bind_sym_id),
            .kind = .module_sym,
            .namespace = .value_ns,
            .visibility = self_mod_vis,
            .flags = .{
                .is_pub = self_mod_vis == .public,
                .is_used = self_mod_vis != .private,
                .is_imported = true,
            },
            .scope_id = dest_module_scope,
            .def_id = def_id,
            .cst_node = use_item_cst,
            .decl_span = decl_span,
            .target_scope = current_lookup_scope,
            .has_cfg_attr = has_use_cfg,
        }, diagnostic_sink);
        if (self_mod_vis == .private and !self_sym_idx.isNone()) {
            try sym_table.use_leaf_records.append(sym_table.allocator, .{
                .file_id = file_id,
                .def_id = def_id,
                .scope_id = dest_module_scope,
                .use_item_cst = use_item_cst,
                .leaf_tree_cst = tree_cst,
                .report_span = computeCstSubtreeTokenSpan(file_id, token_buffer, cst_arena, tree_cst),
                .alias_sym = self_sym_idx,
                .bound_name = bind_sym_id,
            });
        }
        return;
    }

    // [3] Single-segment root namespace import (`use pkg as root;`, `use cx;`, `use core;` -> `E0218`):
    const final_span = token_buffer.getTokenSpan(file_id, final_tok);
    if (seg_count == 1 and current_lookup_scope == dest_module_scope and std.mem.eql(u8, final_lexeme, "pkg")) {
        const pkg_root_scope = sym_table.resolveCallerPackageRootScope(file_id, dest_module_scope);
        const bind_tok = if (!alias_tok.isNone()) alias_tok else final_tok;
        const bind_lexeme = extractTokenSlice(source, token_buffer, bind_tok);
        if (bind_lexeme.len == 0 or std.mem.eql(u8, bind_lexeme, "pkg")) return;
        if (std.mem.eql(u8, bind_lexeme, "_")) {
            if (visibility == .private) {
                try sym_table.use_leaf_records.append(sym_table.allocator, .{
                    .file_id = file_id,
                    .def_id = def_id,
                    .scope_id = dest_module_scope,
                    .use_item_cst = use_item_cst,
                    .leaf_tree_cst = tree_cst,
                    .report_span = computeCstSubtreeTokenSpan(file_id, token_buffer, cst_arena, tree_cst),
                    .is_exempt_underscore = true,
                });
            }
            return;
        }
        const bind_sym_id = try interner.intern(bind_lexeme);
        const pkg_sym_idx = try sym_table.defineSymbol(.{
            .name = bind_sym_id,
            .name_text = interner.get(bind_sym_id),
            .kind = .module_sym,
            .namespace = .value_ns,
            .visibility = visibility,
            .flags = .{ .is_pub = is_pub_export, .is_used = visibility != .private, .is_imported = true },
            .scope_id = dest_module_scope,
            .def_id = def_id,
            .cst_node = use_item_cst,
            .decl_span = token_buffer.getTokenSpan(file_id, bind_tok),
            .target_scope = pkg_root_scope,
            .has_cfg_attr = has_use_cfg,
        }, diagnostic_sink);
        if (visibility == .private and !pkg_sym_idx.isNone()) {
            try sym_table.use_leaf_records.append(sym_table.allocator, .{
                .file_id = file_id,
                .def_id = def_id,
                .scope_id = dest_module_scope,
                .use_item_cst = use_item_cst,
                .leaf_tree_cst = tree_cst,
                .report_span = computeCstSubtreeTokenSpan(file_id, token_buffer, cst_arena, tree_cst),
                .alias_sym = pkg_sym_idx,
                .bound_name = bind_sym_id,
            });
        }
        return;
    }
    if (seg_count == 1 and current_lookup_scope == dest_module_scope and
        (std.mem.eql(u8, final_lexeme, "cx") or
            std.mem.eql(u8, final_lexeme, "core")))
    {
        const root_mod_scope = try sym_table.resolveRootNamespaceScope(
            interner,
            dest_module_scope,
            final_lexeme,
            final_span,
            diagnostic_sink,
        );
        if (!root_mod_scope.isNone()) {
            const bind_tok = if (!alias_tok.isNone()) alias_tok else final_tok;
            const bind_lexeme = extractTokenSlice(source, token_buffer, bind_tok);
            if (bind_lexeme.len == 0) return;
            if (std.mem.eql(u8, bind_lexeme, "_")) {
                if (visibility == .private) {
                    try sym_table.use_leaf_records.append(sym_table.allocator, .{
                        .file_id = file_id,
                        .def_id = def_id,
                        .scope_id = dest_module_scope,
                        .use_item_cst = use_item_cst,
                        .leaf_tree_cst = tree_cst,
                        .report_span = computeCstSubtreeTokenSpan(file_id, token_buffer, cst_arena, tree_cst),
                        .is_exempt_underscore = true,
                    });
                }
                return;
            }
            const bind_sym_id = try interner.intern(bind_lexeme);
            const root_sym_idx = try sym_table.defineSymbol(.{
                .name = bind_sym_id,
                .name_text = interner.get(bind_sym_id),
                .kind = .module_sym,
                .namespace = .value_ns,
                .visibility = visibility,
                .flags = .{ .is_pub = is_pub_export, .is_used = visibility != .private, .is_imported = true },
                .scope_id = dest_module_scope,
                .def_id = def_id,
                .cst_node = use_item_cst,
                .decl_span = token_buffer.getTokenSpan(file_id, bind_tok),
                .target_scope = root_mod_scope,
                .has_cfg_attr = has_use_cfg,
            }, diagnostic_sink);
            if (visibility == .private and !root_sym_idx.isNone()) {
                try sym_table.use_leaf_records.append(sym_table.allocator, .{
                    .file_id = file_id,
                    .def_id = def_id,
                    .scope_id = dest_module_scope,
                    .use_item_cst = use_item_cst,
                    .leaf_tree_cst = tree_cst,
                    .report_span = computeCstSubtreeTokenSpan(file_id, token_buffer, cst_arena, tree_cst),
                    .alias_sym = root_sym_idx,
                    .bound_name = bind_sym_id,
                });
            }
            return;
        }
        if (std.mem.eql(u8, final_lexeme, "core") and !sym_table.isCoreAllowedForFile(file_id)) {
            return;
        }
    }

    // [4] Single path import (`use prefix.Item [as Alias];`):
    const prefix_scope = if (seg_count > 1)
        try resolveModulePathSegmentsWithOpts(
            sym_table,
            interner,
            file_id,
            dest_module_scope,
            current_lookup_scope,
            segments[0 .. seg_count - 1],
            source,
            token_buffer,
            diagnostic_sink,
            is_dep_suppressed,
        )
    else
        current_lookup_scope;

    if (prefix_scope.isNone()) return;

    const final_sym_id = try interner.intern(final_lexeme);

    var lookup_res = if (seg_count == 1 and prefix_scope == dest_module_scope)
        sym_table.lookupLexical(prefix_scope, final_sym_id, NamespaceMask.ALL)
    else
        sym_table.lookupInTargetScope(prefix_scope, dest_module_scope, final_sym_id, NamespaceMask.ALL);
    if (lookup_res == .not_found and !(seg_count == 1 and prefix_scope == dest_module_scope)) {
        lookup_res = try sym_table.lookupAttributeSchemaInTargetScope(
            interner,
            prefix_scope,
            dest_module_scope,
            final_lexeme,
        );
    }

    switch (lookup_res) {
        .found => |resolved_idx| {
            sym_table.markSymbolUsed(resolved_idx);
            sym_table.recordCrossModuleAccess(dest_module_scope, resolved_idx);
            try emitUseOrPathDeprecatedIfNeeded(
                sym_table,
                interner,
                dest_module_scope,
                is_dep_suppressed,
                resolved_idx,
                final_span,
                diagnostic_sink,
            );
            const target_rec = sym_table.getSymbol(resolved_idx).*;
            const bind_tok = if (!alias_tok.isNone()) alias_tok else final_tok;
            const bind_lexeme = extractTokenSlice(source, token_buffer, bind_tok);
            if (bind_lexeme.len == 0) return;
            if (std.mem.eql(u8, bind_lexeme, "_")) {
                if (visibility == .private) {
                    try sym_table.use_leaf_records.append(sym_table.allocator, .{
                        .file_id = file_id,
                        .def_id = def_id,
                        .scope_id = dest_module_scope,
                        .use_item_cst = use_item_cst,
                        .leaf_tree_cst = tree_cst,
                        .report_span = computeCstSubtreeTokenSpan(file_id, token_buffer, cst_arena, tree_cst),
                        .is_exempt_underscore = true,
                    });
                }
                return;
            }

            var direct_idx = sym_table.lookupInScopeDirect(prefix_scope, final_sym_id, NamespaceMask.ALL);
            if (direct_idx.isNone()) {
                direct_idx = sym_table.lookupInScopeDirect(prefix_scope, target_rec.name, NamespaceMask.TYPE_ONLY);
            }
            const direct_vis_raw: u2 = if (!direct_idx.isNone() and !sym_table.getSymbol(direct_idx).flags.is_builtin)
                @backingInt(sym_table.getSymbol(direct_idx).visibility)
            else
                @backingInt(Visibility.public);
            const target_vis_raw: u2 = if (target_rec.flags.is_builtin)
                @backingInt(Visibility.public)
            else
                @backingInt(target_rec.visibility);
            const max_allowed_vis: Visibility = @fromBackingInt(@min(direct_vis_raw, target_vis_raw));

            const bind_sym_id = try interner.intern(bind_lexeme);
            const unwrapped_target_idx = sym_table.unwrapAliasSymbolIdx(resolved_idx);
            const eff_target_rec = if (!unwrapped_target_idx.isNone())
                sym_table.getSymbol(unwrapped_target_idx).*
            else
                target_rec;
            if (eff_target_rec.flags.is_attribute_schema) {
                try internAttributeSchemaSnakeCandidates(interner, bind_lexeme);
                try internAttributeSchemaSnakeCandidates(interner, eff_target_rec.name_text);
            }
            const bind_span = token_buffer.getTokenSpan(file_id, bind_tok);
            var effective_alias_vis = visibility;
            if (visibility != .private and @backingInt(visibility) > @backingInt(max_allowed_vis)) {
                if (diagnostic_sink) |sink| {
                    try emitUseVisibilityEscalationDiagnostic(
                        sink,
                        &target_rec,
                        visibility,
                        max_allowed_vis,
                        bind_span,
                    );
                }
                effective_alias_vis = max_allowed_vis;
            }
            const alias_sym_idx = try sym_table.defineSymbol(.{
                .name = bind_sym_id,
                .name_text = interner.get(bind_sym_id),
                .kind = .use_alias_sym,
                .namespace = target_rec.namespace,
                .visibility = effective_alias_vis,
                .flags = .{
                    .is_pub = effective_alias_vis == .public,
                    .is_used = effective_alias_vis != .private,
                    .is_imported = true,
                },
                .extra_flags = .{
                    .is_deprecated = use_header_meta.extra_flags.is_deprecated,
                },
                .scope_id = dest_module_scope,
                .def_id = def_id,
                .cst_node = use_item_cst,
                .decl_span = bind_span,
                .type_id = target_rec.type_id,
                .target_symbol = resolved_idx,
                .target_scope = target_rec.target_scope,
                .has_cfg_attr = has_use_cfg,
            }, diagnostic_sink);
            if (use_header_meta.has_deprecated_meta) {
                try sym_table.setDeprecatedMeta(alias_sym_idx, use_header_meta.deprecated_meta);
            }
            if (effective_alias_vis == .private and !alias_sym_idx.isNone()) {
                try sym_table.use_leaf_records.append(sym_table.allocator, .{
                    .file_id = file_id,
                    .def_id = def_id,
                    .scope_id = dest_module_scope,
                    .use_item_cst = use_item_cst,
                    .leaf_tree_cst = tree_cst,
                    .report_span = computeCstSubtreeTokenSpan(file_id, token_buffer, cst_arena, tree_cst),
                    .alias_sym = alias_sym_idx,
                    .target_sym = resolved_idx,
                    .bound_name = bind_sym_id,
                    .defining_fid = target_rec.decl_span.file_id,
                    .visibility = effective_alias_vis,
                });
                if (target_rec.kind == .trait_sym) {
                    const trait_key: u64 = (@as(u64, dest_module_scope.asInt()) << 32) | @as(u64, resolved_idx.asInt());
                    try sym_table.trait_alias_by_scope_and_target.put(sym_table.allocator, trait_key, alias_sym_idx);
                }
            }
        },
        .private_error => |priv_idx| {
            if (diagnostic_sink) |sink| {
                try emitPrivateAccessDiagnostic(sink, sym_table.getSymbol(priv_idx), final_span);
            }
        },
        .not_found => {
            if (prefix_scope == dest_module_scope and
                std.mem.eql(u8, final_lexeme, "core") and
                !sym_table.isCoreAllowedForFile(file_id))
            {
                if (diagnostic_sink) |sink| {
                    if (!hasDiagnosticAtSpan(sink, .e0218_direct_core_import_forbidden, final_span)) {
                        try emitDirectCoreImportDiagnostic(sink, interner, final_span);
                    }
                }
                return;
            }
            // Check if `final_sym_id` is a declared dependency or root cross-file module strictly at segment 0:
            if (seg_count == 1 and prefix_scope == dest_module_scope and
                (!std.mem.eql(u8, final_lexeme, "core") or sym_table.isCoreAllowedForFile(file_id)))
            {
                if (sym_table.lookupExternalPackageScope(file_id, final_sym_id)) |ext_mod_scope| {
                    const bind_tok = if (!alias_tok.isNone()) alias_tok else final_tok;
                    const bind_lexeme = extractTokenSlice(source, token_buffer, bind_tok);
                    if (bind_lexeme.len == 0) return;
                    if (std.mem.eql(u8, bind_lexeme, "_")) {
                        if (visibility == .private) {
                            try sym_table.use_leaf_records.append(sym_table.allocator, .{
                                .file_id = file_id,
                                .def_id = def_id,
                                .scope_id = dest_module_scope,
                                .use_item_cst = use_item_cst,
                                .leaf_tree_cst = tree_cst,
                                .report_span = computeCstSubtreeTokenSpan(file_id, token_buffer, cst_arena, tree_cst),
                                .is_exempt_underscore = true,
                            });
                        }
                        return;
                    }
                    const bind_sym_id = try interner.intern(bind_lexeme);
                    const ext_sym_idx = try sym_table.defineSymbol(.{
                        .name = bind_sym_id,
                        .name_text = interner.get(bind_sym_id),
                        .kind = .module_sym,
                        .namespace = .value_ns,
                        .visibility = visibility,
                        .flags = .{ .is_pub = is_pub_export, .is_used = visibility != .private, .is_imported = true },
                        .scope_id = dest_module_scope,
                        .def_id = def_id,
                        .cst_node = use_item_cst,
                        .decl_span = token_buffer.getTokenSpan(file_id, bind_tok),
                        .target_scope = ext_mod_scope,
                    }, diagnostic_sink);
                    if (visibility == .private and !ext_sym_idx.isNone()) {
                        try sym_table.use_leaf_records.append(sym_table.allocator, .{
                            .file_id = file_id,
                            .def_id = def_id,
                            .scope_id = dest_module_scope,
                            .use_item_cst = use_item_cst,
                            .leaf_tree_cst = tree_cst,
                            .report_span = computeCstSubtreeTokenSpan(file_id, token_buffer, cst_arena, tree_cst),
                            .alias_sym = ext_sym_idx,
                            .bound_name = bind_sym_id,
                        });
                    }
                    return;
                }
            }
            if (diagnostic_sink) |sink| {
                const suggestion = if (seg_count == 1 and prefix_scope == dest_module_scope)
                    sym_table.suggestClosestSymbol(prefix_scope, final_lexeme, NamespaceMask.ALL)
                else
                    sym_table.suggestClosestInScope(prefix_scope, final_lexeme, NamespaceMask.ALL);
                try emitUnresolvedSymbolDiagnostic(
                    sink,
                    interner,
                    final_lexeme,
                    final_span,
                    suggestion,
                );
            }
        },
    }
}

/// Resolves a sequence of `module.submodule` path tokens to their target `ScopeId`.
pub fn resolveModulePathSegments(
    sym_table: *SymbolTable,
    interner: *StringInterner,
    file_id: FileId,
    caller_scope: ScopeId,
    initial_scope: ScopeId,
    segments: []const TokenIndex,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    diagnostic_sink: ?*DiagnosticSink,
) !ScopeId {
    return resolveModulePathSegmentsWithOpts(
        sym_table,
        interner,
        file_id,
        caller_scope,
        initial_scope,
        segments,
        source,
        token_buffer,
        diagnostic_sink,
        false,
    );
}

/// Resolves `module.submodule` path tokens with explicit `W0403` deprecation suppression control.
pub fn resolveModulePathSegmentsWithOpts(
    sym_table: *SymbolTable,
    interner: *StringInterner,
    file_id: FileId,
    caller_scope: ScopeId,
    initial_scope: ScopeId,
    segments: []const TokenIndex,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    diagnostic_sink: ?*DiagnosticSink,
    is_dep_suppressed: bool,
) !ScopeId {
    var cur_scope = initial_scope;
    for (segments, 0..) |seg_tok, i| {
        const seg_lexeme = extractTokenSlice(source, token_buffer, seg_tok);
        if (seg_lexeme.len == 0) return .none;
        if (std.mem.eql(u8, seg_lexeme, "self")) continue;

        if (i == 0 and cur_scope == caller_scope and std.mem.eql(u8, seg_lexeme, "pkg")) {
            cur_scope = sym_table.resolveCallerPackageRootScope(file_id, caller_scope);
            continue;
        }

        const seg_sym_id = try interner.intern(seg_lexeme);
        const seg_span = token_buffer.getTokenSpan(file_id, seg_tok);
        if (i == 0 and cur_scope == caller_scope and
            (std.mem.eql(u8, seg_lexeme, "cx") or
                std.mem.eql(u8, seg_lexeme, "core")))
        {
            const root_ns_scope = try sym_table.resolveRootNamespaceScope(
                interner,
                caller_scope,
                seg_lexeme,
                seg_span,
                diagnostic_sink,
            );
            if (!root_ns_scope.isNone()) {
                cur_scope = root_ns_scope;
                continue;
            }
            if (std.mem.eql(u8, seg_lexeme, "core") and !sym_table.isCoreAllowedForFile(file_id)) {
                return .none;
            }
        }
        const lookup_res = if (i == 0 and cur_scope == caller_scope)
            sym_table.lookupLexical(cur_scope, seg_sym_id, NamespaceMask.ALL)
        else
            sym_table.lookupInTargetScope(cur_scope, caller_scope, seg_sym_id, NamespaceMask.ALL);

        switch (lookup_res) {
            .found => |sym_idx| {
                if (i == 0 and cur_scope == caller_scope) {
                    sym_table.markLexicalSymbolUsed(caller_scope, seg_sym_id, sym_idx);
                } else {
                    sym_table.markTargetScopeSymbolUsed(caller_scope, sym_idx);
                }
                try emitUseOrPathDeprecatedIfNeeded(
                    sym_table,
                    interner,
                    caller_scope,
                    is_dep_suppressed,
                    sym_idx,
                    seg_span,
                    diagnostic_sink,
                );
                const sym = sym_table.getSymbol(sym_idx);
                if (!sym.target_scope.isNone()) {
                    cur_scope = sym.target_scope;
                    continue;
                }
                if (i == 0 and cur_scope == caller_scope and sym.kind == .module_sym) {
                    if (sym_table.lookupExternalPackageScope(file_id, seg_sym_id)) |ext_scope| {
                        cur_scope = ext_scope;
                        continue;
                    }
                }
                return .none;
            },
            .private_error => |priv_idx| {
                if (diagnostic_sink) |sink| {
                    try emitPrivateAccessDiagnostic(sink, sym_table.getSymbol(priv_idx), seg_span);
                }
                return .none;
            },
            .not_found => {
                if (cur_scope == caller_scope and
                    std.mem.eql(u8, seg_lexeme, "core") and
                    !sym_table.isCoreAllowedForFile(file_id))
                {
                    if (diagnostic_sink) |sink| {
                        if (!hasDiagnosticAtSpan(sink, .e0218_direct_core_import_forbidden, seg_span)) {
                            try emitDirectCoreImportDiagnostic(sink, interner, seg_span);
                        }
                    }
                    return .none;
                }
                if (i == 0 and cur_scope == caller_scope and
                    (!std.mem.eql(u8, seg_lexeme, "core") or sym_table.isCoreAllowedForFile(file_id)))
                {
                    if (sym_table.lookupExternalPackageScope(file_id, seg_sym_id)) |ext_scope| {
                        cur_scope = ext_scope;
                        continue;
                    }
                }
                if (diagnostic_sink) |sink| {
                    const suggestion = if (i == 0 and cur_scope == caller_scope)
                        sym_table.suggestClosestSymbol(cur_scope, seg_lexeme, NamespaceMask.TYPE_OR_VALUE)
                    else
                        sym_table.suggestClosestInScope(cur_scope, seg_lexeme, NamespaceMask.TYPE_OR_VALUE);
                    try emitUnresolvedSymbolDiagnostic(
                        sink,
                        interner,
                        seg_lexeme,
                        seg_span,
                        suggestion,
                    );
                }
                return .none;
            },
        }
    }
    return cur_scope;
}

// --------------- Inactive @cfg Capability Scan ----------------

/// Validates syntactic well-formedness of an unquoted inline `use "<spec>"` package specifier (`E0013` on failure).
pub fn isValidInlineImportSpec(raw_spec: []const u8) bool {
    return parser.isValidInlineUseSpec(raw_spec);
}

/// Extracts all `@cfg`-active `InlineUseImport` records from `file_id`'s lossless CST in source order.
pub fn extractActiveInlineUseImports(
    allocator: std.mem.Allocator,
    interner: *StringInterner,
    cfg_env: *const CfgEnv,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    diagnostic_sink: ?*DiagnosticSink,
) ![]InlineUseImport {
    var imports: std.ArrayListUnmanaged(InlineUseImport) = .empty;
    errdefer {
        for (imports.items) |entry| allocator.free(entry.spec_text);
        imports.deinit(allocator);
    }

    const total_nodes = cst_arena.countNodes();

    var cursor: usize = 0;
    while (cursor < total_nodes) {
        const node_idx = CstNodeIndex.fromInt(@intCast(cursor));
        const node = cst_arena.getNode(node_idx);

        if (node.kind == .file_cfg_directive) {
            const is_file_active = evaluateFileCfgFromTokens(
                cfg_env,
                file_id,
                token_buffer,
                source,
                diagnostic_sink,
            );
            if (!is_file_active) break;
            cursor += @max(@as(usize, node.subtree_size), 1);
            continue;
        }

        if (node.kind == .use_item) {
            if (extractHeaderUseSpecView(source, file_id, token_buffer, cst_arena, node_idx)) |hdr_view| {
                if (hdr_view.kind == .inline_package_string and hdr_view.unquoted_string_spec.len > 0) {
                    const use_meta = extractItemHeaderMetadata(source, token_buffer, cst_arena, node_idx, .none);
                    if (use_meta.has_cfg_attr) {
                        const is_active = try evaluateCstNodeCfgWithEnv(
                            cfg_env,
                            file_id,
                            source,
                            token_buffer,
                            cst_arena,
                            node_idx,
                            diagnostic_sink,
                        );
                        if (!is_active) {
                            cursor += @max(@as(usize, node.subtree_size), 1);
                            continue;
                        }
                    }
                    const split_spec = vfs_sourcemap.splitInlinePackageSpecSubpath(hdr_view.unquoted_string_spec);
                    const alias_slice = if (!hdr_view.mod_alias_token.isNone())
                        extractTokenSlice(source, token_buffer, hdr_view.mod_alias_token)
                    else
                        "";
                    if (split_spec.base_spec.len > 0 and isValidInlineImportSpec(split_spec.base_spec) and
                        (alias_slice.len == 0 or !parser.RESERVED_INLINE_USE_ALIAS_MAP.has(alias_slice)))
                    {
                        const has_explicit_alias = alias_slice.len > 0 and !std.mem.eql(u8, alias_slice, "_");
                        const alias_sym: SymbolId = if (has_explicit_alias)
                            try interner.intern(alias_slice)
                        else
                            .none;
                        const alias_txt: []const u8 = if (has_explicit_alias)
                            interner.get(alias_sym)
                        else
                            "";
                        const spec_copy = try allocator.dupe(u8, split_spec.base_spec);
                        const spec_sp = token_buffer.getTokenSpan(file_id, hdr_view.string_spec_token);
                        try imports.append(allocator, .{
                            .file_id = file_id,
                            .spec_text = spec_copy,
                            .alias_sym = alias_sym,
                            .alias_text = alias_txt,
                            .visibility = use_meta.visibility,
                            .spec_span = spec_sp,
                            .decl_span = hdr_view.decl_span,
                            .is_cfg_conditional = use_meta.has_cfg_attr,
                        });
                    }
                    cursor += @max(@as(usize, node.subtree_size), 1);
                    continue;
                }
            }
            if (parser.extractInlineUseDeclView(source, file_id, token_buffer, cst_arena, node_idx, .none)) |view| {
                const use_meta = extractItemHeaderMetadata(source, token_buffer, cst_arena, node_idx, .none);
                if (use_meta.has_cfg_attr) {
                    const is_active = try evaluateCstNodeCfgWithEnv(
                        cfg_env,
                        file_id,
                        source,
                        token_buffer,
                        cst_arena,
                        node_idx,
                        diagnostic_sink,
                    );
                    if (!is_active) {
                        cursor += @max(@as(usize, node.subtree_size), 1);
                        continue;
                    }
                }
                if (view.unquoted_spec.len > 0 and view.alias_slice.len > 0 and
                    isValidInlineImportSpec(view.unquoted_spec) and
                    !parser.RESERVED_INLINE_USE_ALIAS_MAP.has(view.alias_slice))
                {
                    const alias_sym = try interner.intern(view.alias_slice);
                    const spec_copy = try allocator.dupe(u8, view.unquoted_spec);
                    try imports.append(allocator, .{
                        .file_id = file_id,
                        .spec_text = spec_copy,
                        .alias_sym = alias_sym,
                        .alias_text = interner.get(alias_sym),
                        .visibility = use_meta.visibility,
                        .spec_span = view.spec_span,
                        .decl_span = view.decl_span,
                        .is_cfg_conditional = use_meta.has_cfg_attr,
                    });
                }
                cursor += @max(@as(usize, node.subtree_size), 1);
                continue;
            }
        }
        cursor += 1;
    }

    return imports.toOwnedSlice(allocator);
}

/// Stack-allocated imported `cx.<domain>` alias binding used during `scanFileInactiveCfgCapabilities`.
const ImportedCapBinding = struct {
    /// Borrowed identifier lexeme bound by `use cx.<domain>…` (`"*"` for wildcard `.star` imports).
    alias_name: []const u8,
    /// `CapabilityBits` mask (`0` when `is_cx_root_alias` is `true`).
    cap_bits: u16 = 0,
    /// `true` when this binding aliases the root `cx` namespace itself (`use cx as std_cx;`).
    is_cx_root_alias: bool = false,
    /// `true` when produced by a wildcard import (`use cx.<domain>.*;` / `use core.<domain>.*;`).
    is_wildcard: bool = false,
};

/// Collects `use cx…` capability alias bindings recursively from `.use_tree` into `bindings[0..binding_count]`.
fn collectUseTreeCapBindings(
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    tree_cst: CstNodeIndex,
    is_prefix_cx_root: bool,
    prefix_cap_bits: u16,
    parent_seg_lex: []const u8,
    bindings: *[256]ImportedCapBinding,
    binding_count: *usize,
) void {
    const start_idx: usize = tree_cst.asInt();
    const end_idx = @min(
        start_idx + @max(@as(usize, cst_arena.getNode(tree_cst).subtree_size), 1),
        cst_arena.countNodes(),
    );

    var seg_slices: [16][]const u8 = undefined;
    var seg_count: usize = 0;
    var has_seen_as = false;
    var has_star = false;
    var alias_slice: []const u8 = "";
    var has_nested = false;

    var cur = start_idx + 1;
    while (cur < end_idx) {
        const sub_idx = CstNodeIndex.fromInt(@intCast(cur));
        const sub = cst_arena.getNode(sub_idx);
        if (isUseSymbolTreeKind(sub.kind) or sub.kind == .use_module_spec) {
            has_nested = true;
            var is_next_cx = is_prefix_cx_root;
            var next_cap = prefix_cap_bits;
            for (seg_slices[0..seg_count], 0..) |seg_str, seg_i| {
                if (!is_next_cx and next_cap == 0 and seg_i == 0 and
                    (std.mem.eql(u8, seg_str, "cx") or std.mem.eql(u8, seg_str, "core")))
                {
                    is_next_cx = true;
                } else if (is_next_cx and next_cap == 0) {
                    next_cap = CX_DOMAIN_CAP_MAP.get(seg_str) orelse 0;
                    is_next_cx = false;
                }
            }
            const next_parent_seg = if (seg_count > 0) seg_slices[seg_count - 1] else parent_seg_lex;
            collectUseTreeCapBindings(
                source,
                token_buffer,
                cst_arena,
                sub_idx,
                is_next_cx,
                next_cap,
                next_parent_seg,
                bindings,
                binding_count,
            );
            cur += @max(@as(usize, sub.subtree_size), 1);
            continue;
        }
        if (sub.subtree_size <= 1 and !sub.flags.is_bracketed and !sub.flags.is_missing_or_injected and
            !sub.token.isNone() and sub.token.asInt() < token_buffer.countTokens())
        {
            const tok_kind = token_buffer.getToken(sub.token).kind;
            if (tok_kind == .kw_as) {
                has_seen_as = true;
            } else if (!has_seen_as and tok_kind == .star) {
                has_star = true;
            } else if (has_seen_as and isIdentifierToken(tok_kind)) {
                alias_slice = extractTokenSlice(source, token_buffer, sub.token);
            } else if (!has_seen_as and
                (isIdentifierToken(tok_kind) or tok_kind == .kw_self_val or
                    isModuleSegmentExtraToken(tok_kind)))
            {
                if (seg_count < seg_slices.len) {
                    seg_slices[seg_count] = extractTokenSlice(source, token_buffer, sub.token);
                    seg_count += 1;
                }
            }
        }
        cur += 1;
    }

    if (has_nested or (seg_count == 0 and !has_star) or binding_count.* >= bindings.len) return;

    var is_cur_cx = is_prefix_cx_root;
    var cur_cap = prefix_cap_bits;
    for (seg_slices[0..seg_count], 0..) |seg_str, seg_i| {
        if (std.mem.eql(u8, seg_str, "self")) continue;
        if (!is_cur_cx and cur_cap == 0 and seg_i == 0 and
            (std.mem.eql(u8, seg_str, "cx") or std.mem.eql(u8, seg_str, "core")))
        {
            is_cur_cx = true;
        } else if (is_cur_cx and cur_cap == 0) {
            cur_cap = CX_DOMAIN_CAP_MAP.get(seg_str) orelse 0;
            is_cur_cx = false;
        }
    }

    if (has_star) {
        const star_caps: u16 = if (cur_cap != 0)
            cur_cap
        else if (is_cur_cx)
            CapabilityBits.LOCKFILE_CAP_BITS
        else
            0;
        if (star_caps != 0) {
            bindings[binding_count.*] = .{
                .alias_name = "*",
                .cap_bits = star_caps,
                .is_cx_root_alias = false,
                .is_wildcard = true,
            };
            binding_count.* += 1;
        }
        return;
    }

    const last_seg = seg_slices[seg_count - 1];
    const bound_name = if (alias_slice.len > 0)
        alias_slice
    else if (std.mem.eql(u8, last_seg, "self"))
        parent_seg_lex
    else
        last_seg;
    if (bound_name.len == 0 or std.mem.eql(u8, bound_name, "_")) return;

    if (is_cur_cx and cur_cap == 0) {
        bindings[binding_count.*] = .{
            .alias_name = bound_name,
            .cap_bits = 0,
            .is_cx_root_alias = true,
        };
        binding_count.* += 1;
    } else if (cur_cap != 0) {
        bindings[binding_count.*] = .{
            .alias_name = bound_name,
            .cap_bits = cur_cap,
            .is_cx_root_alias = false,
        };
        binding_count.* += 1;
    }
}

/// Collects `use cx/<domain>…` capability alias bindings from a `11.4a` `.use_item` CST node into `bindings`.
fn collectUseItemCapBindings(
    source: []const u8,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    use_item_cst: CstNodeIndex,
    bindings: *[256]ImportedCapBinding,
    binding_count: *usize,
) void {
    if (extractHeaderUseSpecView(source, file_id, token_buffer, cst_arena, use_item_cst)) |hdr_view| {
        if (hdr_view.kind == .rooted_path and hdr_view.segment_count >= 1) {
            const first_seg = hdr_view.segmentSlice(0);
            if (std.mem.eql(u8, first_seg, "cx") or std.mem.eql(u8, first_seg, "core")) {
                const is_cx_root = (hdr_view.segment_count == 1);
                const mod_cap_bits: u16 = if (hdr_view.segment_count >= 2)
                    (CX_DOMAIN_CAP_MAP.get(hdr_view.segmentSlice(1)) orelse 0)
                else
                    0;
                const last_seg = hdr_view.segmentSlice(hdr_view.segment_count - 1);
                if ((!hdr_view.mod_alias_token.isNone() or hdr_view.bindsDefaultModule()) and
                    binding_count.* < bindings.len)
                {
                    const bound_mod_name = if (!hdr_view.mod_alias_token.isNone())
                        extractTokenSlice(source, token_buffer, hdr_view.mod_alias_token)
                    else
                        last_seg;
                    if (bound_mod_name.len > 0 and !std.mem.eql(u8, bound_mod_name, "_")) {
                        if (is_cx_root and mod_cap_bits == 0) {
                            bindings[binding_count.*] = .{
                                .alias_name = bound_mod_name,
                                .cap_bits = 0,
                                .is_cx_root_alias = true,
                            };
                            binding_count.* += 1;
                        } else if (mod_cap_bits != 0) {
                            bindings[binding_count.*] = .{
                                .alias_name = bound_mod_name,
                                .cap_bits = mod_cap_bits,
                                .is_cx_root_alias = false,
                            };
                            binding_count.* += 1;
                        }
                    }
                }
                if (!hdr_view.symbol_tree_cst.isNone()) {
                    collectUseTreeCapBindings(
                        source,
                        token_buffer,
                        cst_arena,
                        hdr_view.symbol_tree_cst,
                        is_cx_root,
                        mod_cap_bits,
                        last_seg,
                        bindings,
                        binding_count,
                    );
                }
            }
        }
        return;
    }

    const start_idx: usize = use_item_cst.asInt();
    const item_end = @min(
        start_idx + @max(@as(usize, cst_arena.getNode(use_item_cst).subtree_size), 1),
        cst_arena.countNodes(),
    );
    var sub_cur = start_idx + 1;
    while (sub_cur < item_end) : (sub_cur += 1) {
        const sub_idx = CstNodeIndex.fromInt(@intCast(sub_cur));
        if (isUseSymbolTreeKind(cst_arena.getNode(sub_idx).kind)) {
            collectUseTreeCapBindings(
                source,
                token_buffer,
                cst_arena,
                sub_idx,
                false,
                0,
                "",
                bindings,
                binding_count,
            );
            break;
        }
    }
}

/// Evaluates whether `cst_node` carries a leading `@cfg(…)` attribute evaluating to `false` under `cfg_env`.
fn hasFalseLeadingCfgOnCstNode(
    cfg_env: *const CfgEnv,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    cst_node: CstNodeIndex,
) bool {
    const start_idx: usize = cst_node.asInt();
    const root_rec = cst_arena.getNode(cst_node);
    if (root_rec.subtree_size <= 1 or root_rec.kind == .file_end or root_rec.kind == .attribute) {
        return false;
    }
    const end_idx = @min(start_idx + @as(usize, root_rec.subtree_size), cst_arena.countNodes());
    var cursor = start_idx + 1;
    while (cursor < end_idx) {
        const sub = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
        if (sub.kind == .attribute) {
            const attr_end = @min(cursor + @max(@as(usize, sub.subtree_size), 1), end_idx);
            var attr_cur = cursor + 1;
            while (attr_cur < attr_end) : (attr_cur += 1) {
                const leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(attr_cur)));
                if (leaf.subtree_size <= 1 and !leaf.token.isNone() and
                    leaf.token.asInt() < token_buffer.countTokens())
                {
                    const lk = token_buffer.getToken(leaf.token).kind;
                    if (lk == .at) continue;
                    if (isIdentifierToken(lk) and
                        std.mem.eql(u8, extractTokenSlice(source, token_buffer, leaf.token), "cfg"))
                    {
                        const is_true = evaluateSingleCfgAttrRangeWithEnv(
                            cfg_env,
                            file_id,
                            source,
                            token_buffer,
                            cst_arena,
                            cursor,
                            attr_end,
                            null,
                        ) catch true;
                        if (!is_true) return true;
                    }
                    break;
                }
            }
            cursor = attr_end;
            continue;
        }
        if (sub.kind == .visibility_modifier) {
            cursor += @max(@as(usize, sub.subtree_size), 1);
            continue;
        }
        break;
    }
    return false;
}

/// Scans `@cfg`-disabled CST items and intra-body statements/blocks for dormant capabilities (`DR-17` §3.1).
pub fn scanFileInactiveCfgCapabilities(
    cfg_env: *const CfgEnv,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
) InactiveCfgCapScan {
    return scanFileInactiveCfgCapabilitiesWithMode(
        cfg_env,
        file_id,
        source,
        token_buffer,
        cst_arena,
        false,
    );
}

/// Scans `@cfg`-disabled CST items for dormant capabilities, or scans the entire file when
/// `force_whole_file_inactive` is `true` under an inactive file-top `@cfg(…);` directive.
pub fn scanFileInactiveCfgCapabilitiesWithMode(
    cfg_env: *const CfgEnv,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    force_whole_file_inactive: bool,
) InactiveCfgCapScan {
    var result = InactiveCfgCapScan{};
    const total_nodes = cst_arena.countNodes();
    if (total_nodes == 0) return result;

    // [1] Pre-collect file-level `use cx/<domain>…` capability aliases into a bounded stack table:
    var bindings: [256]ImportedCapBinding = undefined;
    var binding_count: usize = 0;
    var pre_cur: usize = 0;
    while (pre_cur < total_nodes) : (pre_cur += 1) {
        const pre_idx = CstNodeIndex.fromInt(@intCast(pre_cur));
        const pre_node = cst_arena.getNode(pre_idx);
        if (pre_node.kind == .use_item) {
            collectUseItemCapBindings(
                source,
                file_id,
                token_buffer,
                cst_arena,
                pre_idx,
                &bindings,
                &binding_count,
            );
        }
    }

    // [2] Walk CST in pre-order, tracking enclosing `pub` / body ranges and scanning `@cfg`-false subtrees:
    var pub_scope_ends: [64]usize = undefined;
    var pub_scope_depth: usize = 0;
    var body_scope_ends: [64]usize = undefined;
    var body_scope_depth: usize = 0;

    var cursor: usize = 0;
    while (cursor < total_nodes) {
        while (pub_scope_depth > 0 and cursor >= pub_scope_ends[pub_scope_depth - 1]) {
            pub_scope_depth -= 1;
        }
        while (body_scope_depth > 0 and cursor >= body_scope_ends[body_scope_depth - 1]) {
            body_scope_depth -= 1;
        }
        const node_idx = CstNodeIndex.fromInt(@intCast(cursor));
        const node = cst_arena.getNode(node_idx);
        const subtree_end = @min(cursor + @max(@as(usize, node.subtree_size), 1), total_nodes);

        const is_body_container = switch (node.kind) {
            .fn_item,
            .impl_item,
            .trait_item,
            .subscript_item,
            .const_item,
            .test_item,
            .bench_item,
            => true,
            else => false,
        };
        const is_own_pub = switch (node.kind) {
            .impl_item, .trait_item => true,
            .use_item,
            .const_item,
            .type_alias_item,
            .struct_item,
            .union_item,
            .enum_item,
            .extern_block_item,
            .extern_static_item,
            .fn_item,
            .trait_member,
            .impl_member,
            .subscript_item,
            => extractItemHeaderMetadata(source, token_buffer, cst_arena, node_idx, .none).visibility == .public,
            else => false,
        };

        const is_whole_file_inactive_top_item = force_whole_file_inactive and
            cursor > 0 and
            node.kind != .file_cfg_directive and
            node.subtree_size > 1;
        if (is_whole_file_inactive_top_item or
            hasFalseLeadingCfgOnCstNode(cfg_env, file_id, source, token_buffer, cst_arena, node_idx))
        {
            const is_in_pub_context = is_own_pub or pub_scope_depth > 0;
            const is_outer_in_body = is_body_container or body_scope_depth > 0;
            var subtree_caps: u16 = 0;
            var has_link_export = false;
            var prev_tok_kind: TokenKind = .eof;
            var is_prev_cx_root = false;
            var is_prev_at = false;
            var is_inside_cfg_attr = false;
            var cfg_attr_end: usize = 0;
            var nested_body_end: usize = 0;

            var scan_cur = cursor + 1;
            while (scan_cur < subtree_end) : (scan_cur += 1) {
                if (is_inside_cfg_attr and scan_cur >= cfg_attr_end) {
                    is_inside_cfg_attr = false;
                }
                if (nested_body_end > 0 and scan_cur >= nested_body_end) {
                    nested_body_end = 0;
                }
                const sub_node = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(scan_cur)));
                if (sub_node.kind == .use_item) {
                    var local_bindings: [256]ImportedCapBinding = undefined;
                    var local_count: usize = 0;
                    collectUseItemCapBindings(
                        source,
                        file_id,
                        token_buffer,
                        cst_arena,
                        CstNodeIndex.fromInt(@intCast(scan_cur)),
                        &local_bindings,
                        &local_count,
                    );
                    for (local_bindings[0..local_count]) |lb| {
                        subtree_caps |= lb.cap_bits;
                    }
                }
                if (nested_body_end == 0) {
                    switch (sub_node.kind) {
                        .fn_item,
                        .impl_item,
                        .trait_item,
                        .subscript_item,
                        .const_item,
                        .test_item,
                        .bench_item,
                        => {
                            nested_body_end = @min(scan_cur + @max(@as(usize, sub_node.subtree_size), 1), subtree_end);
                        },
                        else => {},
                    }
                }
                if (sub_node.kind == .attribute and !is_inside_cfg_attr) {
                    const attr_end = @min(scan_cur + @max(@as(usize, sub_node.subtree_size), 1), subtree_end);
                    var attr_check = scan_cur + 1;
                    while (attr_check < attr_end) : (attr_check += 1) {
                        const attr_leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(attr_check)));
                        if (attr_leaf.subtree_size <= 1 and !attr_leaf.token.isNone() and
                            attr_leaf.token.asInt() < token_buffer.countTokens())
                        {
                            const attr_kind = token_buffer.getToken(attr_leaf.token).kind;
                            if (attr_kind == .at) continue;
                            if (isIdentifierToken(attr_kind) and
                                std.mem.eql(u8, extractTokenSlice(source, token_buffer, attr_leaf.token), "cfg"))
                            {
                                is_inside_cfg_attr = true;
                                cfg_attr_end = attr_end;
                            }
                            break;
                        }
                    }
                }
                if (is_inside_cfg_attr) continue;
                if (sub_node.subtree_size > 1 or sub_node.flags.is_bracketed or
                    sub_node.flags.is_missing_or_injected or sub_node.token.isNone() or
                    sub_node.token.asInt() >= token_buffer.countTokens())
                {
                    continue;
                }

                const tok = sub_node.token;
                const tok_rec = token_buffer.getToken(tok);
                if (tok_rec.flags.is_synthesized) continue;
                const tok_kind = tok_rec.kind;
                const lexeme = extractTokenSlice(source, token_buffer, tok);
                var token_caps: u16 = 0;

                if (tok_kind == .kw_extern) {
                    token_caps |= CapabilityBits.FFI_UNSAFE;
                } else if (tok_kind == .kw_unsafe) {
                    token_caps |= CapabilityBits.UNSAFE_OP;
                } else if (is_prev_at and (isIdentifierToken(tok_kind) or tok_kind == .kw_extern)) {
                    if (std.mem.eql(u8, lexeme, "extern")) {
                        token_caps |= CapabilityBits.FFI_UNSAFE;
                    } else if (std.mem.eql(u8, lexeme, "c_import") or
                        std.mem.eql(u8, lexeme, "wasm_import") or
                        std.mem.eql(u8, lexeme, "link_lib"))
                    {
                        token_caps |= CapabilityBits.FFI;
                    } else if (std.mem.eql(u8, lexeme, "export") or
                        std.mem.eql(u8, lexeme, "wasm_export") or
                        std.mem.eql(u8, lexeme, "link") or
                        std.mem.eql(u8, lexeme, "link_name") or
                        std.mem.eql(u8, lexeme, "link_section"))
                    {
                        token_caps |= CapabilityBits.FFI_UNSAFE;
                        has_link_export = true;
                    }
                } else if (is_prev_cx_root and (tok_kind == .dot or tok_kind == .slash)) {
                    // Keep `is_prev_cx_root` across `.` or `/` so the following `<domain>` segment matches:
                    prev_tok_kind = tok_kind;
                    is_prev_at = false;
                    continue;
                } else if (is_prev_cx_root and (prev_tok_kind == .dot or prev_tok_kind == .slash) and
                    (isIdentifierToken(tok_kind) or isModuleSegmentExtraToken(tok_kind)))
                {
                    token_caps |= CX_DOMAIN_CAP_MAP.get(lexeme) orelse 0;
                } else if (prev_tok_kind != .dot and isIdentifierToken(tok_kind)) {
                    if (tok_kind == .ident and std.mem.eql(u8, lexeme, "asm")) {
                        const next_tok = peekNextAttrLeafToken(token_buffer, cst_arena, scan_cur + 1, subtree_end);
                        if (!next_tok.isNone()) {
                            const next_kind = token_buffer.getToken(next_tok).kind;
                            if (next_kind == .lparen or next_kind == .lbrace or
                                next_kind == .string_lit or next_kind == .fmt_string_lit)
                            {
                                token_caps |= CapabilityBits.FFI_UNSAFE;
                                if (!is_outer_in_body and nested_body_end == 0) {
                                    has_link_export = true;
                                }
                            }
                        }
                    } else if (std.mem.eql(u8, lexeme, "cx") or std.mem.eql(u8, lexeme, "core")) {
                        is_prev_cx_root = true;
                        prev_tok_kind = tok_kind;
                        is_prev_at = false;
                        continue;
                    } else {
                        for (bindings[0..binding_count]) |binding| {
                            if (binding.is_wildcard) {
                                token_caps |= binding.cap_bits;
                            } else if (std.mem.eql(u8, binding.alias_name, lexeme)) {
                                if (binding.is_cx_root_alias) {
                                    is_prev_cx_root = true;
                                } else {
                                    token_caps |= binding.cap_bits;
                                }
                            }
                        }
                        if (is_prev_cx_root) {
                            prev_tok_kind = tok_kind;
                            is_prev_at = false;
                            continue;
                        }
                    }
                }

                if (token_caps != 0) {
                    subtree_caps |= token_caps;
                    if (result.first_inactive_cap_span.file_id.isNone()) {
                        result.first_inactive_cap_span = token_buffer.getTokenSpan(file_id, tok);
                    }
                }
                is_prev_cx_root = false;
                is_prev_at = (tok_kind == .at);
                prev_tok_kind = tok_kind;
            }

            result.all_inactive_caps_bits |= subtree_caps;
            if (is_in_pub_context) {
                result.has_pub_inactive_cfg_items = true;
                result.pub_inactive_caps_bits |= subtree_caps;
            }
            if (has_link_export) {
                result.link_ambient_inactive_caps_bits |= (subtree_caps | CapabilityBits.FFI | CapabilityBits.UNSAFE_OP);
            }
            cursor = subtree_end;
            continue;
        }

        if (is_own_pub and pub_scope_depth < pub_scope_ends.len) {
            pub_scope_ends[pub_scope_depth] = subtree_end;
            pub_scope_depth += 1;
        }
        if (is_body_container and body_scope_depth < body_scope_ends.len) {
            body_scope_ends[body_scope_depth] = subtree_end;
            body_scope_depth += 1;
        }
        cursor += 1;
    }

    return result;
}

// -------------- Symbol & Visibility Lint Sweeps ---------------

/// Returns `true` if `text` contains at least one non-ASCII byte (`>= 0x80`).
inline fn hasNonAsciiByte(text: []const u8) bool {
    for (text) |byte_val| {
        if (byte_val >= 0x80) return true;
    }
    return false;
}

/// Computes the exact non-synthesized token byte span `[min_start .. max_end)` covered by `cst_node`.
pub fn computeCstSubtreeTokenSpan(
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    cst_node: CstNodeIndex,
) Span {
    if (cst_node.isNone() or cst_node.asInt() >= cst_arena.countNodes()) {
        return Span.init(file_id, 0, 0);
    }
    const start_idx: usize = cst_node.asInt();
    const root_rec = cst_arena.getNode(cst_node);
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, root_rec.subtree_size), 1),
        cst_arena.countNodes(),
    );
    var first_start: ?u32 = null;
    var last_end: u32 = 0;
    var cursor = start_idx;
    while (cursor < end_idx) : (cursor += 1) {
        const sub = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
        if (sub.subtree_size <= 1 and !sub.flags.is_missing_or_injected and
            !sub.token.isNone() and sub.token.asInt() < token_buffer.countTokens())
        {
            const tok_rec = token_buffer.getToken(sub.token);
            if (!tok_rec.flags.is_synthesized) {
                if (first_start == null) first_start = tok_rec.byte_offset;
                last_end = tok_rec.byte_offset +| tok_rec.byte_len;
            }
        }
    }
    if (first_start) |fs| return Span.init(file_id, fs, @max(last_end, fs));
    return Span.init(file_id, 0, 0);
}

/// Returns `true` if `source[start_byte .. end_byte]` contains `//`, `/|`, `/#`, or `/*` comment markers.
fn hasCommentInSourceRange(source: []const u8, start_byte: u32, end_byte: u32) bool {
    const lo: usize = @min(@as(usize, start_byte), source.len);
    const hi: usize = @min(@max(@as(usize, end_byte), lo), source.len);
    const slice = source[lo..hi];
    var idx: usize = 0;
    while (idx + 1 < slice.len) : (idx += 1) {
        if (slice[idx] == '/') {
            const next_ch = slice[idx + 1];
            if (next_ch == '/' or next_ch == '|' or next_ch == '#' or next_ch == '*') return true;
        }
    }
    return false;
}

/// Returns `true` when every non-ASCII codepoint in `ident` is explicitly permitted by `settings.allowed_confusables`.
fn areAllNonAsciiConfusablesAllowed(ident: []const u8, settings: lint_filter.LintSettings) bool {
    if (settings.allowed_confusables.len == 0) return false;
    var has_seen_non_ascii = false;
    var pos: usize = 0;
    while (pos < ident.len) {
        const cur_b = ident[pos];
        if (cur_b < 0x80) {
            pos += 1;
            continue;
        }
        const seq_len = std.unicode.utf8ByteSequenceLength(cur_b) catch return false;
        if (pos + seq_len > ident.len) return false;
        const cp = std.unicode.utf8Decode(ident[pos .. pos + seq_len]) catch return false;
        has_seen_non_ascii = true;
        if (!settings.isAllowedConfusable(cp)) return false;
        pos += seq_len;
    }
    return has_seen_non_ascii;
}

/// Returns `true` if `sym_idx` is a currently active (non-`@cfg`-pruned, non-stale) symbol in `sym.scope_id`.
fn isSymbolActiveInScope(sym_table: *const SymbolTable, sym_idx: SymbolIndex) bool {
    if (sym_idx.isNone() or sym_idx.asInt() >= sym_table.symbols.items.len) return false;
    const sym = sym_table.getSymbol(sym_idx);
    if (sym.flags.is_builtin) return false;
    const key = packScopedSymbolKey(sym.scope_id, sym.name, sym.namespace);
    if (sym_table.scoped_map.get(key)) |active_idx| {
        if (active_idx == sym_idx) return true;
        const active_sym = sym_table.getSymbol(active_idx);
        if (active_sym.kind == .overload_group_sym and !active_sym.target_symbol.isNone() and
            active_sym.target_symbol.asInt() < sym_table.overload_sets.items.len)
        {
            for (sym_table.overload_sets.items[active_sym.target_symbol.asInt()].members.items) |ov_mem| {
                if (ov_mem == sym_idx) return true;
            }
        }
    }
    return false;
}

/// Checks `sym_idx` for `UTS #55` mixed-script confusables and `UTS #39` lexical skeleton collisions (`W0103`).
fn emitConfusableWarningForSymbol(
    sym_table: *const SymbolTable,
    sym_idx: SymbolIndex,
    settings: lint_filter.LintSettings,
    sink: *DiagnosticSink,
) !void {
    const sym = sym_table.getSymbol(sym_idx);
    if (sym.name_text.len == 0 or std.mem.eql(u8, sym.name_text, "_")) return;
    if (sym.decl_span.file_id.isNone()) return;

    const arena_alloc = sink.arena.asAllocator();
    const is_self_non_ascii = hasNonAsciiByte(sym.name_text);

    // [1] `UTS #55` mixed-script confusable chunk check (`pаypal`, `Строкa`; `Δt` / `μs` allowed):
    if (is_self_non_ascii and !areAllNonAsciiConfusablesAllowed(sym.name_text, settings)) {
        const chunk_res = unicode_confusables.analyzeUts55IdentifierChunks(sym.name_text);
        if (chunk_res.has_mixed_script_confusable) {
            var skel_buf: [256]u8 = undefined;
            const skel_str = unicode_confusables.computeUts39Skeleton(sym.name_text, &skel_buf);
            const msg = try std.fmt.allocPrint(
                arena_alloc,
                "identifier `{s}` mixes scripts with visually confusable character `U+{X:0>4}`",
                .{ sym.name_text, chunk_res.first_confusable_cp },
            );
            const labels = try arena_alloc.alloc(LabeledSpan, 1);
            labels[0] = .{
                .span = sym.decl_span,
                .label = "mixed-script confusable identifier (`UTS #55` / `UTS #39`)",
                .style = .primary,
            };
            const note_str = try std.fmt.allocPrint(
                arena_alloc,
                "help: replace homoglyph characters with unambiguous single-script spelling (ASCII skeleton `{s}`)",
                .{skel_str},
            );
            const notes = try arena_alloc.alloc([]const u8, 1);
            notes[0] = note_str;
            try sink.emit(.{
                .code = .w0103_confusable_ident,
                .severity = .warning,
                .primary_span = sym.decl_span,
                .message = msg,
                .labels = labels,
                .notes = notes,
            });
            return;
        }
    }

    // [2] `UTS #39` same-scope and ancestor-scope skeleton collision check (`let c = 1; let с = 2;`):
    var self_skel_buf: [256]u8 = undefined;
    const self_skel = unicode_confusables.computeUts39Skeleton(sym.name_text, &self_skel_buf);
    var cur_scope = sym.scope_id;
    var steps: usize = 0;
    while (!cur_scope.isNone() and cur_scope != sym_table.prelude_scope and
        cur_scope.asInt() < sym_table.scope_arena.countScopes() and steps <= MAX_SCOPE_DEPTH) : (steps += 1)
    {
        for (sym_table.getScopeMembers(cur_scope)) |other_idx| {
            if (other_idx == sym_idx) continue;
            const other = sym_table.getSymbol(other_idx);
            if (other.flags.is_builtin or other.namespace != sym.namespace) continue;
            if (other.name == sym.name or other.name_text.len == 0) continue;
            if (!is_self_non_ascii and !hasNonAsciiByte(other.name_text)) continue;
            if (cur_scope == sym.scope_id) {
                const is_other_earlier = if (other.decl_span.file_id == sym.decl_span.file_id and
                    other.decl_span.start_byte != sym.decl_span.start_byte)
                    other.decl_span.start_byte < sym.decl_span.start_byte
                else
                    other_idx.asInt() < sym_idx.asInt();
                if (!is_other_earlier) continue;
            }
            if ((is_self_non_ascii and areAllNonAsciiConfusablesAllowed(sym.name_text, settings)) or
                (hasNonAsciiByte(other.name_text) and
                    areAllNonAsciiConfusablesAllowed(other.name_text, settings)))
            {
                continue;
            }
            var other_skel_buf: [256]u8 = undefined;
            const other_skel = unicode_confusables.computeUts39Skeleton(other.name_text, &other_skel_buf);
            if (std.mem.eql(u8, self_skel, other_skel)) {
                const msg = try std.fmt.allocPrint(
                    arena_alloc,
                    "identifier `{s}` is visually confusable with `{s}` in scope (identical UTS #39 skeleton `{s}`)",
                    .{ sym.name_text, other.name_text, self_skel },
                );
                const has_same_file_other = !other.decl_span.file_id.isNone() and
                    other.decl_span.file_id == sym.decl_span.file_id and
                    (other.decl_span.start_byte != sym.decl_span.start_byte or
                        other.decl_span.end_byte != sym.decl_span.end_byte);
                const labels: []const LabeledSpan = if (has_same_file_other) blk_lbls: {
                    const two = try arena_alloc.alloc(LabeledSpan, 2);
                    two[0] = .{
                        .span = sym.decl_span,
                        .label = "confusable homoglyph identifier declared here",
                        .style = .primary,
                    };
                    two[1] = .{
                        .span = other.decl_span,
                        .label = try std.fmt.allocPrint(
                            arena_alloc,
                            "visually similar identifier `{s}` in scope here",
                            .{other.name_text},
                        ),
                        .style = .secondary,
                    };
                    break :blk_lbls two;
                } else blk_lbls: {
                    const one = try arena_alloc.alloc(LabeledSpan, 1);
                    one[0] = .{
                        .span = sym.decl_span,
                        .label = "confusable homoglyph identifier declared here",
                        .style = .primary,
                    };
                    break :blk_lbls one;
                };
                try sink.emit(.{
                    .code = .w0103_confusable_ident,
                    .severity = .warning,
                    .primary_span = sym.decl_span,
                    .message = msg,
                    .labels = labels,
                });
                return;
            }
        }
        cur_scope = sym_table.scope_arena.getScope(cur_scope).parent;
    }
}

/// Recursively checks non-local declarations in `mod_or_member_scope` of `file_id` for `W0103`.
fn checkModuleOrMemberScopeConfusablesRecursive(
    sym_table: *const SymbolTable,
    file_id: FileId,
    scope_id: ScopeId,
    settings: lint_filter.LintSettings,
    sink: *DiagnosticSink,
    depth: u32,
) anyerror!void {
    if (scope_id.isNone() or scope_id.asInt() >= sym_table.scope_arena.countScopes() or depth > 32) return;
    for (sym_table.getScopeMembers(scope_id)) |sym_idx| {
        if (!isSymbolActiveInScope(sym_table, sym_idx)) continue;
        const sym = sym_table.getSymbol(sym_idx).*;
        if (sym.flags.is_builtin) continue;
        if (sym.flags.is_imported and sym.decl_span.file_id != file_id) continue;
        if (sym.kind == .local_let_sym or sym.kind == .local_var_sym) continue;
        if (sym.kind == .param_sym) continue;
        if (sym.decl_span.file_id == file_id) {
            try emitConfusableWarningForSymbol(sym_table, sym_idx, settings, sink);
        }
        if (sym.flags.is_imported) continue;
        switch (sym.kind) {
            .module_sym => {
                if (!sym.target_scope.isNone() and
                    sym_table.scope_arena.getScope(sym.target_scope).file_id == file_id)
                {
                    try checkModuleOrMemberScopeConfusablesRecursive(
                        sym_table,
                        file_id,
                        sym.target_scope,
                        settings,
                        sink,
                        depth + 1,
                    );
                }
            },
            .struct_sym, .enum_sym, .union_sym, .bit_field_sym, .trait_sym => {
                if (!sym.target_scope.isNone()) {
                    try checkModuleOrMemberScopeConfusablesRecursive(
                        sym_table,
                        file_id,
                        sym.target_scope,
                        settings,
                        sink,
                        depth + 1,
                    );
                }
            },
            .fn_sym => {
                if (!sym.target_scope.isNone()) {
                    for (sym_table.getScopeMembers(sym.target_scope)) |p_idx| {
                        const p_sym = sym_table.getSymbol(p_idx).*;
                        if (p_sym.decl_span.file_id != file_id) continue;
                        if (p_sym.kind == .type_param_sym or p_sym.kind == .const_param_sym or
                            (p_sym.kind == .param_sym and sym.flags.is_prototype_only))
                        {
                            try emitConfusableWarningForSymbol(sym_table, p_idx, settings, sink);
                        }
                    }
                }
            },
            else => {},
        }
    }
}

/// Emits `W0103` (`confusable-ident`) on module, nominal, member, and prototype parameter declarations in `file_id`.
pub fn emitFileConfusableIdentifierWarnings(
    sym_table: *const SymbolTable,
    file_id: FileId,
    source: []const u8,
    settings: lint_filter.LintSettings,
    sink: *DiagnosticSink,
) !void {
    const file_mod_scope = sym_table.file_module_scopes.get(file_id.asInt()) orelse return;
    if (!hasNonAsciiByte(source) and
        !sym_table.hasNonAsciiSymbolInLexicalChain(file_mod_scope))
    {
        return;
    }
    try checkModuleOrMemberScopeConfusablesRecursive(sym_table, file_id, file_mod_scope, settings, sink, 0);
}

/// Non-backtracking stack frame for `collectFmtStringHoleIdents` (`SW-028`).
const FmtHoleScanFrame = struct {
    /// `true` while scanning outer/nested format-string text; `false` inside `{ … }` expression code.
    is_string_text: bool,
    /// Leading `#` delimiter count when `is_string_text == true`.
    hash_count: u8 = 0,
    /// Active `{` nesting depth inside a `{ … }` hole when `is_string_text == false`.
    brace_depth: u16 = 0,
    /// `true` after hitting top-level `:` format specifier separator inside `{ expr : spec }`.
    is_in_format_spec: bool = false,
};

/// Returns `true` if `byte_val` can start an identifier (`A..Z`, `a..z`, `_`, or UTF-8 lead byte `>= 0x80`).
inline fn isIdentStartByte(byte_val: u8) bool {
    return (byte_val >= 'A' and byte_val <= 'Z') or
        (byte_val >= 'a' and byte_val <= 'z') or
        byte_val == '_' or
        byte_val >= 0x80;
}

/// Returns `true` if `byte_val` can continue an identifier (`A..Z`, `a..z`, `0..9`, `_`, or UTF-8 byte `>= 0x80`).
inline fn isIdentContinueByte(byte_val: u8) bool {
    return isIdentStartByte(byte_val) or (byte_val >= '0' and byte_val <= '9');
}

/// Scans `{ … }` interpolation holes in `lit_bytes` (`f"…"` / `f#"…"#`) and records pre-interned `SymbolId`s (`SW-028`).
pub fn collectFmtStringHoleIdents(
    allocator: std.mem.Allocator,
    interner: *const StringInterner,
    lit_bytes: []const u8,
    out_idents: *std.AutoHashMapUnmanaged(SymbolId, void),
) !void {
    if (lit_bytes.len < 3 or lit_bytes[0] != 'f') return;
    var init_hashes: usize = 0;
    var cursor: usize = 1;
    while (cursor < lit_bytes.len and lit_bytes[cursor] == '#' and init_hashes < 255) : (cursor += 1) {
        init_hashes += 1;
    }
    if (cursor >= lit_bytes.len or lit_bytes[cursor] != '"') return;
    cursor += 1;
    const end_limit = lit_bytes.len -| (1 + init_hashes);
    if (cursor >= end_limit) return;

    var stack: [8]FmtHoleScanFrame = undefined;
    stack[0] = .{ .is_string_text = true, .hash_count = @intCast(init_hashes) };
    var stack_len: usize = 1;

    while (cursor < end_limit and stack_len > 0) {
        const top = &stack[stack_len - 1];
        if (top.is_string_text) {
            const cur_byte = lit_bytes[cursor];
            if (top.hash_count == 0 and cur_byte == '\\') {
                cursor = @min(cursor + 2, end_limit);
                continue;
            }
            if (cur_byte == '"') {
                var matched_hashes: usize = 0;
                while (matched_hashes < top.hash_count and
                    cursor + 1 + matched_hashes < end_limit and
                    lit_bytes[cursor + 1 + matched_hashes] == '#')
                {
                    matched_hashes += 1;
                }
                if (matched_hashes == top.hash_count) {
                    cursor += 1 + matched_hashes;
                    stack_len -= 1;
                    continue;
                }
            }
            if (cur_byte == '{') {
                if (cursor + 1 < end_limit and lit_bytes[cursor + 1] == '{') {
                    cursor += 2;
                    continue;
                }
                cursor += 1;
                if (stack_len < stack.len) {
                    stack[stack_len] = .{
                        .is_string_text = false,
                        .brace_depth = 1,
                        .is_in_format_spec = false,
                    };
                    stack_len += 1;
                }
                continue;
            }
            if (cur_byte == '}' and cursor + 1 < end_limit and lit_bytes[cursor + 1] == '}') {
                cursor += 2;
                continue;
            }
            cursor += 1;
            continue;
        }

        // Hole code mode (`{ expr [: spec] }`):
        const cur_byte = lit_bytes[cursor];
        if (cur_byte == '{') {
            top.brace_depth +|= 1;
            cursor += 1;
            continue;
        }
        if (cur_byte == '}') {
            if (top.brace_depth <= 1) {
                stack_len -= 1;
            } else {
                top.brace_depth -= 1;
            }
            cursor += 1;
            continue;
        }
        if (top.brace_depth == 1 and !top.is_in_format_spec and cur_byte == ':') {
            const next_byte: u8 = if (cursor + 1 < end_limit) lit_bytes[cursor + 1] else 0;
            if (next_byte != ':' and next_byte != '=') {
                top.is_in_format_spec = true;
                cursor += 1;
                continue;
            }
        }
        if (top.is_in_format_spec) {
            if (cur_byte == '$') {
                cursor += 1;
                const param_start = cursor;
                while (cursor < end_limit and isIdentContinueByte(lit_bytes[cursor])) : (cursor += 1) {}
                if (cursor > param_start) {
                    if (interner.lookup(lit_bytes[param_start..cursor])) |sym_id| {
                        try out_idents.put(allocator, sym_id, {});
                    }
                }
                if (cursor < end_limit and lit_bytes[cursor] == '$') cursor += 1;
                continue;
            }
            cursor += 1;
            continue;
        }

        // Nested `f"…"` / `f#"…"#` inside hole expression:
        if (cur_byte == 'f' and cursor + 1 < end_limit and
            (lit_bytes[cursor + 1] == '"' or lit_bytes[cursor + 1] == '#') and
            (cursor == 0 or !isIdentContinueByte(lit_bytes[cursor - 1])))
        {
            var sub_hashes: usize = 0;
            var scan_pos = cursor + 1;
            while (scan_pos < end_limit and lit_bytes[scan_pos] == '#' and sub_hashes < 255) : (scan_pos += 1) {
                sub_hashes += 1;
            }
            if (scan_pos < end_limit and lit_bytes[scan_pos] == '"') {
                cursor = scan_pos + 1;
                if (stack_len < stack.len) {
                    stack[stack_len] = .{ .is_string_text = true, .hash_count = @intCast(sub_hashes) };
                    stack_len += 1;
                }
                continue;
            }
        }

        // Skip plain/raw/byte string and char literals inside hole code so their text isn't treated as identifiers:
        if ((cur_byte == 'r' or cur_byte == 'b') and cursor + 1 < end_limit and
            (cursor == 0 or !isIdentContinueByte(lit_bytes[cursor - 1])))
        {
            var p_pos = cursor + 1;
            if (cur_byte == 'b' and p_pos < end_limit and lit_bytes[p_pos] == 'r') p_pos += 1;
            var raw_hashes: usize = 0;
            while (p_pos < end_limit and lit_bytes[p_pos] == '#' and raw_hashes < 255) : (p_pos += 1) {
                raw_hashes += 1;
            }
            if (p_pos < end_limit and (lit_bytes[p_pos] == '"' or (raw_hashes == 0 and lit_bytes[p_pos] == '\''))) {
                const quote_ch = lit_bytes[p_pos];
                const is_raw_lit = (lit_bytes[cursor] == 'r') or
                    (cursor + 1 < p_pos and lit_bytes[cursor + 1] == 'r') or
                    raw_hashes > 0;
                cursor = p_pos + 1;
                while (cursor < end_limit) {
                    if (!is_raw_lit and lit_bytes[cursor] == '\\') {
                        cursor = @min(cursor + 2, end_limit);
                        continue;
                    }
                    if (lit_bytes[cursor] == quote_ch) {
                        var close_hashes: usize = 0;
                        while (close_hashes < raw_hashes and
                            cursor + 1 + close_hashes < end_limit and
                            lit_bytes[cursor + 1 + close_hashes] == '#')
                        {
                            close_hashes += 1;
                        }
                        if (close_hashes == raw_hashes) {
                            cursor += 1 + close_hashes;
                            break;
                        }
                    }
                    cursor += 1;
                }
                continue;
            }
        }
        if (cur_byte == '"' or cur_byte == '\'') {
            const quote_ch = cur_byte;
            cursor += 1;
            while (cursor < end_limit) {
                if (lit_bytes[cursor] == '\\') {
                    cursor = @min(cursor + 2, end_limit);
                    continue;
                }
                if (lit_bytes[cursor] == quote_ch) {
                    cursor += 1;
                    break;
                }
                cursor += 1;
            }
            continue;
        }

        // Extract identifier tokens (skipping numeric suffixes like `42_usize` when preceded by `[0-9]`):
        if (isIdentStartByte(cur_byte)) {
            const prev_is_digit = cursor > 0 and lit_bytes[cursor - 1] >= '0' and lit_bytes[cursor - 1] <= '9';
            const ident_start = cursor;
            cursor += 1;
            while (cursor < end_limit and isIdentContinueByte(lit_bytes[cursor])) : (cursor += 1) {}
            if (!prev_is_digit) {
                if (interner.lookup(lit_bytes[ident_start..cursor])) |sym_id| {
                    try out_idents.put(allocator, sym_id, {});
                }
            }
            continue;
        }
        cursor += 1;
    }
}

/// Evaluates a pure `@cfg(…)` boolean token expression (`not`, `and`, `or`, `(…)`, `@cfg(…)`); returns `null` if non-`@cfg` atoms exist.
fn evalPureInlineCfgTokens(
    cfg_env: *const CfgEnv,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cond_tokens: []const TokenIndex,
    pos: *usize,
    depth: u32,
) ?bool {
    if (depth > 16) return null;
    var lhs = evalPureInlineCfgAndTokens(cfg_env, file_id, source, token_buffer, cond_tokens, pos, depth) orelse
        return null;
    while (pos.* < cond_tokens.len and token_buffer.getToken(cond_tokens[pos.*]).kind == .kw_or) {
        pos.* += 1;
        const rhs = evalPureInlineCfgAndTokens(cfg_env, file_id, source, token_buffer, cond_tokens, pos, depth) orelse
            return null;
        lhs = lhs or rhs;
    }
    return lhs;
}

/// Evaluates `and`-chained atoms inside `evalPureInlineCfgTokens`.
fn evalPureInlineCfgAndTokens(
    cfg_env: *const CfgEnv,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cond_tokens: []const TokenIndex,
    pos: *usize,
    depth: u32,
) ?bool {
    var lhs = evalPureInlineCfgAtomTokens(cfg_env, file_id, source, token_buffer, cond_tokens, pos, depth) orelse
        return null;
    while (pos.* < cond_tokens.len and token_buffer.getToken(cond_tokens[pos.*]).kind == .kw_and) {
        pos.* += 1;
        const rhs = evalPureInlineCfgAtomTokens(cfg_env, file_id, source, token_buffer, cond_tokens, pos, depth) orelse
            return null;
        lhs = lhs and rhs;
    }
    return lhs;
}

/// Evaluates a single `not`, `(…)`, or `@cfg(…)` atom inside `evalPureInlineCfgTokens`.
fn evalPureInlineCfgAtomTokens(
    cfg_env: *const CfgEnv,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cond_tokens: []const TokenIndex,
    pos: *usize,
    depth: u32,
) ?bool {
    if (pos.* >= cond_tokens.len or depth > 16) return null;
    const tok = cond_tokens[pos.*];
    const kind = token_buffer.getToken(tok).kind;
    if (kind == .kw_not) {
        pos.* += 1;
        const inner = evalPureInlineCfgAtomTokens(
            cfg_env,
            file_id,
            source,
            token_buffer,
            cond_tokens,
            pos,
            depth + 1,
        ) orelse return null;
        return !inner;
    }
    if (kind == .lparen) {
        pos.* += 1;
        const inner = evalPureInlineCfgTokens(
            cfg_env,
            file_id,
            source,
            token_buffer,
            cond_tokens,
            pos,
            depth + 1,
        ) orelse return null;
        if (pos.* >= cond_tokens.len or token_buffer.getToken(cond_tokens[pos.*]).kind != .rparen) return null;
        pos.* += 1;
        return inner;
    }
    if (kind == .at and pos.* + 2 < cond_tokens.len) {
        const name_tok = cond_tokens[pos.* + 1];
        const lp_tok = cond_tokens[pos.* + 2];
        if (isIdentifierToken(token_buffer.getToken(name_tok).kind) and
            std.mem.eql(u8, extractTokenSlice(source, token_buffer, name_tok), "cfg") and
            token_buffer.getToken(lp_tok).kind == .lparen)
        {
            pos.* += 3;
            const pred_start = pos.*;
            var paren_depth: u32 = 1;
            while (pos.* < cond_tokens.len and paren_depth > 0) : (pos.* += 1) {
                const sub_k = token_buffer.getToken(cond_tokens[pos.*]).kind;
                if (sub_k == .lparen) {
                    paren_depth += 1;
                } else if (sub_k == .rparen) {
                    paren_depth -= 1;
                    if (paren_depth == 0) {
                        const pred_slice = cond_tokens[pred_start..pos.*];
                        pos.* += 1;
                        return evaluateCfgTokenSliceWithEnv(
                            cfg_env,
                            file_id,
                            source,
                            token_buffer,
                            pred_slice,
                            true,
                            Span.ZERO,
                            null,
                        ) catch null;
                    }
                }
            }
        }
    }
    return null;
}

/// Records all pre-interned identifier and `f"…"` hole `SymbolId`s inside CST range `[range_start .. range_end)`.
fn recordIdentsInCstRange(
    allocator: std.mem.Allocator,
    interner: *const StringInterner,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    range_start: usize,
    range_end: usize,
    is_skipping_attrs: bool,
    out_idents: *std.AutoHashMapUnmanaged(SymbolId, void),
) !void {
    const tok_total = token_buffer.countTokens();
    var scan_cur = range_start;
    while (scan_cur < range_end) {
        const sub = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(scan_cur)));
        if (is_skipping_attrs and sub.kind == .attribute) {
            scan_cur += @max(@as(usize, sub.subtree_size), 1);
            continue;
        }
        if (sub.subtree_size <= 1 and !sub.flags.is_missing_or_injected and
            !sub.token.isNone() and sub.token.asInt() < tok_total)
        {
            const tok_rec = token_buffer.getToken(sub.token);
            if (!tok_rec.flags.is_synthesized) {
                if (isIdentifierToken(tok_rec.kind) or isModuleSegmentExtraToken(tok_rec.kind)) {
                    const lex = extractTokenSlice(source, token_buffer, sub.token);
                    if (interner.lookup(lex)) |sym_id| {
                        try out_idents.put(allocator, sym_id, {});
                    }
                } else if (tok_rec.kind == .fmt_string_lit) {
                    try collectFmtStringHoleIdents(
                        allocator,
                        interner,
                        extractTokenSlice(source, token_buffer, sub.token),
                        out_idents,
                    );
                }
            }
        }
        scan_cur += 1;
    }
}

/// Scans inactive branches of inline `if @cfg(…) => A else B` / `if @cfg(…) { A } else { B }` inside `[node_start .. node_end)` (`SW-029`).
fn collectInactiveInlineCfgBranchesInCstNode(
    allocator: std.mem.Allocator,
    cfg_env: *const CfgEnv,
    interner: *const StringInterner,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    node_start: usize,
    node_end: usize,
    out_idents: *std.AutoHashMapUnmanaged(SymbolId, void),
) !void {
    const tok_total = token_buffer.countTokens();
    var leaf_toks: [256]struct { cst_pos: usize, tok: TokenIndex } = undefined;
    var leaf_len: usize = 0;

    var cur = node_start + 1;
    while (cur < node_end and leaf_len < leaf_toks.len) : (cur += 1) {
        const sub = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cur)));
        if (sub.subtree_size <= 1 and !sub.flags.is_missing_or_injected and
            !sub.token.isNone() and sub.token.asInt() < tok_total and
            !token_buffer.getToken(sub.token).flags.is_synthesized)
        {
            leaf_toks[leaf_len] = .{ .cst_pos = cur, .tok = sub.token };
            leaf_len += 1;
        }
    }
    if (leaf_len < 5) return;

    var idx: usize = 0;
    while (idx < leaf_len) {
        if (token_buffer.getToken(leaf_toks[idx].tok).kind != .kw_if) {
            idx += 1;
            continue;
        }
        var cond_toks: [128]TokenIndex = undefined;
        var cond_len: usize = 0;
        var paren_depth: u32 = 0;
        var scan_i = idx + 1;
        var body_opener: TokenKind = .eof;
        while (scan_i < leaf_len) : (scan_i += 1) {
            const tk = token_buffer.getToken(leaf_toks[scan_i].tok).kind;
            if (paren_depth == 0 and (tk == .fat_arrow or tk == .lbrace)) {
                body_opener = tk;
                break;
            }
            if (tk == .lparen) {
                paren_depth += 1;
            } else if (tk == .rparen and paren_depth > 0) {
                paren_depth -= 1;
            }
            if (cond_len < cond_toks.len) {
                cond_toks[cond_len] = leaf_toks[scan_i].tok;
                cond_len += 1;
            }
        }
        if (body_opener == .eof or cond_len == 0) {
            idx += 1;
            continue;
        }
        var eval_pos: usize = 0;
        const cond_opt = evalPureInlineCfgTokens(
            cfg_env,
            file_id,
            source,
            token_buffer,
            cond_toks[0..cond_len],
            &eval_pos,
            0,
        );
        if (cond_opt == null or eval_pos != cond_len) {
            idx += 1;
            continue;
        }
        const is_cond_true = cond_opt.?;

        // Locate end of `then` branch and optional matching `else` branch:
        const then_first_i = scan_i + 1;
        var then_end_i = leaf_len;
        var else_kw_i: ?usize = null;
        if (body_opener == .lbrace) {
            var brace_d: u32 = 1;
            var bi = scan_i + 1;
            while (bi < leaf_len and brace_d > 0) : (bi += 1) {
                const bk = token_buffer.getToken(leaf_toks[bi].tok).kind;
                if (bk == .lbrace) {
                    brace_d += 1;
                } else if (bk == .rbrace) {
                    brace_d -= 1;
                }
            }
            then_end_i = bi;
            if (bi < leaf_len and token_buffer.getToken(leaf_toks[bi].tok).kind == .kw_else) {
                else_kw_i = bi;
            }
        } else {
            var brace_d: u32 = 0;
            var paren_d: u32 = 0;
            var brack_d: u32 = 0;
            var bi = scan_i + 1;
            while (bi < leaf_len) : (bi += 1) {
                const bk = token_buffer.getToken(leaf_toks[bi].tok).kind;
                if (bk == .lbrace) {
                    brace_d += 1;
                } else if (bk == .rbrace and brace_d > 0) {
                    brace_d -= 1;
                } else if (bk == .lparen) {
                    paren_d += 1;
                } else if (bk == .rparen and paren_d > 0) {
                    paren_d -= 1;
                } else if (bk == .lbracket) {
                    brack_d += 1;
                } else if (bk == .rbracket and brack_d > 0) {
                    brack_d -= 1;
                } else if (brace_d == 0 and paren_d == 0 and brack_d == 0) {
                    if (bk == .kw_else) {
                        then_end_i = bi;
                        else_kw_i = bi;
                        break;
                    }
                    if (bk == .semi) {
                        then_end_i = bi;
                        break;
                    }
                }
            }
        }

        if (!is_cond_true) {
            if (then_first_i < then_end_i) {
                try recordIdentsInCstRange(
                    allocator,
                    interner,
                    source,
                    token_buffer,
                    cst_arena,
                    leaf_toks[then_first_i].cst_pos,
                    leaf_toks[then_end_i - 1].cst_pos + 1,
                    false,
                    out_idents,
                );
            }
            idx = if (else_kw_i) |ek| ek + 1 else then_end_i;
            continue;
        }

        // `is_cond_true == true`: `else` branch (up to top-level `;` or end of `if_expr`) is inactive:
        if (else_kw_i) |ek| {
            const else_first_i = ek + 1;
            var else_end_i = leaf_len;
            var brace_d: u32 = 0;
            var paren_d: u32 = 0;
            var brack_d: u32 = 0;
            var ei = else_first_i;
            while (ei < leaf_len) : (ei += 1) {
                const ek_kind = token_buffer.getToken(leaf_toks[ei].tok).kind;
                if (ek_kind == .lbrace) {
                    brace_d += 1;
                } else if (ek_kind == .rbrace and brace_d > 0) {
                    brace_d -= 1;
                } else if (ek_kind == .lparen) {
                    paren_d += 1;
                } else if (ek_kind == .rparen and paren_d > 0) {
                    paren_d -= 1;
                } else if (ek_kind == .lbracket) {
                    brack_d += 1;
                } else if (ek_kind == .rbracket and brack_d > 0) {
                    brack_d -= 1;
                } else if (brace_d == 0 and paren_d == 0 and brack_d == 0 and ek_kind == .semi) {
                    else_end_i = ei;
                    break;
                }
            }
            if (else_first_i < else_end_i) {
                try recordIdentsInCstRange(
                    allocator,
                    interner,
                    source,
                    token_buffer,
                    cst_arena,
                    leaf_toks[else_first_i].cst_pos,
                    leaf_toks[else_end_i - 1].cst_pos + 1,
                    false,
                    out_idents,
                );
            }
            idx = else_end_i;
            continue;
        }
        idx = then_end_i;
    }
}

/// Collects pre-interned `SymbolId`s referenced inside skipped `.test_item` / `.bench_item` CST subtrees (`SW-028`).
pub fn collectFileSkippedTestBenchIdents(
    allocator: std.mem.Allocator,
    interner: *const StringInterner,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    out_idents: *std.AutoHashMapUnmanaged(SymbolId, void),
) !void {
    const cst_count = cst_arena.countNodes();
    if (cst_count <= 1) return;

    var cursor: usize = 1;
    while (cursor < cst_count) {
        const node = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
        const step = @max(@as(usize, node.subtree_size), 1);
        const subtree_end = @min(cursor + step, cst_count);
        if (node.kind == .test_item or node.kind == .bench_item) {
            try recordIdentsInCstRange(
                allocator,
                interner,
                source,
                token_buffer,
                cst_arena,
                cursor + 1,
                subtree_end,
                false,
                out_idents,
            );
            cursor = subtree_end;
            continue;
        }
        if (node.kind == .mod_item) {
            cursor += 1;
            continue;
        }
        cursor = subtree_end;
    }
}

/// Collects interned `SymbolId` handles referenced inside `@cfg`-disabled CST subtrees of `file_id` (`wasmtime` guard).
pub fn collectFileInactiveCfgIdents(
    allocator: std.mem.Allocator,
    sym_table: *const SymbolTable,
    interner: *const StringInterner,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    out_idents: *std.AutoHashMapUnmanaged(SymbolId, void),
) !void {
    const cst_count = cst_arena.countNodes();
    if (cst_count == 0) return;
    const effective_cfg = sym_table.resolveCfgEnvForFile(file_id);

    var cursor: usize = 0;
    while (cursor < cst_count) {
        const cst_id = CstNodeIndex.fromInt(@intCast(cursor));
        const node = cst_arena.getNode(cst_id);
        const subtree_end = @min(cursor + @max(@as(usize, node.subtree_size), 1), cst_count);
        if (cursor > 0 and node.subtree_size > 1 and node.kind != .attribute) {
            const is_enabled = try evaluateCstNodeCfgWithEnv(
                &effective_cfg,
                file_id,
                source,
                token_buffer,
                cst_arena,
                cst_id,
                null,
            );
            if (!is_enabled) {
                try recordIdentsInCstRange(
                    allocator,
                    interner,
                    source,
                    token_buffer,
                    cst_arena,
                    cursor + 1,
                    subtree_end,
                    false,
                    out_idents,
                );
                cursor = subtree_end;
                continue;
            }
            if (node.kind == .type_alias_item or node.kind == .if_expr) {
                try collectInactiveInlineCfgBranchesInCstNode(
                    allocator,
                    &effective_cfg,
                    interner,
                    file_id,
                    source,
                    token_buffer,
                    cst_arena,
                    cursor,
                    subtree_end,
                    out_idents,
                );
            }
        }
        cursor += 1;
    }
}

/// Returns `true` if `cst_node` carries a leading `@used` or `@wasm_export` attribute.
fn hasUsedOrWasmExportAttrInCst(
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    cst_node: CstNodeIndex,
) bool {
    if (cst_node.isNone() or cst_node.asInt() >= cst_arena.countNodes()) return false;
    const start_idx: usize = cst_node.asInt();
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, cst_arena.getNode(cst_node).subtree_size), 1),
        cst_arena.countNodes(),
    );
    var cur = start_idx + 1;
    while (cur < end_idx) : (cur += 1) {
        const sub = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cur)));
        if (sub.kind == .block or sub.kind == .fn_expr_body or sub.kind == .param_list) break;
        if (sub.kind == .attribute) {
            const attr_end = @min(cur + @max(@as(usize, sub.subtree_size), 1), end_idx);
            var ac = cur + 1;
            while (ac < attr_end) : (ac += 1) {
                const leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(ac)));
                if (leaf.subtree_size <= 1 and !leaf.token.isNone() and
                    leaf.token.asInt() < token_buffer.countTokens())
                {
                    const lk = token_buffer.getToken(leaf.token).kind;
                    if (lk == .at) continue;
                    if (isIdentifierToken(lk)) {
                        const attr_lex = extractTokenSlice(source, token_buffer, leaf.token);
                        if (std.mem.eql(u8, attr_lex, "used") or std.mem.eql(u8, attr_lex, "wasm_export")) {
                            return true;
                        }
                    }
                    break;
                }
            }
            if (sub.subtree_size > 1) cur += @as(usize, sub.subtree_size) - 1;
        }
    }
    return false;
}

/// Recursively emits `W0402` (`unused-binding`, `.maybe_incorrect`) for unreferenced private items in `mod_scope`.
fn emitUnusedPrivateItemsInModuleScope(
    sym_table: *const SymbolTable,
    interner: *StringInterner,
    file_id: FileId,
    mod_scope: ScopeId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    inactive_cfg_idents: *const std.AutoHashMapUnmanaged(SymbolId, void),
    sink: *DiagnosticSink,
    depth: u32,
) anyerror!void {
    if (mod_scope.isNone() or mod_scope.asInt() >= sym_table.scope_arena.countScopes() or depth > 32) return;
    const arena_alloc = sink.arena.asAllocator();

    for (sym_table.getScopeMembers(mod_scope)) |sym_idx| {
        if (!isSymbolActiveInScope(sym_table, sym_idx)) continue;
        const sym = sym_table.getSymbol(sym_idx).*;
        if (sym.flags.is_builtin or sym.flags.is_imported) continue;

        if (sym.kind == .module_sym) {
            if (!sym.target_scope.isNone() and
                sym_table.scope_arena.getScope(sym.target_scope).file_id == file_id)
            {
                try emitUnusedPrivateItemsInModuleScope(
                    sym_table,
                    interner,
                    file_id,
                    sym.target_scope,
                    source,
                    token_buffer,
                    cst_arena,
                    inactive_cfg_idents,
                    sink,
                    depth + 1,
                );
            }
            continue;
        }

        const kind_noun: ?[]const u8 = switch (sym.kind) {
            .fn_sym => "function",
            .const_sym => "constant",
            .struct_sym => "struct",
            .enum_sym => "enum",
            .union_sym => "union",
            .bit_field_sym => "bit_field",
            .type_alias_sym, .type_group_sym, .distinct_type_sym, .refined_type_sym => "type",
            .trait_sym => "trait",
            else => null,
        };
        if (kind_noun == null) continue;
        if (sym.visibility != .private or sym.flags.is_used or sym.flags.is_extern or sym.flags.is_from_error) continue;
        if (sym.extra_flags.is_test or sym.extra_flags.is_bench or sym.extra_flags.is_constructor) continue;
        if (sym.contract_flags.is_export or sym.contract_flags.is_ifunc or
            sym.contract_flags.has_link_name or sym.contract_flags.has_link_section)
        {
            continue;
        }
        if (sym.decl_span.file_id != file_id or sym.name_text.len == 0) continue;
        if (std.mem.startsWith(u8, sym.name_text, "_") or std.mem.eql(u8, sym.name_text, "main")) continue;
        if (inactive_cfg_idents.contains(sym.name)) continue;
        if (hasUsedOrWasmExportAttrInCst(source, token_buffer, cst_arena, sym.cst_node)) continue;

        var fixes_slice: []const SuggestedFix = &.{};
        if (sym.kind == .fn_sym) {
            const prefixed_name = try std.fmt.allocPrint(arena_alloc, "_{s}", .{sym.name_text});
            const edit = try arena_alloc.alloc(TextEdit, 1);
            edit[0] = .{
                .file_id = file_id,
                .start_byte = sym.decl_span.start_byte,
                .end_byte = sym.decl_span.end_byte,
                .replacement_id = try interner.intern(prefixed_name),
            };
            const fix = try arena_alloc.alloc(SuggestedFix, 1);
            fix[0] = .{
                .message = "prefix the unused private function with `_` to silence this warning",
                .applicability = .maybe_incorrect,
                .priority = .lint_idiom,
                .edits = edit,
            };
            fixes_slice = fix;
        } else if (!sym.cst_node.isNone()) {
            const item_sp = computeCstSubtreeTokenSpan(file_id, token_buffer, cst_arena, sym.cst_node);
            if (item_sp.end_byte > item_sp.start_byte and
                item_sp.start_byte <= sym.decl_span.start_byte and
                sym.decl_span.end_byte <= item_sp.end_byte and
                !hasCommentInSourceRange(source, item_sp.start_byte, item_sp.end_byte))
            {
                const rem = computeFullLineItemRemovalBounds(source, item_sp.start_byte, item_sp.end_byte);
                const edit = try arena_alloc.alloc(TextEdit, 1);
                edit[0] = .{
                    .file_id = file_id,
                    .start_byte = rem.start,
                    .end_byte = rem.end,
                    .replacement_id = try interner.intern(""),
                };
                const fix = try arena_alloc.alloc(SuggestedFix, 1);
                fix[0] = .{
                    .message = try std.fmt.allocPrint(arena_alloc, "remove unused private {s} `{s}`", .{ kind_noun.?, sym.name_text }),
                    .applicability = .maybe_incorrect,
                    .priority = .lint_idiom,
                    .edits = edit,
                };
                fixes_slice = fix;
            }
        }
        const labels = try arena_alloc.alloc(LabeledSpan, 1);
        labels[0] = .{
            .span = sym.decl_span,
            .label = try std.fmt.allocPrint(arena_alloc, "private {s} `{s}` is never used", .{ kind_noun.?, sym.name_text }),
            .style = .primary,
        };
        const notes = try arena_alloc.alloc([]const u8, 1);
        notes[0] = if (sym.kind == .fn_sym)
            "help: remove the unused function or prefix its name with `_` if kept intentionally"
        else
            "help: remove the unused item or add `@allow(unused-binding, reason=\"…\")` if kept intentionally";
        try sink.emit(.{
            .code = .w0402_unused_binding,
            .severity = .warning,
            .primary_span = sym.decl_span,
            .message = try std.fmt.allocPrint(arena_alloc, "unused private {s} `{s}`", .{ kind_noun.?, sym.name_text }),
            .labels = labels,
            .notes = notes,
            .suggestions = fixes_slice,
        });
    }
}

/// Emits `W0402` (`unused-binding`) for unreferenced module-private items in `file_id` when the file is error-free.
pub fn emitFileUnusedPrivateItemWarnings(
    sym_table: *const SymbolTable,
    interner: *StringInterner,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    inactive_cfg_idents: *const std.AutoHashMapUnmanaged(SymbolId, void),
    sink: *DiagnosticSink,
) !void {
    const file_mod_scope = sym_table.file_module_scopes.get(file_id.asInt()) orelse return;
    try emitUnusedPrivateItemsInModuleScope(
        sym_table,
        interner,
        file_id,
        file_mod_scope,
        source,
        token_buffer,
        cst_arena,
        inactive_cfg_idents,
        sink,
        0,
    );
}

/// Counts syntactic leaf `.use_tree` nodes inside `tree_cst` (detecting partially unresolved `use` groups).
pub fn countSyntacticUseTreeLeaves(cst_arena: *const LosslessCstArena, tree_cst: CstNodeIndex) usize {
    if (tree_cst.isNone() or tree_cst.asInt() >= cst_arena.countNodes()) return 0;
    const start_idx: usize = tree_cst.asInt();
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, cst_arena.getNode(tree_cst).subtree_size), 1),
        cst_arena.countNodes(),
    );
    var child_trees: usize = 0;
    var cursor = start_idx + 1;
    while (cursor < end_idx) {
        const sub_id = CstNodeIndex.fromInt(@intCast(cursor));
        const sub = cst_arena.getNode(sub_id);
        if (isUseSymbolTreeKind(sub.kind) or sub.kind == .use_module_spec) {
            child_trees += countSyntacticUseTreeLeaves(cst_arena, sub_id);
            cursor += @max(@as(usize, sub.subtree_size), 1);
            continue;
        }
        cursor += 1;
    }
    return if (child_trees > 0) child_trees else 1;
}

/// Expands `[item_start .. item_end)` to a clean full-line deletion when sole item on its line(s) and comment-free.
fn computeFullLineItemRemovalBounds(source: []const u8, item_start: u32, item_end: u32) struct { start: u32, end: u32 } {
    const start_usize: usize = @min(@as(usize, item_start), source.len);
    const end_usize: usize = @min(@max(@as(usize, item_end), start_usize), source.len);
    if (hasCommentInSourceRange(source, item_start, item_end)) {
        return .{ .start = item_start, .end = item_end };
    }
    var line_lo = start_usize;
    while (line_lo > 0 and (source[line_lo - 1] == ' ' or source[line_lo - 1] == '\t')) : (line_lo -= 1) {}
    const is_at_line_start = (line_lo == 0 or source[line_lo - 1] == '\n');

    var line_hi = end_usize;
    while (line_hi < source.len and (source[line_hi] == ' ' or source[line_hi] == '\t')) : (line_hi += 1) {}
    if (is_at_line_start) {
        if (line_hi < source.len and source[line_hi] == '\r' and line_hi + 1 < source.len and source[line_hi + 1] == '\n') {
            return .{ .start = @intCast(line_lo), .end = @intCast(line_hi + 2) };
        }
        if (line_hi < source.len and source[line_hi] == '\n') {
            return .{ .start = @intCast(line_lo), .end = @intCast(line_hi + 1) };
        }
        if (line_hi == source.len) {
            return .{ .start = @intCast(line_lo), .end = @intCast(line_hi) };
        }
    }
    if (end_usize < source.len and source[end_usize] == ' ') {
        return .{ .start = item_start, .end = item_end + 1 };
    }
    return .{ .start = item_start, .end = item_end };
}

/// Recursively computes surgical `TextEdit`s pruning `dead_leaves` inside a braced `.use_tree` (`W0404`).
pub fn collectPrunedUseTreeEditsRecursive(
    allocator: std.mem.Allocator,
    interner: *StringInterner,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    tree_cst: CstNodeIndex,
    dead_leaf_cst_set: *const std.AutoHashMapUnmanaged(u32, void),
    out_edits: *std.ArrayListUnmanaged(TextEdit),
) !bool {
    if (tree_cst.isNone() or tree_cst.asInt() >= cst_arena.countNodes()) return false;
    const start_idx: usize = tree_cst.asInt();
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, cst_arena.getNode(tree_cst).subtree_size), 1),
        cst_arena.countNodes(),
    );

    const ChildTreeEntry = struct {
        cst_id: CstNodeIndex,
        span: Span,
        is_all_dead: bool,
    };
    var children: std.ArrayListUnmanaged(ChildTreeEntry) = .empty;
    defer children.deinit(allocator);

    var dot_before_lbrace_tok: TokenIndex = .none;
    var lbrace_tok: TokenIndex = .none;
    var rbrace_tok: TokenIndex = .none;
    var prev_leaf_tok: TokenIndex = .none;

    var cursor = start_idx + 1;
    while (cursor < end_idx) {
        const sub_id = CstNodeIndex.fromInt(@intCast(cursor));
        const sub = cst_arena.getNode(sub_id);
        if (isUseSymbolTreeKind(sub.kind) or sub.kind == .use_module_spec) {
            const sub_leaves = countSyntacticUseTreeLeaves(cst_arena, sub_id);
            const is_sub_dead = if (sub_leaves == 1 and isLeafUseTreeCst(cst_arena, sub_id))
                dead_leaf_cst_set.contains(sub_id.asInt())
            else
                areAllLeavesDeadInUseTree(cst_arena, sub_id, dead_leaf_cst_set);
            try children.append(allocator, .{
                .cst_id = sub_id,
                .span = computeCstSubtreeTokenSpan(file_id, token_buffer, cst_arena, sub_id),
                .is_all_dead = is_sub_dead,
            });
            cursor += @max(@as(usize, sub.subtree_size), 1);
            continue;
        }
        if (sub.subtree_size <= 1 and !sub.flags.is_missing_or_injected and
            !sub.token.isNone() and sub.token.asInt() < token_buffer.countTokens())
        {
            const tk = token_buffer.getToken(sub.token).kind;
            if (tk == .lbrace and lbrace_tok.isNone()) {
                lbrace_tok = sub.token;
                if (!prev_leaf_tok.isNone() and token_buffer.getToken(prev_leaf_tok).kind == .dot) {
                    dot_before_lbrace_tok = prev_leaf_tok;
                }
            } else if (tk == .rbrace) {
                rbrace_tok = sub.token;
            }
            prev_leaf_tok = sub.token;
        }
        cursor += 1;
    }

    if (children.items.len == 0) return true;
    if (lbrace_tok.isNone() or rbrace_tok.isNone()) {
        return lbrace_tok.isNone() and
            rbrace_tok.isNone() and
            children.items.len == 1 and
            !children.items[0].is_all_dead and
            isLeafUseTreeCst(cst_arena, children.items[0].cst_id);
    }

    var kept_count: usize = 0;
    var sole_kept_idx: usize = 0;
    for (children.items, 0..) |ch, idx| {
        if (!ch.is_all_dead) {
            kept_count += 1;
            sole_kept_idx = idx;
        }
    }
    if (kept_count == 0) return false;

    const lbrace_span = token_buffer.getTokenSpan(file_id, lbrace_tok);
    const rbrace_span = token_buffer.getTokenSpan(file_id, rbrace_tok);

    // Collapse `{sole_kept}` -> `sole_kept` (recursively unwrapping any nested 1-variant `Type.{Ok}` -> `Type.Ok`)
    // whenever `{ … }` reduces to 1 surviving `SymbolGroupItem` or `VariantBinding` (`ADR-33B`):
    if (kept_count == 1) {
        const kept_child = children.items[sole_kept_idx];
        if (!hasCommentInSourceRange(source, lbrace_span.start_byte, rbrace_span.end_byte)) {
            const kept_s: usize = @min(@as(usize, kept_child.span.start_byte), source.len);
            const kept_e: usize = @min(@max(@as(usize, kept_child.span.end_byte), kept_s), source.len);
            const kept_slice = source[kept_s..kept_e];

            if (!isLeafUseTreeCst(cst_arena, kept_child.cst_id)) {
                var inner_edits: std.ArrayListUnmanaged(TextEdit) = .empty;
                defer inner_edits.deinit(allocator);
                const inner_ok = try collectPrunedUseTreeEditsRecursive(
                    allocator,
                    interner,
                    file_id,
                    source,
                    token_buffer,
                    cst_arena,
                    kept_child.cst_id,
                    dead_leaf_cst_set,
                    &inner_edits,
                );
                if (!inner_ok) return false;

                var spliced_buf: std.ArrayListUnmanaged(u8) = .empty;
                defer spliced_buf.deinit(allocator);
                var cursor_byte: usize = kept_s;
                for (inner_edits.items) |in_edit| {
                    const edit_s: usize = @min(@max(@as(usize, in_edit.start_byte), cursor_byte), kept_e);
                    const edit_e: usize = @min(@max(@as(usize, in_edit.end_byte), edit_s), kept_e);
                    try spliced_buf.appendSlice(allocator, source[cursor_byte..edit_s]);
                    try spliced_buf.appendSlice(allocator, interner.get(in_edit.replacement_id));
                    cursor_byte = edit_e;
                }
                try spliced_buf.appendSlice(allocator, source[cursor_byte..kept_e]);

                try out_edits.append(allocator, .{
                    .file_id = file_id,
                    .start_byte = lbrace_span.start_byte,
                    .end_byte = rbrace_span.end_byte,
                    .replacement_id = try interner.intern(spliced_buf.items),
                });
                return true;
            }

            if (std.mem.eql(u8, kept_slice, "self") and !dot_before_lbrace_tok.isNone()) {
                const dot_span = token_buffer.getTokenSpan(file_id, dot_before_lbrace_tok);
                if (!hasCommentInSourceRange(source, dot_span.start_byte, rbrace_span.end_byte)) {
                    try out_edits.append(allocator, .{
                        .file_id = file_id,
                        .start_byte = dot_span.start_byte,
                        .end_byte = rbrace_span.end_byte,
                        .replacement_id = try interner.intern(""),
                    });
                    return true;
                }
            } else if (!std.mem.eql(u8, kept_slice, "self")) {
                const clean_kept = if (!dot_before_lbrace_tok.isNone() and
                    kept_slice.len > 1 and kept_slice[0] == '.')
                    std.mem.trimStart(u8, kept_slice[1..], " \t")
                else
                    kept_slice;
                try out_edits.append(allocator, .{
                    .file_id = file_id,
                    .start_byte = lbrace_span.start_byte,
                    .end_byte = rbrace_span.end_byte,
                    .replacement_id = try interner.intern(clean_kept),
                });
                return true;
            }
        }
    }

    // `kept_count >= 2` (or nested group): prune dead child runs and recurse into partially-dead child groups:
    const empty_id = try interner.intern("");
    var idx: usize = 0;
    while (idx < children.items.len) {
        if (!children.items[idx].is_all_dead) {
            if (!isLeafUseTreeCst(cst_arena, children.items[idx].cst_id)) {
                const ok = try collectPrunedUseTreeEditsRecursive(
                    allocator,
                    interner,
                    file_id,
                    source,
                    token_buffer,
                    cst_arena,
                    children.items[idx].cst_id,
                    dead_leaf_cst_set,
                    out_edits,
                );
                if (!ok) return false;
            }
            idx += 1;
            continue;
        }
        var run_end = idx;
        while (run_end + 1 < children.items.len and children.items[run_end + 1].is_all_dead) : (run_end += 1) {}
        if (run_end + 1 < children.items.len) {
            const del_start = children.items[idx].span.start_byte;
            const del_end = children.items[run_end + 1].span.start_byte;
            if (hasCommentInSourceRange(source, del_start, del_end)) return false;
            try out_edits.append(allocator, .{
                .file_id = file_id,
                .start_byte = del_start,
                .end_byte = del_end,
                .replacement_id = empty_id,
            });
        } else if (idx > 0) {
            const del_start = children.items[idx - 1].span.end_byte;
            var del_end = children.items[run_end].span.end_byte;
            var scan_pos: usize = @min(@as(usize, del_end), source.len);
            const rbrace_start: usize = @min(@as(usize, rbrace_span.start_byte), source.len);
            while (scan_pos < rbrace_start and (source[scan_pos] == ' ' or source[scan_pos] == '\t')) : (scan_pos += 1) {}
            if (scan_pos < rbrace_start and source[scan_pos] == ',') {
                del_end = @intCast(scan_pos + 1);
            }
            if (hasCommentInSourceRange(source, del_start, del_end)) return false;
            try out_edits.append(allocator, .{
                .file_id = file_id,
                .start_byte = del_start,
                .end_byte = del_end,
                .replacement_id = empty_id,
            });
        }
        idx = run_end + 1;
    }
    return true;
}

/// Returns `true` when `tree_cst` has zero nested `.use_tree` children.
fn isLeafUseTreeCst(cst_arena: *const LosslessCstArena, tree_cst: CstNodeIndex) bool {
    if (tree_cst.isNone() or tree_cst.asInt() >= cst_arena.countNodes()) return true;
    const start_idx: usize = tree_cst.asInt();
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, cst_arena.getNode(tree_cst).subtree_size), 1),
        cst_arena.countNodes(),
    );
    var cur = start_idx + 1;
    while (cur < end_idx) {
        const sub = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cur)));
        if (isUseSymbolTreeKind(sub.kind)) return false;
        cur += 1;
    }
    return true;
}

/// Returns `true` when every leaf `.use_symbol_tree` / `.use_tree` inside `tree_cst` is present in `dead_leaf_cst_set`.
fn areAllLeavesDeadInUseTree(
    cst_arena: *const LosslessCstArena,
    tree_cst: CstNodeIndex,
    dead_leaf_cst_set: *const std.AutoHashMapUnmanaged(u32, void),
) bool {
    if (isLeafUseTreeCst(cst_arena, tree_cst)) {
        return dead_leaf_cst_set.contains(tree_cst.asInt());
    }
    const start_idx: usize = tree_cst.asInt();
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, cst_arena.getNode(tree_cst).subtree_size), 1),
        cst_arena.countNodes(),
    );
    var saw_child = false;
    var cur = start_idx + 1;
    while (cur < end_idx) {
        const sub_id = CstNodeIndex.fromInt(@intCast(cur));
        const sub = cst_arena.getNode(sub_id);
        if (isUseSymbolTreeKind(sub.kind) or sub.kind == .use_module_spec) {
            saw_child = true;
            if (!areAllLeavesDeadInUseTree(cst_arena, sub_id, dead_leaf_cst_set)) return false;
            cur += @max(@as(usize, sub.subtree_size), 1);
            continue;
        }
        cur += 1;
    }
    return saw_child;
}

/// Live syntactic `.use_tree` leaf descriptor extracted for Early-Cutoff CST/span rebasing.
const LiveSyntacticUseLeaf = struct {
    use_item_cst: CstNodeIndex,
    leaf_tree_cst: CstNodeIndex,
    report_span: Span,
    decl_span: Span,
    bound_lexeme: []const u8,
    is_glob: bool = false,
    is_underscore: bool = false,
};

/// Recursively collects live leaf `.use_tree` descriptors inside `tree_cst` for Early-Cutoff rebasing.
fn collectLiveUseTreeLeavesInCst(
    allocator: std.mem.Allocator,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    use_item_cst: CstNodeIndex,
    parent_mod_tok: TokenIndex,
    is_root_tree: bool,
    tree_cst: CstNodeIndex,
    out_leaves: *std.ArrayListUnmanaged(LiveSyntacticUseLeaf),
) !void {
    if (tree_cst.isNone() or tree_cst.asInt() >= cst_arena.countNodes()) return;
    if (is_root_tree) {
        if (parser.extractInlineUseDeclView(source, file_id, token_buffer, cst_arena, use_item_cst, .none)) |inline_view| {
            try out_leaves.append(allocator, .{
                .use_item_cst = use_item_cst,
                .leaf_tree_cst = tree_cst,
                .report_span = inline_view.alias_span,
                .decl_span = inline_view.alias_span,
                .bound_lexeme = inline_view.alias_slice,
            });
            return;
        }
    }

    const start_idx: usize = tree_cst.asInt();
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, cst_arena.getNode(tree_cst).subtree_size), 1),
        cst_arena.countNodes(),
    );
    const tok_count = token_buffer.countTokens();

    var segments: [32]TokenIndex = undefined;
    var seg_count: usize = 0;
    var is_glob = false;
    var has_seen_as = false;
    var alias_tok: TokenIndex = .none;
    var has_nested = false;

    var cur = start_idx + 1;
    while (cur < end_idx) {
        const sub_id = CstNodeIndex.fromInt(@intCast(cur));
        const sub = cst_arena.getNode(sub_id);
        if (isUseSymbolTreeKind(sub.kind) or sub.kind == .use_module_spec) {
            has_nested = true;
            const next_parent_tok = if (seg_count > 0) segments[seg_count - 1] else parent_mod_tok;
            try collectLiveUseTreeLeavesInCst(
                allocator,
                file_id,
                source,
                token_buffer,
                cst_arena,
                use_item_cst,
                next_parent_tok,
                false,
                sub_id,
                out_leaves,
            );
            cur += @max(@as(usize, sub.subtree_size), 1);
            continue;
        }
        if (sub.subtree_size <= 1 and !sub.flags.is_missing_or_injected and
            !sub.token.isNone() and sub.token.asInt() < tok_count)
        {
            const tk = token_buffer.getToken(sub.token).kind;
            if (tk == .star) {
                is_glob = true;
            } else if (tk == .kw_as) {
                has_seen_as = true;
            } else if (has_seen_as and (isIdentifierToken(tk) or tk == .underscore)) {
                alias_tok = sub.token;
            } else if (!has_seen_as and (isIdentifierToken(tk) or tk == .kw_self_val)) {
                if (seg_count < segments.len) {
                    segments[seg_count] = sub.token;
                    seg_count += 1;
                }
            }
        }
        cur += 1;
    }

    if (has_nested) return;
    const tree_span = computeCstSubtreeTokenSpan(file_id, token_buffer, cst_arena, tree_cst);
    if (is_glob) {
        try out_leaves.append(allocator, .{
            .use_item_cst = use_item_cst,
            .leaf_tree_cst = tree_cst,
            .report_span = tree_span,
            .decl_span = tree_span,
            .bound_lexeme = "",
            .is_glob = true,
        });
        return;
    }
    if (seg_count == 0) return;
    const final_tok = segments[seg_count - 1];
    const final_lex = extractTokenSlice(source, token_buffer, final_tok);
    if (seg_count == 1 and std.mem.eql(u8, final_lex, "self") and !is_root_tree) {
        const bind_tok = if (!alias_tok.isNone()) alias_tok else parent_mod_tok;
        if (bind_tok.isNone()) return;
        const bind_lex = extractTokenSlice(source, token_buffer, bind_tok);
        const decl_tok = if (!alias_tok.isNone()) alias_tok else final_tok;
        const d_span = token_buffer.getTokenSpan(file_id, decl_tok);
        const is_us = std.mem.eql(u8, bind_lex, "_");
        try out_leaves.append(allocator, .{
            .use_item_cst = use_item_cst,
            .leaf_tree_cst = tree_cst,
            .report_span = if (is_us) d_span else tree_span,
            .decl_span = d_span,
            .bound_lexeme = bind_lex,
            .is_underscore = is_us,
        });
        return;
    }
    const bind_tok = if (!alias_tok.isNone()) alias_tok else final_tok;
    const bind_lex = extractTokenSlice(source, token_buffer, bind_tok);
    const d_span = token_buffer.getTokenSpan(file_id, bind_tok);
    try out_leaves.append(allocator, .{
        .use_item_cst = use_item_cst,
        .leaf_tree_cst = tree_cst,
        .report_span = tree_span,
        .decl_span = d_span,
        .bound_lexeme = bind_lex,
        .is_underscore = std.mem.eql(u8, bind_lex, "_"),
    });
}

/// Rebases `use_leaf_records` (and imported alias `cst_node`/`decl_span`) onto the live CST after Early Cutoff.
pub fn refreshFileUseLeafRecordsLiveCst(
    allocator: std.mem.Allocator,
    sym_table: *SymbolTable,
    interner: *const StringInterner,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
) !void {
    var has_any_for_file = false;
    for (sym_table.use_leaf_records.items) |rec| {
        if (rec.file_id == file_id) {
            has_any_for_file = true;
            break;
        }
    }
    if (!has_any_for_file) return;

    var live_leaves: std.ArrayListUnmanaged(LiveSyntacticUseLeaf) = .empty;
    defer live_leaves.deinit(allocator);

    const cst_total = cst_arena.countNodes();
    var cst_cur: usize = 0;
    while (cst_cur < cst_total) {
        const cid = CstNodeIndex.fromInt(@intCast(cst_cur));
        const crec = cst_arena.getNode(cid);
        if (crec.kind == .block or crec.kind == .fn_expr_body) {
            cst_cur += @max(@as(usize, crec.subtree_size), 1);
            continue;
        }
        if (crec.kind == .use_item) {
            const u_end = @min(cst_cur + @max(@as(usize, crec.subtree_size), 1), cst_total);
            if (extractHeaderUseSpecView(source, file_id, token_buffer, cst_arena, cid)) |hdr_view| {
                if (!hdr_view.is_legacy_use_tree and hdr_view.visibility == .private) {
                    const has_explicit_alias = !hdr_view.mod_alias_token.isNone();
                    const should_bind_default = hdr_view.bindsDefaultModule();
                    if (has_explicit_alias or should_bind_default) {
                        const segs = hdr_view.asSegmentTokens();
                        const bind_tok: TokenIndex = if (has_explicit_alias)
                            hdr_view.mod_alias_token
                        else if (segs.len > 0)
                            segs[segs.len - 1]
                        else
                            .none;
                        if (!bind_tok.isNone() and
                            !(should_bind_default and hdr_view.hasDualAmp() and
                                token_buffer.getToken(bind_tok).kind == .kw_async))
                        {
                            const bind_lex = extractTokenSlice(source, token_buffer, bind_tok);
                            if (bind_lex.len > 0 and
                                !(should_bind_default and std.mem.eql(u8, bind_lex, "pkg")))
                            {
                                const bind_sp = token_buffer.getTokenSpan(file_id, bind_tok);
                                const rep_sp = if (!hdr_view.symbol_tree_cst.isNone())
                                    bind_sp
                                else
                                    hdr_view.spec_span;
                                try live_leaves.append(allocator, .{
                                    .use_item_cst = cid,
                                    .leaf_tree_cst = hdr_view.module_spec_cst,
                                    .report_span = rep_sp,
                                    .decl_span = bind_sp,
                                    .bound_lexeme = bind_lex,
                                    .is_underscore = std.mem.eql(u8, bind_lex, "_"),
                                });
                            }
                        }
                    }
                    if (!hdr_view.symbol_tree_cst.isNone()) {
                        try collectLiveUseTreeLeavesInCst(
                            allocator,
                            file_id,
                            source,
                            token_buffer,
                            cst_arena,
                            cid,
                            .none,
                            false,
                            hdr_view.symbol_tree_cst,
                            &live_leaves,
                        );
                    }
                    cst_cur = u_end;
                    continue;
                }
            }
            var is_pub_use = false;
            var root_tree: CstNodeIndex = .none;
            var u_i = cst_cur + 1;
            while (u_i < u_end) : (u_i += 1) {
                const sub = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(u_i)));
                if (sub.kind == .attribute) {
                    if (sub.subtree_size > 1) u_i += @as(usize, sub.subtree_size) - 1;
                    continue;
                }
                if (isUseSymbolTreeKind(sub.kind) or sub.kind == .use_module_spec) {
                    root_tree = CstNodeIndex.fromInt(@intCast(u_i));
                    break;
                }
                if (sub.subtree_size <= 1 and !sub.token.isNone() and sub.token.asInt() < token_buffer.countTokens()) {
                    if (token_buffer.getToken(sub.token).kind == .kw_pub) is_pub_use = true;
                }
            }
            if (!is_pub_use and !root_tree.isNone()) {
                try collectLiveUseTreeLeavesInCst(
                    allocator,
                    file_id,
                    source,
                    token_buffer,
                    cst_arena,
                    cid,
                    .none,
                    true,
                    root_tree,
                    &live_leaves,
                );
            }
            cst_cur = u_end;
            continue;
        }
        cst_cur += 1;
    }

    var live_cursor: usize = 0;
    for (sym_table.use_leaf_records.items) |*rec_ptr| {
        if (rec_ptr.file_id != file_id) continue;
        const expected_name: []const u8 = if (!rec_ptr.bound_name.isNone())
            interner.get(rec_ptr.bound_name)
        else
            "";
        var search = live_cursor;
        while (search < live_leaves.items.len) : (search += 1) {
            const cand = live_leaves.items[search];
            if (cand.is_glob != rec_ptr.is_glob) continue;
            if (cand.is_underscore != rec_ptr.is_exempt_underscore) continue;
            if (!rec_ptr.is_glob and !rec_ptr.is_exempt_underscore and
                !std.mem.eql(u8, cand.bound_lexeme, expected_name))
            {
                continue;
            }
            const old_leaf_cst = rec_ptr.leaf_tree_cst;
            rec_ptr.use_item_cst = cand.use_item_cst;
            rec_ptr.leaf_tree_cst = cand.leaf_tree_cst;
            rec_ptr.report_span = cand.report_span;
            if (rec_ptr.is_glob) {
                for (sym_table.getScopeMembers(rec_ptr.scope_id)) |s_idx| {
                    const s_rec = sym_table.getSymbol(s_idx);
                    if (s_rec.kind == .use_alias_sym and s_rec.flags.is_glob_use_alias and
                        s_rec.cst_node == old_leaf_cst)
                    {
                        sym_table.getSymbolMut(s_idx).cst_node = cand.leaf_tree_cst;
                    }
                }
            } else if (!rec_ptr.alias_sym.isNone() and rec_ptr.alias_sym.asInt() < sym_table.countSymbols()) {
                const alias_mut = sym_table.getSymbolMut(rec_ptr.alias_sym);
                alias_mut.cst_node = cand.use_item_cst;
                alias_mut.decl_span = cand.decl_span;
            }
            live_cursor = search + 1;
            break;
        }
    }
}

/// Converts a `PascalCase` (or `snake_case`) attribute stem into its `@snake_case` identifier slice.
fn convertPascalToSnakeAttrName(stem: []const u8, out_buf: *[256]u8) ?[]const u8 {
    if (stem.len == 0 or stem.len > 124) return null;
    var out_len: usize = 0;
    for (stem, 0..) |byte_val, idx| {
        if (byte_val >= 'A' and byte_val <= 'Z') {
            if (idx > 0 and out_len > 0 and out_buf[out_len - 1] != '_') {
                if (out_len + 2 > out_buf.len) return null;
                out_buf[out_len] = '_';
                out_len += 1;
            } else if (out_len + 1 > out_buf.len) {
                return null;
            }
            out_buf[out_len] = byte_val + 32;
            out_len += 1;
        } else {
            if (out_len + 1 > out_buf.len) return null;
            out_buf[out_len] = byte_val;
            out_len += 1;
        }
    }
    return if (out_len > 0) out_buf[0..out_len] else null;
}

/// Pre-interns both unstripped (`MyAttr` -> `my_attr`) and `Attr`-stripped (`MyAttr` -> `my`) `@snake_case` spellings.
fn internAttributeSchemaSnakeCandidates(interner: *StringInterner, schema_name: []const u8) !void {
    if (schema_name.len == 0 or schema_name.len > 124) return;
    var snake_buf: [256]u8 = undefined;
    if (convertPascalToSnakeAttrName(schema_name, &snake_buf)) |full_snake| {
        _ = try interner.intern(full_snake);
    }
    if (schema_name.len > 4 and std.mem.endsWith(u8, schema_name, "Attr")) {
        if (convertPascalToSnakeAttrName(schema_name[0 .. schema_name.len - 4], &snake_buf)) |stripped_snake| {
            _ = try interner.intern(stripped_snake);
        }
    }
}

/// Returns `true` if `ident_set` contains `schema_name` or its unstripped / `Attr`-stripped `@snake_case` attribute names.
fn isAttributeSchemaNameInIdentSet(
    interner: *const StringInterner,
    schema_name: []const u8,
    ident_set: *const std.AutoHashMapUnmanaged(SymbolId, void),
) bool {
    if (schema_name.len == 0 or schema_name.len > 124) return false;
    if (interner.lookup(schema_name)) |exact_id| {
        if (ident_set.contains(exact_id)) return true;
    }
    var snake_buf: [256]u8 = undefined;
    if (convertPascalToSnakeAttrName(schema_name, &snake_buf)) |full_snake| {
        if (interner.lookup(full_snake)) |full_id| {
            if (ident_set.contains(full_id)) return true;
        }
    }
    if (schema_name.len > 4 and std.mem.endsWith(u8, schema_name, "Attr")) {
        if (convertPascalToSnakeAttrName(schema_name[0 .. schema_name.len - 4], &snake_buf)) |stripped_snake| {
            if (interner.lookup(stripped_snake)) |stripped_id| {
                if (ident_set.contains(stripped_id)) return true;
            }
        }
    }
    return false;
}

/// Returns `true` if `raw_sym_idx` resolves to an `@attribute_schema` struct whose `@snake_case` attribute is in `ident_set`.
fn isAttributeSchemaInIdentSet(
    sym_table: *const SymbolTable,
    interner: *const StringInterner,
    raw_sym_idx: SymbolIndex,
    bound_name: SymbolId,
    ident_set: *const std.AutoHashMapUnmanaged(SymbolId, void),
) bool {
    if (raw_sym_idx.isNone() or ident_set.count() == 0) return false;
    const unwrapped_idx = sym_table.unwrapAliasSymbolIdx(raw_sym_idx);
    const target_idx = if (!unwrapped_idx.isNone()) unwrapped_idx else raw_sym_idx;
    if (target_idx.isNone() or target_idx.asInt() >= sym_table.countSymbols()) return false;
    const target_sym = sym_table.getSymbol(target_idx).*;
    if (!target_sym.flags.is_attribute_schema) return false;

    if (!bound_name.isNone() and isAttributeSchemaNameInIdentSet(interner, interner.get(bound_name), ident_set)) {
        return true;
    }
    return isAttributeSchemaNameInIdentSet(interner, target_sym.name_text, ident_set);
}

/// Returns `true` if `ident_set` contains `trait_sym`'s name or any method `.fn_sym` declared inside `trait_sym.target_scope`.
fn isTraitOrMethodInIdentSet(
    sym_table: *const SymbolTable,
    raw_sym_idx: SymbolIndex,
    ident_set: *const std.AutoHashMapUnmanaged(SymbolId, void),
) bool {
    if (raw_sym_idx.isNone() or ident_set.count() == 0) return false;
    const unwrapped_idx = sym_table.unwrapAliasSymbolIdx(raw_sym_idx);
    const target_idx = if (!unwrapped_idx.isNone()) unwrapped_idx else raw_sym_idx;
    if (target_idx.isNone() or target_idx.asInt() >= sym_table.countSymbols()) return false;
    const target_sym = sym_table.getSymbol(target_idx).*;
    if (target_sym.kind != .trait_sym or target_sym.target_scope.isNone()) return false;
    for (sym_table.getScopeMembers(target_sym.target_scope)) |mem_idx| {
        const mem_sym = sym_table.getSymbol(mem_idx).*;
        if (mem_sym.kind == .fn_sym and ident_set.contains(mem_sym.name)) return true;
    }
    return false;
}

/// Emits `W0404` (`unused-import`, `Auto`) with surgical `UseTree` specifier pruning for `file_id`.
pub fn emitFileUnusedImportWarnings(
    sym_table: *const SymbolTable,
    interner: *StringInterner,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    inactive_cfg_idents: *const std.AutoHashMapUnmanaged(SymbolId, void),
    skipped_test_idents: ?*const std.AutoHashMapUnmanaged(SymbolId, void),
    sup_table: *const lint_filter.SuppressionTable,
    tracker: *lint_filter.FulfillmentTracker,
    eff_rules: lint_filter.EffectiveFileRules,
    proj_sink: *DiagnosticSink,
) !void {
    if (!eff_rules.isEnabled(.unused_import)) return;
    const arena_alloc = proj_sink.arena.asAllocator();

    var surviving_indices: std.ArrayListUnmanaged(usize) = .empty;
    var dead_leaf_cst_set: std.AutoHashMapUnmanaged(u32, void) = .empty;
    var resolved_count_by_item: std.AutoHashMapUnmanaged(u32, usize) = .empty;

    for (sym_table.use_leaf_records.items, 0..) |rec, rec_idx| {
        if (rec.file_id != file_id) continue;
        const cnt_gop = try resolved_count_by_item.getOrPut(arena_alloc, rec.use_item_cst.asInt());
        if (!cnt_gop.found_existing) cnt_gop.value_ptr.* = 0;
        cnt_gop.value_ptr.* += 1;

        var is_used = rec.is_exempt_underscore;
        if (!is_used and rec.is_glob) {
            for (sym_table.getScopeMembers(rec.scope_id)) |s_idx| {
                const s_rec = sym_table.getSymbol(s_idx);
                if (s_rec.kind == .use_alias_sym and s_rec.flags.is_glob_use_alias and
                    s_rec.cst_node == rec.leaf_tree_cst and s_rec.flags.is_used)
                {
                    is_used = true;
                    break;
                }
            }
            if (!is_used and !rec.glob_target_scope.isNone()) {
                for (sym_table.getScopeMembers(rec.glob_target_scope)) |m_idx| {
                    const m_name = sym_table.getSymbol(m_idx).name;
                    if (inactive_cfg_idents.contains(m_name) or
                        isTraitOrMethodInIdentSet(sym_table, m_idx, inactive_cfg_idents) or
                        isAttributeSchemaInIdentSet(sym_table, interner, m_idx, m_name, inactive_cfg_idents))
                    {
                        is_used = true;
                        break;
                    }
                    if (skipped_test_idents) |skip_set| {
                        if (skip_set.contains(m_name) or
                            isTraitOrMethodInIdentSet(sym_table, m_idx, skip_set) or
                            isAttributeSchemaInIdentSet(sym_table, interner, m_idx, m_name, skip_set))
                        {
                            is_used = true;
                            break;
                        }
                    }
                }
            }
        } else if (!is_used and !rec.alias_sym.isNone()) {
            is_used = sym_table.getSymbol(rec.alias_sym).flags.is_used;
            if (!is_used and !rec.bound_name.isNone()) {
                if (inactive_cfg_idents.contains(rec.bound_name)) {
                    is_used = true;
                } else if (skipped_test_idents) |skip_set| {
                    if (skip_set.contains(rec.bound_name)) is_used = true;
                }
            }
            if (!is_used and !rec.target_sym.isNone()) {
                if (isTraitOrMethodInIdentSet(sym_table, rec.target_sym, inactive_cfg_idents) or
                    isAttributeSchemaInIdentSet(sym_table, interner, rec.target_sym, rec.bound_name, inactive_cfg_idents))
                {
                    is_used = true;
                } else if (skipped_test_idents) |skip_set| {
                    if (isTraitOrMethodInIdentSet(sym_table, rec.target_sym, skip_set) or
                        isAttributeSchemaInIdentSet(sym_table, interner, rec.target_sym, rec.bound_name, skip_set))
                    {
                        is_used = true;
                    }
                }
            }
        }
        if (is_used) continue;

        const leaf_cand = lint_filter.RawLintCandidate{
            .rule_id = .unused_import,
            .fix_kind = 1,
            .start_byte = rec.report_span.start_byte,
            .end_byte = rec.report_span.end_byte,
            .node_or_tok = rec.leaf_tree_cst.asInt(),
        };
        if (lint_filter.isCandidateSuppressed(sup_table, tracker, leaf_cand)) continue;
        try surviving_indices.append(arena_alloc, rec_idx);
        try dead_leaf_cst_set.put(arena_alloc, rec.leaf_tree_cst.asInt(), {});
    }

    if (surviving_indices.items.len == 0) return;

    var processed_use_items: std.AutoHashMapUnmanaged(u32, void) = .empty;

    for (surviving_indices.items) |surv_idx| {
        const rec = sym_table.use_leaf_records.items[surv_idx];
        const use_key = rec.use_item_cst.asInt();
        const is_first_for_item = !processed_use_items.contains(use_key);
        if (is_first_for_item) {
            try processed_use_items.put(arena_alloc, use_key, {});
        }

        var fixes_slice: []const SuggestedFix = &.{};
        if (is_first_for_item and !rec.use_item_cst.isNone() and rec.use_item_cst.asInt() < cst_arena.countNodes()) {
            var root_tree_cst: CstNodeIndex = .none;
            var mod_spec_cst: CstNodeIndex = .none;
            var mod_spec_end_byte: u32 = 0;
            var keep_mod_end_byte: u32 = 0;
            var dot_before_sym_tree_tok: TokenIndex = .none;
            var has_dual_amp = false;
            var has_mod_alias = false;
            var binds_default_mod = false;

            if (extractHeaderUseSpecView(source, file_id, token_buffer, cst_arena, rec.use_item_cst)) |hdr_view| {
                if (!hdr_view.is_legacy_use_tree) {
                    mod_spec_cst = hdr_view.module_spec_cst;
                    root_tree_cst = hdr_view.symbol_tree_cst;
                    mod_spec_end_byte = hdr_view.spec_span.end_byte;
                    dot_before_sym_tree_tok = hdr_view.dot_token;
                    has_dual_amp = hdr_view.hasDualAmp();
                    has_mod_alias = !hdr_view.mod_alias_token.isNone();
                    keep_mod_end_byte = if (has_mod_alias)
                        token_buffer.getTokenSpan(file_id, hdr_view.mod_alias_token).end_byte
                    else
                        hdr_view.spec_span.end_byte;
                    if (hdr_view.bindsDefaultModule()) {
                        const segs = hdr_view.asSegmentTokens();
                        if (segs.len > 0) {
                            const last_tok = segs[segs.len - 1];
                            const last_lex = extractTokenSlice(source, token_buffer, last_tok);
                            binds_default_mod = last_lex.len > 0 and
                                !std.mem.eql(u8, last_lex, "pkg") and
                                !(has_dual_amp and token_buffer.getToken(last_tok).kind == .kw_async);
                        }
                    }
                } else {
                    root_tree_cst = hdr_view.symbol_tree_cst;
                }
            } else {
                const u_start: usize = rec.use_item_cst.asInt();
                const u_end: usize = @min(
                    u_start + @max(@as(usize, cst_arena.getNode(rec.use_item_cst).subtree_size), 1),
                    cst_arena.countNodes(),
                );
                var u_cur = u_start + 1;
                while (u_cur < u_end) : (u_cur += 1) {
                    const sub_id = CstNodeIndex.fromInt(@intCast(u_cur));
                    const sub = cst_arena.getNode(sub_id);
                    if (isUseSymbolTreeKind(sub.kind)) {
                        root_tree_cst = sub_id;
                        break;
                    }
                }
            }

            const sym_leaves: usize = if (!root_tree_cst.isNone())
                countSyntacticUseTreeLeaves(cst_arena, root_tree_cst)
            else
                0;
            const mod_leaves: usize = if (!mod_spec_cst.isNone() and (has_mod_alias or binds_default_mod)) 1 else 0;
            const total_syntactic = sym_leaves + mod_leaves;
            const resolved_in_item = resolved_count_by_item.get(use_key) orelse 0;
            var dead_in_item: usize = 0;
            var is_mod_leaf_dead = false;
            for (surviving_indices.items) |other_surv| {
                const other_rec = sym_table.use_leaf_records.items[other_surv];
                if (other_rec.use_item_cst == rec.use_item_cst) {
                    dead_in_item += 1;
                    if (!mod_spec_cst.isNone() and other_rec.leaf_tree_cst == mod_spec_cst) {
                        is_mod_leaf_dead = true;
                    }
                }
            }

            if (total_syntactic > 0 and resolved_in_item == total_syntactic and dead_in_item == total_syntactic) {
                const u_span = computeCstSubtreeTokenSpan(file_id, token_buffer, cst_arena, rec.use_item_cst);
                if (u_span.end_byte > u_span.start_byte and
                    !hasCommentInSourceRange(source, u_span.start_byte, u_span.end_byte))
                {
                    const rem = computeFullLineItemRemovalBounds(source, u_span.start_byte, u_span.end_byte);
                    const edits = try arena_alloc.alloc(TextEdit, 1);
                    edits[0] = .{
                        .file_id = file_id,
                        .start_byte = rem.start,
                        .end_byte = rem.end,
                        .replacement_id = try interner.intern(""),
                    };
                    const fix_arr = try arena_alloc.alloc(SuggestedFix, 1);
                    fix_arr[0] = .{
                        .message = "remove unused `use` import",
                        .applicability = .machine_applicable,
                        .priority = .syntax_canonicalization,
                        .edits = edits,
                    };
                    fixes_slice = fix_arr;
                }
            } else if (total_syntactic > 0 and resolved_in_item == total_syntactic and !root_tree_cst.isNone()) {
                var pruned_edits: std.ArrayListUnmanaged(TextEdit) = .empty;
                var ok = true;
                if (is_mod_leaf_dead and !mod_spec_cst.isNone()) {
                    const mod_del_end: u32 = if (!dot_before_sym_tree_tok.isNone())
                        token_buffer.getTokenSpan(file_id, dot_before_sym_tree_tok).start_byte
                    else if (has_mod_alias and !has_dual_amp)
                        keep_mod_end_byte
                    else
                        0;
                    if (mod_del_end > mod_spec_end_byte and
                        !hasCommentInSourceRange(source, mod_spec_end_byte, mod_del_end))
                    {
                        try pruned_edits.append(arena_alloc, .{
                            .file_id = file_id,
                            .start_byte = mod_spec_end_byte,
                            .end_byte = mod_del_end,
                            .replacement_id = try interner.intern(""),
                        });
                    } else {
                        ok = false;
                    }
                }
                const dead_sym_leaves = dead_in_item - @intFromBool(is_mod_leaf_dead);
                if (ok and dead_sym_leaves > 0) {
                    if (dead_sym_leaves == sym_leaves and !is_mod_leaf_dead and !mod_spec_cst.isNone()) {
                        const tree_end = computeCstSubtreeTokenSpan(file_id, token_buffer, cst_arena, root_tree_cst).end_byte;
                        if (tree_end > keep_mod_end_byte and
                            !hasCommentInSourceRange(source, keep_mod_end_byte, tree_end))
                        {
                            try pruned_edits.append(arena_alloc, .{
                                .file_id = file_id,
                                .start_byte = keep_mod_end_byte,
                                .end_byte = tree_end,
                                .replacement_id = try interner.intern(""),
                            });
                        } else {
                            ok = false;
                        }
                    } else {
                        ok = try collectPrunedUseTreeEditsRecursive(
                            arena_alloc,
                            interner,
                            file_id,
                            source,
                            token_buffer,
                            cst_arena,
                            root_tree_cst,
                            &dead_leaf_cst_set,
                            &pruned_edits,
                        );
                    }
                }
                if (ok and pruned_edits.items.len > 0) {
                    const fix_arr = try arena_alloc.alloc(SuggestedFix, 1);
                    fix_arr[0] = .{
                        .message = "remove unused `use` specifier",
                        .applicability = .machine_applicable,
                        .priority = .syntax_canonicalization,
                        .edits = pruned_edits.items,
                    };
                    fixes_slice = fix_arr;
                }
            }
        }

        const spec_s: usize = @min(@as(usize, rec.report_span.start_byte), source.len);
        const spec_e: usize = @min(@max(@as(usize, rec.report_span.end_byte), spec_s), source.len);
        const spec_text = source[spec_s..spec_e];
        const labels = try arena_alloc.alloc(LabeledSpan, 1);
        labels[0] = .{
            .span = rec.report_span,
            .label = "imported symbol is never referenced in this scope",
            .style = .primary,
        };
        try proj_sink.emit(.{
            .code = .w0404_unused_import,
            .severity = .warning,
            .primary_span = rec.report_span,
            .message = try std.fmt.allocPrint(arena_alloc, "unused import `{s}`", .{spec_text}),
            .labels = labels,
            .suggestions = fixes_slice,
        });
    }
}

/// Raises `req_vis_map[T]` to at least `min(T.visibility, min_vis)` for every nominal/trait/alias reachable from `ty` (`rustc #110923`).
fn clampTypeSignatureExposureVisibility(
    allocator: std.mem.Allocator,
    type_pool: *const type_system.InternPool,
    sym_table: *const SymbolTable,
    pkg_id: PackageId,
    ty: TypeId,
    min_vis: Visibility,
    req_vis_map: *std.AutoHashMapUnmanaged(u32, Visibility),
    depth: u32,
) anyerror!bool {
    if (ty.isError() or depth > 24 or min_vis == .private) return false;
    var did_change = false;

    if (sym_table.type_to_symbol.get(ty.toU32())) |mapped_sym| {
        if (try raiseSymbolReqVisibility(allocator, sym_table, pkg_id, mapped_sym, min_vis, req_vis_map)) {
            did_change = true;
        }
    }
    if (ty.toU32() < TypeId.first_dynamic.toU32() or ty.toU32() >= type_pool.nodes.len) return did_change;

    const node = type_pool.getNode(ty);
    switch (node.tag) {
        .tilde_approx,
        .refined_ty,
        .ref_ty,
        .mut_ref_ty,
        .raw_ptr_ty,
        .slice_ty,
        .soa_slice_ty,
        .array_ty,
        .soa_array_ty,
        .soa_vec_ty,
        .optional_ty,
        .dyn_trait_ty,
        .associated_ty,
        .future_ty,
        => {
            if (try clampTypeSignatureExposureVisibility(
                allocator,
                type_pool,
                sym_table,
                pkg_id,
                TypeId.fromInt(node.lhs),
                min_vis,
                req_vis_map,
                depth + 1,
            )) did_change = true;
        },
        .result_ty => {
            if (try clampTypeSignatureExposureVisibility(
                allocator,
                type_pool,
                sym_table,
                pkg_id,
                TypeId.fromInt(node.lhs),
                min_vis,
                req_vis_map,
                depth + 1,
            )) did_change = true;
            if (try clampTypeSignatureExposureVisibility(
                allocator,
                type_pool,
                sym_table,
                pkg_id,
                TypeId.fromInt(node.rhs),
                min_vis,
                req_vis_map,
                depth + 1,
            )) did_change = true;
        },
        .tuple_ty => {
            for (type_pool.getTupleElements(ty)) |raw_elem| {
                if (try clampTypeSignatureExposureVisibility(
                    allocator,
                    type_pool,
                    sym_table,
                    pkg_id,
                    TypeId.fromInt(raw_elem),
                    min_vis,
                    req_vis_map,
                    depth + 1,
                )) did_change = true;
            }
        },
        .struct_ty, .enum_ty, .union_ty, .bit_field_ty, .trait_ty => {
            const nom_sym = SymbolIndex.fromInt(node.rhs);
            if (try raiseSymbolReqVisibility(allocator, sym_table, pkg_id, nom_sym, min_vis, req_vis_map)) {
                did_change = true;
            }
            for (type_pool.getGenericTypeArgs(ty)) |raw_ga| {
                if (try clampTypeSignatureExposureVisibility(
                    allocator,
                    type_pool,
                    sym_table,
                    pkg_id,
                    TypeId.fromInt(raw_ga),
                    min_vis,
                    req_vis_map,
                    depth + 1,
                )) did_change = true;
            }
        },
        .type_param, .bind_once_group_var, .bind_many_any_var => {
            if (try clampTypeSignatureExposureVisibility(
                allocator,
                type_pool,
                sym_table,
                pkg_id,
                TypeId.fromInt(node.lhs),
                min_vis,
                req_vis_map,
                depth + 1,
            )) did_change = true;
        },
        .user_group => {
            if (type_pool.getUserGroupView(ty)) |ug_view| {
                for (ug_view.exact_members) |raw_m| {
                    if (try clampTypeSignatureExposureVisibility(
                        allocator,
                        type_pool,
                        sym_table,
                        pkg_id,
                        TypeId.fromInt(raw_m),
                        min_vis,
                        req_vis_map,
                        depth + 1,
                    )) did_change = true;
                }
                for (ug_view.tilde_members) |raw_tm| {
                    if (try clampTypeSignatureExposureVisibility(
                        allocator,
                        type_pool,
                        sym_table,
                        pkg_id,
                        TypeId.fromInt(raw_tm),
                        min_vis,
                        req_vis_map,
                        depth + 1,
                    )) did_change = true;
                }
            }
        },
        .fn_ty, .closure_ty => {
            if (type_pool.getFnSignatureView(ty)) |sig| {
                const arity = sig.paramCount();
                const ret_ty = sig.ret_ty;
                for (0..arity) |p_idx| {
                    if (try clampTypeSignatureExposureVisibility(
                        allocator,
                        type_pool,
                        sym_table,
                        pkg_id,
                        sig.getParamType(p_idx),
                        min_vis,
                        req_vis_map,
                        depth + 1,
                    )) did_change = true;
                }
                if (try clampTypeSignatureExposureVisibility(
                    allocator,
                    type_pool,
                    sym_table,
                    pkg_id,
                    ret_ty,
                    min_vis,
                    req_vis_map,
                    depth + 1,
                )) did_change = true;
            }
        },
        else => {},
    }
    return did_change;
}

/// Raises `req_vis_map[sym_idx]` in `pkg_id` to `@max(cur, @min(sym.visibility, floor_vis))`, returning `true` if raised.
fn raiseSymbolReqVisibility(
    allocator: std.mem.Allocator,
    sym_table: *const SymbolTable,
    pkg_id: PackageId,
    sym_idx: SymbolIndex,
    floor_vis: Visibility,
    req_vis_map: *std.AutoHashMapUnmanaged(u32, Visibility),
) !bool {
    if (sym_idx.isNone() or sym_idx.asInt() >= sym_table.symbols.items.len) return false;
    const sym = sym_table.getSymbol(sym_idx);
    if (sym.flags.is_builtin or sym.scope_id.isNone() or sym.scope_id.asInt() >= sym_table.scope_arena.countScopes()) {
        return false;
    }
    if (sym_table.scope_arena.getScope(sym.scope_id).pkg_id != pkg_id) return false;
    const clamped: Visibility = @fromBackingInt(@min(@backingInt(sym.visibility), @backingInt(floor_vis)));
    const gop = try req_vis_map.getOrPut(allocator, sym_idx.asInt());
    if (!gop.found_existing) {
        gop.value_ptr.* = clamped;
        return clamped != .private;
    }
    if (@backingInt(clamped) > @backingInt(gop.value_ptr.*)) {
        gop.value_ptr.* = clamped;
        return true;
    }
    return false;
}

/// Collects live package-level symbols inside `scope_id` (and child module / nominal scopes) into `out_syms`.
fn collectLivePackageScopesAndSymbols(
    allocator: std.mem.Allocator,
    sym_table: *const SymbolTable,
    mod_scope: ScopeId,
    seen_scopes: *std.AutoHashMapUnmanaged(u32, void),
    out_mod_scopes: *std.ArrayListUnmanaged(ScopeId),
    out_syms: *std.ArrayListUnmanaged(SymbolIndex),
    depth: u32,
) anyerror!void {
    if (mod_scope.isNone() or mod_scope.asInt() >= sym_table.scope_arena.countScopes() or depth > 32) return;
    const sc_gop = try seen_scopes.getOrPut(allocator, mod_scope.asInt());
    if (sc_gop.found_existing) return;
    if (sym_table.scope_arena.getScope(mod_scope).kind == .module_scope) {
        try out_mod_scopes.append(allocator, mod_scope);
    }

    for (sym_table.getScopeMembers(mod_scope)) |sym_idx| {
        if (!isSymbolActiveInScope(sym_table, sym_idx)) continue;
        const sym = sym_table.getSymbol(sym_idx).*;
        if (sym.flags.is_builtin) continue;
        try out_syms.append(allocator, sym_idx);
        if (sym.flags.is_imported) continue;

        switch (sym.kind) {
            .module_sym, .struct_sym, .enum_sym, .union_sym, .bit_field_sym, .trait_sym => {
                if (!sym.target_scope.isNone() and sym.target_scope.asInt() < sym_table.scope_arena.countScopes()) {
                    try collectLivePackageScopesAndSymbols(
                        allocator,
                        sym_table,
                        sym.target_scope,
                        seen_scopes,
                        out_mod_scopes,
                        out_syms,
                        depth + 1,
                    );
                }
            },
            else => {},
        }
    }
}

/// Finds the `.visibility_modifier` span and following token `start_byte` inside `item_cst`.
fn findVisibilityModifierEditBounds(
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    item_cst: CstNodeIndex,
) ?struct { vis_span: Span, next_tok_start: u32 } {
    if (item_cst.isNone() or item_cst.asInt() >= cst_arena.countNodes()) return null;
    const start_idx: usize = item_cst.asInt();
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, cst_arena.getNode(item_cst).subtree_size), 1),
        cst_arena.countNodes(),
    );
    var vis_span_opt: ?Span = null;
    var cursor = start_idx + 1;
    while (cursor < end_idx) {
        const sub_id = CstNodeIndex.fromInt(@intCast(cursor));
        const sub = cst_arena.getNode(sub_id);
        if (sub.kind == .attribute) {
            cursor += @max(@as(usize, sub.subtree_size), 1);
            continue;
        }
        if (vis_span_opt == null) {
            if (sub.kind == .visibility_modifier) {
                const v_sp = computeCstSubtreeTokenSpan(file_id, token_buffer, cst_arena, sub_id);
                if (v_sp.end_byte > v_sp.start_byte) {
                    vis_span_opt = v_sp;
                }
                cursor += @max(@as(usize, sub.subtree_size), 1);
                continue;
            }
            if (sub.kind == .block or sub.kind == .param_list or sub.kind == .struct_field or sub.kind == .enum_variant) {
                break;
            }
            cursor += 1;
            continue;
        }
        if (sub.subtree_size <= 1 and !sub.flags.is_missing_or_injected and
            !sub.token.isNone() and sub.token.asInt() < token_buffer.countTokens())
        {
            const tok_rec = token_buffer.getToken(sub.token);
            if (!tok_rec.flags.is_synthesized) {
                return .{
                    .vis_span = vis_span_opt.?,
                    .next_tok_start = tok_rec.byte_offset,
                };
            }
        }
        cursor += 1;
    }
    if (vis_span_opt) |v_sp| {
        return .{ .vis_span = v_sp, .next_tok_start = v_sp.end_byte };
    }
    return null;
}

/// Emits `W0406` (`unused-pkg-visibility`, `Auto`) for `file_id`, enforcing module ceilings and `rustc #110923`.
pub fn emitPackageUnusedVisibilityWarningsForFile(
    sym_table: *const SymbolTable,
    interner: *StringInterner,
    type_pool: *const type_system.InternPool,
    pkg_id: PackageId,
    pkg_files: []const FileId,
    target_file_id: FileId,
    target_source: []const u8,
    target_token_buffer: *const TokenBuffer,
    target_cst_arena: *const LosslessCstArena,
    pkg_inactive_cfg_idents: *const std.AutoHashMapUnmanaged(SymbolId, void),
    sink: *DiagnosticSink,
) !void {
    const arena_alloc = sink.arena.asAllocator();
    var seen_scopes: std.AutoHashMapUnmanaged(u32, void) = .empty;
    var mod_scopes: std.ArrayListUnmanaged(ScopeId) = .empty;
    var pkg_syms: std.ArrayListUnmanaged(SymbolIndex) = .empty;

    for (pkg_files) |fid| {
        if (sym_table.file_module_scopes.get(fid.asInt())) |f_mod| {
            try collectLivePackageScopesAndSymbols(
                arena_alloc,
                sym_table,
                f_mod,
                &seen_scopes,
                &mod_scopes,
                &pkg_syms,
                0,
            );
        }
    }
    if (pkg_syms.items.len == 0) return;

    // [1] Compute module reachability ceilings (`mod_ceiling[mod_scope]`):
    var child_mod_targets: std.AutoHashMapUnmanaged(u32, void) = .empty;
    for (pkg_syms.items) |sym_idx| {
        const sym = sym_table.getSymbol(sym_idx);
        if (sym.kind == .module_sym and !sym.flags.is_imported and !sym.target_scope.isNone()) {
            try child_mod_targets.put(arena_alloc, sym.target_scope.asInt(), {});
        }
    }

    var mod_ceiling: std.AutoHashMapUnmanaged(u32, Visibility) = .empty;
    for (mod_scopes.items) |m_sc| {
        const init_vis: Visibility = if (!child_mod_targets.contains(m_sc.asInt())) .public else .private;
        try mod_ceiling.put(arena_alloc, m_sc.asInt(), init_vis);
    }

    var pass_i: usize = 0;
    while (pass_i < 8) : (pass_i += 1) {
        var any_mod_changed = false;
        for (pkg_syms.items) |sym_idx| {
            const sym = sym_table.getSymbol(sym_idx);
            if (sym.kind != .module_sym or sym.flags.is_imported or sym.target_scope.isNone()) continue;
            const parent_mod = sym_table.scope_arena.getScope(sym.scope_id).enclosing_module;
            const parent_ceil = mod_ceiling.get(parent_mod.asInt()) orelse .public;
            const child_reach: Visibility = switch (sym.visibility) {
                .private => .pub_super,
                .pub_super => if (parent_ceil == .private)
                    .pub_super
                else
                    @fromBackingInt(@max(
                        @backingInt(Visibility.pub_super),
                        @min(@backingInt(parent_ceil), @backingInt(Visibility.pub_pkg)),
                    )),
                .pub_pkg => if (@backingInt(parent_ceil) >= @backingInt(Visibility.pub_pkg)) .pub_pkg else .pub_super,
                .public => parent_ceil,
            };
            const gop = try mod_ceiling.getOrPut(arena_alloc, sym.target_scope.asInt());
            if (!gop.found_existing or @backingInt(child_reach) > @backingInt(gop.value_ptr.*)) {
                gop.value_ptr.* = child_reach;
                any_mod_changed = true;
            }
        }
        if (!any_mod_changed) break;
    }

    // [2] Compute re-export floors (`pub use internal.Item;`):
    var reexport_floor: std.AutoHashMapUnmanaged(u32, Visibility) = .empty;
    for (pkg_syms.items) |sym_idx| {
        const sym = sym_table.getSymbol(sym_idx);
        if (sym.visibility == .private or !sym.flags.is_imported) continue;
        const ua_mod = sym_table.scope_arena.getScope(sym.scope_id).enclosing_module;
        const ua_ceil = mod_ceiling.get(ua_mod.asInt()) orelse .public;
        const eff_reexport: Visibility = @fromBackingInt(@min(@backingInt(sym.visibility), @backingInt(ua_ceil)));
        if (sym.kind == .use_alias_sym and !sym.target_symbol.isNone()) {
            const gop = try reexport_floor.getOrPut(arena_alloc, sym.target_symbol.asInt());
            if (!gop.found_existing or @backingInt(eff_reexport) > @backingInt(gop.value_ptr.*)) {
                gop.value_ptr.* = eff_reexport;
            }
        } else if (sym.kind == .module_sym and !sym.target_scope.isNone()) {
            const m_gop = try mod_ceiling.getOrPut(arena_alloc, sym.target_scope.asInt());
            if (!m_gop.found_existing or @backingInt(eff_reexport) > @backingInt(m_gop.value_ptr.*)) {
                m_gop.value_ptr.* = eff_reexport;
            }
        }
    }

    // [3] Compute initial required visibility per symbol before `rustc #110923` signature clamping:
    var req_vis_map: std.AutoHashMapUnmanaged(u32, Visibility) = .empty;
    for (pkg_syms.items) |sym_idx| {
        const sym = sym_table.getSymbol(sym_idx).*;
        if (sym.flags.is_imported) continue;
        const def_mod = sym_table.scope_arena.getScope(sym.scope_id).enclosing_module;
        var container_ceil = mod_ceiling.get(def_mod.asInt()) orelse .public;

        // If `sym` is a struct field or inherent `impl` member, clamp ceiling by its owner nominal's reachability:
        const sc_rec = sym_table.scope_arena.getScope(sym.scope_id);
        if (sc_rec.kind == .nominal_type_scope) {
            if (sym_table.resolveScopeOwnerSymbol(sym.scope_id)) |owner_idx| {
                const owner_sym = sym_table.getSymbol(owner_idx);
                const owner_reexp = reexport_floor.get(owner_idx.asInt()) orelse .private;
                const owner_eff_raw = @max(
                    @backingInt(owner_reexp),
                    @min(@backingInt(owner_sym.visibility), @backingInt(container_ceil)),
                );
                container_ceil = @fromBackingInt(owner_eff_raw);
            }
        }

        const reexp = reexport_floor.get(sym_idx.asInt()) orelse .private;
        const eff_reach: Visibility = @fromBackingInt(
            @max(@backingInt(reexp), @min(@backingInt(sym.visibility), @backingInt(container_ceil))),
        );

        var req: Visibility = reexp;
        if (eff_reach == .public and sym.visibility == .public) {
            req = .public;
        } else {
            const is_compiler_lowered_path_seam = pkg_id == .std_core and
                !sym_table.isCoreKernelFile(target_file_id) and
                sym.visibility == .pub_pkg and
                sym.kind == .fn_sym and
                (std.mem.eql(u8, sym.name_text, "join_path") or
                    std.mem.eql(u8, sym.name_text, "push_algebraic") or
                    std.mem.eql(u8, sym.name_text, "path_from_str"));
            if (sym.flags.has_pkg_wide_ref or is_compiler_lowered_path_seam) {
                req = @fromBackingInt(@max(@backingInt(req), @backingInt(Visibility.pub_pkg)));
            } else if (sym.flags.has_parent_mod_ref) {
                const def_fid = sym_table.scope_arena.getScope(def_mod).file_id;
                const def_stem = if (!def_fid.isNone()) sym_table.getFileModStem(def_fid) else "";
                const is_inline_def_mod = !def_fid.isNone() and !def_mod.isNone() and
                    (sym_table.file_module_scopes.get(def_fid.asInt()) orelse def_mod) != def_mod;
                const has_super_parent = is_inline_def_mod or (if (def_stem.len > 0)
                    (computeSuperPrefix(def_stem).len > 0)
                else
                    (!def_mod.isNone() and !sym_table.scope_arena.findImmediateParentModule(def_mod).isNone()));
                const parent_req: Visibility = if (has_super_parent) .pub_super else .pub_pkg;
                req = @fromBackingInt(@max(@backingInt(req), @backingInt(parent_req)));
            }
            req = @fromBackingInt(@min(@backingInt(req), @backingInt(eff_reach)));
            req = @fromBackingInt(@min(@backingInt(req), @backingInt(sym.visibility)));
        }
        try req_vis_map.put(arena_alloc, sym_idx.asInt(), req);
    }

    // [4] `rustc #110923` multi-pass public/pkg signature & trait-bound exposure fixpoint:
    var sig_pass: usize = 0;
    while (sig_pass < 6) : (sig_pass += 1) {
        var any_sig_raised = false;
        for (pkg_syms.items) |sym_idx| {
            const sym = sym_table.getSymbol(sym_idx).*;
            if (sym.flags.is_imported) continue;
            const item_vis = req_vis_map.get(sym_idx.asInt()) orelse sym.visibility;
            if (item_vis == .private) continue;

            if (!sym.type_id.isError()) {
                if (try clampTypeSignatureExposureVisibility(
                    arena_alloc,
                    type_pool,
                    sym_table,
                    pkg_id,
                    sym.type_id,
                    item_vis,
                    &req_vis_map,
                    0,
                )) any_sig_raised = true;
            }
            if ((sym.kind == .struct_sym or sym.kind == .enum_sym or sym.kind == .union_sym or
                sym.kind == .bit_field_sym or sym.kind == .trait_sym or sym.kind == .fn_sym) and
                !sym.target_scope.isNone())
            {
                for (sym_table.getScopeMembers(sym.target_scope)) |mem_idx| {
                    const mem = sym_table.getSymbol(mem_idx).*;
                    if (mem.kind == .type_param_sym or mem.kind == .enum_variant_sym) {
                        if (try clampTypeSignatureExposureVisibility(
                            arena_alloc,
                            type_pool,
                            sym_table,
                            pkg_id,
                            mem.type_id,
                            item_vis,
                            &req_vis_map,
                            0,
                        )) any_sig_raised = true;
                    } else if (mem.kind == .field_sym and mem.visibility != .private) {
                        const field_eff: Visibility = @fromBackingInt(@min(@backingInt(mem.visibility), @backingInt(item_vis)));
                        if (try clampTypeSignatureExposureVisibility(
                            arena_alloc,
                            type_pool,
                            sym_table,
                            pkg_id,
                            mem.type_id,
                            field_eff,
                            &req_vis_map,
                            0,
                        )) any_sig_raised = true;
                    }
                }
            }
        }
        var pair_it = sym_table.trait_impl_pairs.keyIterator();
        while (pair_it.next()) |pair_key_ptr| {
            const target_tid = TypeId.fromInt(@intCast(pair_key_ptr.* >> 32));
            const trait_idx = SymbolIndex.fromInt(@intCast(pair_key_ptr.* & 0xFFFF_FFFF));
            if (sym_table.type_to_symbol.get(target_tid.toU32())) |nom_idx| {
                const nom_req = req_vis_map.get(nom_idx.asInt()) orelse .private;
                const trait_req = req_vis_map.get(trait_idx.asInt()) orelse .private;
                if (nom_req != .private and trait_req != .private) {
                    const shared_floor: Visibility = @fromBackingInt(@min(@backingInt(nom_req), @backingInt(trait_req)));
                    if (try raiseSymbolReqVisibility(arena_alloc, sym_table, pkg_id, trait_idx, shared_floor, &req_vis_map)) {
                        any_sig_raised = true;
                    }
                }
            }
        }
        if (!any_sig_raised) break;
    }

    // [5] Emit `W0406` diagnostics + `Auto` narrowing edits for symbols declared in `target_file_id`:
    for (pkg_syms.items) |sym_idx| {
        const sym = sym_table.getSymbol(sym_idx).*;
        if (sym.decl_span.file_id != target_file_id or sym.flags.is_imported or sym.flags.is_builtin) continue;
        if (sym.visibility == .private) continue;

        const is_eligible_kind = switch (sym.kind) {
            .fn_sym,
            .const_sym,
            .struct_sym,
            .enum_sym,
            .union_sym,
            .bit_field_sym,
            .type_alias_sym,
            .type_group_sym,
            .trait_sym,
            .module_sym,
            .field_sym,
            => true,
            else => false,
        };
        if (!is_eligible_kind) continue;
        if (sym.flags.is_extern or sym.extra_flags.is_test or sym.extra_flags.is_bench or
            sym.sym_extra_flags.is_tuple_struct_ctor)
        {
            continue;
        }
        if (sym.contract_flags.is_export or sym.contract_flags.is_ifunc or
            sym.contract_flags.has_link_name or sym.contract_flags.has_link_section)
        {
            continue;
        }
        if (std.mem.eql(u8, sym.name_text, "main") or std.mem.startsWith(u8, sym.name_text, "_")) continue;
        if (sym_table.impl_method_trait.contains(sym_idx.asInt())) continue;
        const parent_sc = sym_table.scope_arena.getScope(sym.scope_id);
        if (parent_sc.kind == .trait_scope) continue;
        if (sym.kind == .field_sym) {
            if (sym_table.resolveScopeOwnerSymbol(sym.scope_id)) |owner_idx| {
                const owner_sym = sym_table.getSymbol(owner_idx);
                if (owner_sym.contract_flags.is_repr_c or owner_sym.flags.is_attribute_schema) continue;
            }
        }
        if (pkg_inactive_cfg_idents.contains(sym.name)) continue;
        if (sym.visibility == .pub_pkg and sym_table.isCoreKernelFile(target_file_id)) continue;
        if (hasUsedOrWasmExportAttrInCst(target_source, target_token_buffer, target_cst_arena, sym.cst_node)) continue;

        const req_vis = req_vis_map.get(sym_idx.asInt()) orelse sym.visibility;
        if (@backingInt(req_vis) >= @backingInt(sym.visibility)) continue;

        const vis_bounds = findVisibilityModifierEditBounds(
            target_file_id,
            target_token_buffer,
            target_cst_arena,
            sym.cst_node,
        ) orelse continue;

        const cur_vis_label: []const u8 = switch (sym.visibility) {
            .public => "pub",
            .pub_pkg => "pub(pkg)",
            .pub_super => "pub(super)",
            .private => "private",
        };
        const target_vis_desc: []const u8 = switch (req_vis) {
            .private => "module-private",
            .pub_super => "`pub(super)`",
            .pub_pkg => "`pub(pkg)`",
            .public => "`pub`",
        };

        var fixes_slice: []const SuggestedFix = &.{};
        if (!hasCommentInSourceRange(target_source, vis_bounds.vis_span.start_byte, vis_bounds.next_tok_start)) {
            const edit = try arena_alloc.alloc(TextEdit, 1);
            if (req_vis == .private) {
                edit[0] = .{
                    .file_id = target_file_id,
                    .start_byte = vis_bounds.vis_span.start_byte,
                    .end_byte = vis_bounds.next_tok_start,
                    .replacement_id = try interner.intern(""),
                };
            } else {
                const repl_kw: []const u8 = if (req_vis == .pub_super) "pub(super)" else "pub(pkg)";
                edit[0] = .{
                    .file_id = target_file_id,
                    .start_byte = vis_bounds.vis_span.start_byte,
                    .end_byte = vis_bounds.vis_span.end_byte,
                    .replacement_id = try interner.intern(repl_kw),
                };
            }
            const fix_arr = try arena_alloc.alloc(SuggestedFix, 1);
            fix_arr[0] = .{
                .message = try std.fmt.allocPrint(
                    arena_alloc,
                    "narrow `{s}` visibility to {s}",
                    .{ cur_vis_label, target_vis_desc },
                ),
                .applicability = .machine_applicable,
                .priority = .lint_idiom,
                .edits = edit,
            };
            fixes_slice = fix_arr;
        }

        const labels = try arena_alloc.alloc(LabeledSpan, 1);
        labels[0] = .{
            .span = vis_bounds.vis_span,
            .label = try std.fmt.allocPrint(
                arena_alloc,
                "`{s}` visibility is wider than intra-package usage requires; narrow to {s}",
                .{ cur_vis_label, target_vis_desc },
            ),
            .style = .primary,
        };
        try sink.emit(.{
            .code = .w0406_unused_pkg_visibility,
            .severity = .warning,
            .primary_span = vis_bounds.vis_span,
            .message = try std.fmt.allocPrint(
                arena_alloc,
                "`{s}` item `{s}` is never referenced outside {s} scope",
                .{ cur_vis_label, sym.name_text, target_vis_desc },
            ),
            .labels = labels,
            .suggestions = fixes_slice,
        });
    }
}

/// Returns `true` when `fid` (`mod_stem`) satisfies `pkg_id`'s `[package].exports` globs (if configured).
fn isFileMatchedByPackageExportGlobs(
    sym_table: *const SymbolTable,
    pkg_id: PackageId,
    fid: FileId,
    mod_stem: []const u8,
) bool {
    const export_globs = sym_table.package_export_globs.get(pkg_id) orelse return true;
    const rel_path = sym_table.getFileModRelPath(fid);
    for (export_globs) |glob| {
        if (glob.matchesPath(mod_stem) or (rel_path.len > 0 and glob.matchesPath(rel_path))) {
            return true;
        }
    }
    return false;
}

/// Recursively verifies that every nominal/trait symbol referenced by `ty` in `owner_sym`'s `.cxi` signature is exported (`ADR-30D`).
fn verifyCxiTypeSignatureNoPrivateLeaks(
    arena_alloc: std.mem.Allocator,
    type_pool: *const type_system.InternPool,
    sym_table: *const SymbolTable,
    pkg_id: PackageId,
    owner_idx: SymbolIndex,
    owner_sym: SymbolRecord,
    ty: TypeId,
    cxi_exported_syms: *const std.AutoHashMapUnmanaged(u32, void),
    reported_pairs: *std.AutoHashMapUnmanaged(u64, void),
    sink: *DiagnosticSink,
    depth: u32,
) !void {
    if (ty.isError() or depth > 24) return;

    const checkSymbol = struct {
        fn run(
            alloc: std.mem.Allocator,
            st: *const SymbolTable,
            cur_pkg: PackageId,
            own_idx: SymbolIndex,
            own_sym: SymbolRecord,
            cand_idx: SymbolIndex,
            exported_set: *const std.AutoHashMapUnmanaged(u32, void),
            seen_pairs: *std.AutoHashMapUnmanaged(u64, void),
            diag_sink: *DiagnosticSink,
        ) !void {
            if (cand_idx.isNone() or cand_idx.asInt() >= st.countSymbols()) return;
            const cand_sym = st.getSymbol(cand_idx).*;
            if (cand_sym.flags.is_builtin or cand_sym.decl_span.file_id.isNone()) return;
            if (cand_sym.kind == .type_param_sym) return;
            if (st.getFilePackageId(cand_sym.decl_span.file_id) != cur_pkg) return;
            if (exported_set.contains(cand_idx.asInt())) return;

            const pair_key = (@as(u64, own_idx.asInt()) << 32) | @as(u64, cand_idx.asInt());
            if ((try seen_pairs.getOrPut(alloc, pair_key)).found_existing) return;

            const is_jailed_or_unexported_mod = cand_sym.visibility == .public;
            const diag_code: DiagnosticCode = if (is_jailed_or_unexported_mod)
                .e0025_private_or_jailed_module_import
            else
                .e0433_inaccessible_field_or_visibility;
            const labels = try alloc.alloc(LabeledSpan, 1);
            labels[0] = .{
                .span = own_sym.decl_span,
                .label = if (is_jailed_or_unexported_mod)
                    try std.fmt.allocPrint(
                        alloc,
                        "exposes un-re-exported internal/non-exported module type `{s}`",
                        .{cand_sym.name_text},
                    )
                else
                    try std.fmt.allocPrint(
                        alloc,
                        "exposes non-`pub` type `{s}` in exported `.cxi` signature",
                        .{cand_sym.name_text},
                    ),
                .style = .primary,
            };
            const notes = try alloc.alloc([]const u8, 1);
            notes[0] = if (is_jailed_or_unexported_mod)
                try std.fmt.allocPrint(
                    alloc,
                    "help: re-export `{s}` via `pub use` from a public facade module or narrow `{s}` (`ADR-30D`)",
                    .{ cand_sym.name_text, own_sym.name_text },
                )
            else
                try std.fmt.allocPrint(
                    alloc,
                    "help: mark `{s}` `pub` or narrow `{s}` to intra-package visibility (`ADR-30D`)",
                    .{ cand_sym.name_text, own_sym.name_text },
                );
            try diag_sink.emit(.{
                .code = diag_code,
                .severity = .err,
                .primary_span = own_sym.decl_span,
                .message = if (is_jailed_or_unexported_mod)
                    try std.fmt.allocPrint(
                        alloc,
                        "exported `pub` item `{s}` exposes un-re-exported internal module type `{s}` (`ADR-30D`)",
                        .{ own_sym.name_text, cand_sym.name_text },
                    )
                else
                    try std.fmt.allocPrint(
                        alloc,
                        "exported `pub` item `{s}` exposes non-`pub` type `{s}` (`ADR-30D`)",
                        .{ own_sym.name_text, cand_sym.name_text },
                    ),
                .labels = labels,
                .notes = notes,
            });
        }
    }.run;

    if (sym_table.type_to_symbol.get(ty.toU32())) |mapped_sym| {
        try checkSymbol(
            arena_alloc,
            sym_table,
            pkg_id,
            owner_idx,
            owner_sym,
            mapped_sym,
            cxi_exported_syms,
            reported_pairs,
            sink,
        );
    }
    if (ty.toU32() < TypeId.first_dynamic.toU32() or ty.toU32() >= type_pool.nodes.len) return;

    const node = type_pool.getNode(ty);
    switch (node.tag) {
        .tilde_approx,
        .ref_ty,
        .mut_ref_ty,
        .raw_ptr_ty,
        .slice_ty,
        .soa_slice_ty,
        .array_ty,
        .soa_array_ty,
        .soa_vec_ty,
        .optional_ty,
        .dyn_trait_ty,
        .associated_ty,
        .future_ty,
        => {
            try verifyCxiTypeSignatureNoPrivateLeaks(
                arena_alloc,
                type_pool,
                sym_table,
                pkg_id,
                owner_idx,
                owner_sym,
                TypeId.fromInt(node.lhs),
                cxi_exported_syms,
                reported_pairs,
                sink,
                depth + 1,
            );
        },
        .refined_ty => {
            try verifyCxiTypeSignatureNoPrivateLeaks(
                arena_alloc,
                type_pool,
                sym_table,
                pkg_id,
                owner_idx,
                owner_sym,
                TypeId.fromInt(node.rhs),
                cxi_exported_syms,
                reported_pairs,
                sink,
                depth + 1,
            );
        },
        .result_ty => {
            try verifyCxiTypeSignatureNoPrivateLeaks(
                arena_alloc,
                type_pool,
                sym_table,
                pkg_id,
                owner_idx,
                owner_sym,
                TypeId.fromInt(node.lhs),
                cxi_exported_syms,
                reported_pairs,
                sink,
                depth + 1,
            );
            try verifyCxiTypeSignatureNoPrivateLeaks(
                arena_alloc,
                type_pool,
                sym_table,
                pkg_id,
                owner_idx,
                owner_sym,
                TypeId.fromInt(node.rhs),
                cxi_exported_syms,
                reported_pairs,
                sink,
                depth + 1,
            );
        },
        .tuple_ty => {
            for (type_pool.getTupleElements(ty)) |raw_elem| {
                try verifyCxiTypeSignatureNoPrivateLeaks(
                    arena_alloc,
                    type_pool,
                    sym_table,
                    pkg_id,
                    owner_idx,
                    owner_sym,
                    TypeId.fromInt(raw_elem),
                    cxi_exported_syms,
                    reported_pairs,
                    sink,
                    depth + 1,
                );
            }
        },
        .struct_ty, .enum_ty, .union_ty, .bit_field_ty, .trait_ty => {
            try checkSymbol(
                arena_alloc,
                sym_table,
                pkg_id,
                owner_idx,
                owner_sym,
                SymbolIndex.fromInt(node.rhs),
                cxi_exported_syms,
                reported_pairs,
                sink,
            );
            for (type_pool.getGenericTypeArgs(ty)) |raw_ga| {
                try verifyCxiTypeSignatureNoPrivateLeaks(
                    arena_alloc,
                    type_pool,
                    sym_table,
                    pkg_id,
                    owner_idx,
                    owner_sym,
                    TypeId.fromInt(raw_ga),
                    cxi_exported_syms,
                    reported_pairs,
                    sink,
                    depth + 1,
                );
            }
        },
        .type_param, .bind_once_group_var, .bind_many_any_var => {
            try verifyCxiTypeSignatureNoPrivateLeaks(
                arena_alloc,
                type_pool,
                sym_table,
                pkg_id,
                owner_idx,
                owner_sym,
                TypeId.fromInt(node.lhs),
                cxi_exported_syms,
                reported_pairs,
                sink,
                depth + 1,
            );
        },
        .user_group => {
            if (type_pool.getUserGroupView(ty)) |ug_view| {
                for (ug_view.exact_members) |raw_m| {
                    try verifyCxiTypeSignatureNoPrivateLeaks(
                        arena_alloc,
                        type_pool,
                        sym_table,
                        pkg_id,
                        owner_idx,
                        owner_sym,
                        TypeId.fromInt(raw_m),
                        cxi_exported_syms,
                        reported_pairs,
                        sink,
                        depth + 1,
                    );
                }
                for (ug_view.tilde_members) |raw_tm| {
                    try verifyCxiTypeSignatureNoPrivateLeaks(
                        arena_alloc,
                        type_pool,
                        sym_table,
                        pkg_id,
                        owner_idx,
                        owner_sym,
                        TypeId.fromInt(raw_tm),
                        cxi_exported_syms,
                        reported_pairs,
                        sink,
                        depth + 1,
                    );
                }
            }
        },
        .fn_ty, .closure_ty => {
            if (type_pool.getFnSignatureView(ty)) |sig| {
                const arity = sig.paramCount();
                const ret_ty = sig.ret_ty;
                for (0..arity) |p_idx| {
                    try verifyCxiTypeSignatureNoPrivateLeaks(
                        arena_alloc,
                        type_pool,
                        sym_table,
                        pkg_id,
                        owner_idx,
                        owner_sym,
                        sig.getParamType(p_idx),
                        cxi_exported_syms,
                        reported_pairs,
                        sink,
                        depth + 1,
                    );
                }
                try verifyCxiTypeSignatureNoPrivateLeaks(
                    arena_alloc,
                    type_pool,
                    sym_table,
                    pkg_id,
                    owner_idx,
                    owner_sym,
                    ret_ty,
                    cxi_exported_syms,
                    reported_pairs,
                    sink,
                    depth + 1,
                );
            }
        },
        else => {},
    }
}

/// Enforces `DR-30` `ADR-30D` compile-time `.cxi` public signature encapsulation (`E0433` / `E0025`).
pub fn emitPackagePublicSignatureLeakErrorsForFile(
    sym_table: *const SymbolTable,
    type_pool: *const type_system.InternPool,
    pkg_id: PackageId,
    pkg_files: []const FileId,
    target_file_id: FileId,
    sink: *DiagnosticSink,
) !void {
    if (pkg_id == .none or pkg_id == .std_core or pkg_files.len == 0) return;

    var has_lib_surface = pkg_id != .root or sym_table.package_export_globs.contains(pkg_id);
    if (!has_lib_surface) {
        for (pkg_files) |fid| {
            const rel_p = sym_table.getFileModRelPath(fid);
            if (std.mem.eql(u8, rel_p, "lib.cx") or
                std.mem.endsWith(u8, rel_p, "/lib.cx") or
                std.mem.eql(u8, sym_table.getFileModStem(fid), "lib"))
            {
                has_lib_surface = true;
                break;
            }
        }
    }
    if (!has_lib_surface) return;

    const arena_alloc = sink.arena.asAllocator();
    var seen_scopes: std.AutoHashMapUnmanaged(u32, void) = .empty;
    var mod_scopes: std.ArrayListUnmanaged(ScopeId) = .empty;
    var pkg_syms: std.ArrayListUnmanaged(SymbolIndex) = .empty;
    for (pkg_files) |fid| {
        if (sym_table.file_module_scopes.get(fid.asInt())) |f_mod| {
            try collectLivePackageScopesAndSymbols(
                arena_alloc,
                sym_table,
                f_mod,
                &seen_scopes,
                &mod_scopes,
                &pkg_syms,
                0,
            );
        }
    }
    if (pkg_syms.items.len == 0) return;

    var cxi_exported_files: std.AutoHashMapUnmanaged(u32, void) = .empty;
    for (pkg_files) |fid| {
        const stem = sym_table.getFileModStem(fid);
        if (std.mem.eql(u8, stem, "main") or std.mem.startsWith(u8, stem, "bin/")) continue;
        if (findInternalJailOwnerPrefix(stem) != null) continue;
        if (!isFileMatchedByPackageExportGlobs(sym_table, pkg_id, fid, stem)) continue;
        if (!sym_table.isFileExportingAnyPublicItem(fid)) continue;
        try cxi_exported_files.put(arena_alloc, fid.asInt(), {});
    }

    var cxi_exported_syms: std.AutoHashMapUnmanaged(u32, void) = .empty;
    var pass_idx: usize = 0;
    while (pass_idx < 16) : (pass_idx += 1) {
        var did_grow = false;
        for (pkg_syms.items) |sym_idx| {
            const sym = sym_table.getSymbol(sym_idx).*;
            if (sym.visibility != .public or sym.scope_id.isNone()) continue;
            const sc_rec = sym_table.scope_arena.getScope(sym.scope_id);

            if (!sym.flags.is_imported) {
                var is_parent_exported = false;
                if (sc_rec.kind == .module_scope) {
                    if (!sc_rec.owner_symbol.isNone()) {
                        is_parent_exported = cxi_exported_syms.contains(sc_rec.owner_symbol.asInt());
                    } else {
                        is_parent_exported = !sc_rec.file_id.isNone() and
                            cxi_exported_files.contains(sc_rec.file_id.asInt());
                    }
                } else if (sc_rec.kind == .nominal_type_scope or sc_rec.kind == .trait_scope) {
                    if (sym_table.resolveScopeOwnerSymbol(sym.scope_id)) |owner_idx| {
                        is_parent_exported = cxi_exported_syms.contains(owner_idx.asInt());
                    }
                }
                if (is_parent_exported) {
                    if (!(try cxi_exported_syms.getOrPut(arena_alloc, sym_idx.asInt())).found_existing) {
                        did_grow = true;
                    }
                }
            } else {
                const host_mod = sc_rec.enclosing_module;
                var is_host_mod_exported = false;
                if (!host_mod.isNone()) {
                    const host_mod_rec = sym_table.scope_arena.getScope(host_mod);
                    if (!host_mod_rec.owner_symbol.isNone()) {
                        is_host_mod_exported = cxi_exported_syms.contains(host_mod_rec.owner_symbol.asInt());
                    } else {
                        is_host_mod_exported = !host_mod_rec.file_id.isNone() and
                            cxi_exported_files.contains(host_mod_rec.file_id.asInt());
                    }
                }
                if (!is_host_mod_exported) continue;

                if (sym.kind == .use_alias_sym and !sym.target_symbol.isNone()) {
                    var cur_target = sym.target_symbol;
                    var hops: u8 = 0;
                    while (!cur_target.isNone() and cur_target.asInt() < sym_table.countSymbols() and hops < 32) : (hops += 1) {
                        if (!(try cxi_exported_syms.getOrPut(arena_alloc, cur_target.asInt())).found_existing) {
                            did_grow = true;
                        }
                        const t_sym = sym_table.getSymbol(cur_target).*;
                        if (t_sym.kind == .use_alias_sym and !t_sym.target_symbol.isNone()) {
                            cur_target = t_sym.target_symbol;
                        } else {
                            break;
                        }
                    }
                } else if (sym.kind == .module_sym and !sym.target_scope.isNone()) {
                    const target_sc = sym_table.scope_arena.getScope(sym.target_scope);
                    if (!target_sc.owner_symbol.isNone()) {
                        if (!(try cxi_exported_syms.getOrPut(arena_alloc, target_sc.owner_symbol.asInt())).found_existing) {
                            did_grow = true;
                        }
                    } else if (!target_sc.file_id.isNone()) {
                        if (!(try cxi_exported_files.getOrPut(arena_alloc, target_sc.file_id.asInt())).found_existing) {
                            did_grow = true;
                        }
                    }
                }
            }
        }
        if (!did_grow) break;
    }

    var reported_pairs: std.AutoHashMapUnmanaged(u64, void) = .empty;
    for (pkg_syms.items) |sym_idx| {
        if (!cxi_exported_syms.contains(sym_idx.asInt())) continue;
        const sym = sym_table.getSymbol(sym_idx).*;
        if (sym.decl_span.file_id != target_file_id or sym.flags.is_imported or sym.flags.is_builtin) continue;

        const should_check_own_type = switch (sym.kind) {
            .fn_sym,
            .const_sym,
            .type_alias_sym,
            .type_group_sym,
            .field_sym,
            => true,
            else => false,
        };
        if (should_check_own_type and !sym.type_id.isError()) {
            try verifyCxiTypeSignatureNoPrivateLeaks(
                arena_alloc,
                type_pool,
                sym_table,
                pkg_id,
                sym_idx,
                sym,
                sym.type_id,
                &cxi_exported_syms,
                &reported_pairs,
                sink,
                0,
            );
        }

        if ((sym.kind == .struct_sym or sym.kind == .enum_sym or sym.kind == .union_sym or
            sym.kind == .bit_field_sym or sym.kind == .trait_sym or sym.kind == .fn_sym) and
            !sym.target_scope.isNone())
        {
            for (sym_table.getScopeMembers(sym.target_scope)) |mem_idx| {
                const mem = sym_table.getSymbol(mem_idx).*;
                const is_pub_sig_member = mem.kind == .type_param_sym or
                    mem.kind == .enum_variant_sym or
                    (sym.kind == .trait_sym and (mem.kind == .fn_sym or mem.kind == .type_alias_sym)) or
                    (mem.kind == .field_sym and mem.visibility == .public);
                if (is_pub_sig_member and !mem.type_id.isError()) {
                    try verifyCxiTypeSignatureNoPrivateLeaks(
                        arena_alloc,
                        type_pool,
                        sym_table,
                        pkg_id,
                        if (mem.kind == .field_sym) mem_idx else sym_idx,
                        if (mem.kind == .field_sym) mem else sym,
                        mem.type_id,
                        &cxi_exported_syms,
                        &reported_pairs,
                        sink,
                        0,
                    );
                }
            }
        }
    }
}

// ---------------------------------------- MAIN -----------------------------------------

test "test_edit_distance_and_symbol_table_overload_and_visibility" {
    try std.testing.expectEqual(@as(u16, 0), computeEditDistance("counter", "counter"));
    try std.testing.expectEqual(@as(u16, 1), computeEditDistance("counter", "countr"));
    try std.testing.expectEqual(@as(u16, 1), computeEditDistance("counter", "conuter"));
    try std.testing.expectEqual(@as(u16, 1), computeEditDistance("MyType", "mytype"));

    var interner = try StringInterner.init(std.testing.allocator);
    defer interner.deinit();

    var sym_table = try SymbolTable.init(std.testing.allocator, &interner);
    defer sym_table.deinit();

    // Verify built-in prelude types and groups (`i32`, `opaque`, `Number`, `SourceLoc`, `FmtSpec`, `Bencher`):
    const i32_name = try interner.intern("i32");
    const opaque_name = try interner.intern("opaque");
    const num_name = try interner.intern("Number");
    const numeric_name = try interner.intern("Numeric");
    const src_loc_name = try interner.intern("SourceLoc");
    const fmt_spec_name = try interner.intern("FmtSpec");
    const fmt_args_name = try interner.intern("FmtArgs");
    const bencher_name = try interner.intern("Bencher");
    const task_group_name = try interner.intern("TaskGroup");
    const task_handle_name = try interner.intern("TaskHandle");

    const i32_lookup = sym_table.lookupLexical(sym_table.prelude_scope, i32_name, NamespaceMask.TYPE_ONLY);
    const opaque_lookup = sym_table.lookupLexical(sym_table.prelude_scope, opaque_name, NamespaceMask.TYPE_ONLY);
    const num_lookup = sym_table.lookupLexical(sym_table.prelude_scope, num_name, NamespaceMask.TYPE_ONLY);
    const numeric_lookup = sym_table.lookupLexical(sym_table.prelude_scope, numeric_name, NamespaceMask.TYPE_ONLY);
    const src_loc_lookup = sym_table.lookupLexical(sym_table.prelude_scope, src_loc_name, NamespaceMask.TYPE_ONLY);
    const fmt_spec_lookup = sym_table.lookupLexical(sym_table.prelude_scope, fmt_spec_name, NamespaceMask.TYPE_ONLY);
    const fmt_args_lookup = sym_table.lookupLexical(sym_table.prelude_scope, fmt_args_name, NamespaceMask.TYPE_ONLY);
    const bencher_lookup = sym_table.lookupLexical(sym_table.prelude_scope, bencher_name, NamespaceMask.TYPE_ONLY);
    const tg_lookup = sym_table.lookupLexical(sym_table.prelude_scope, task_group_name, NamespaceMask.TYPE_ONLY);
    const th_lookup = sym_table.lookupLexical(sym_table.prelude_scope, task_handle_name, NamespaceMask.TYPE_ONLY);

    try std.testing.expect(i32_lookup == .found);
    try std.testing.expect(opaque_lookup == .found);
    try std.testing.expect(num_lookup == .found);
    try std.testing.expect(numeric_lookup == .not_found);
    try std.testing.expect(src_loc_lookup == .found);
    try std.testing.expect(fmt_spec_lookup == .found);
    try std.testing.expect(fmt_args_lookup == .found);
    try std.testing.expect(bencher_lookup == .found);
    try std.testing.expect(tg_lookup == .found);
    try std.testing.expect(th_lookup == .found);

    try std.testing.expectEqual(TypeId.i32_ty, sym_table.getSymbol(i32_lookup.found).type_id);
    try std.testing.expectEqual(TypeId.opaque_ty, sym_table.getSymbol(opaque_lookup.found).type_id);
    try std.testing.expectEqual(TypeId.group_number, sym_table.getSymbol(num_lookup.found).type_id);
    try std.testing.expectEqual(TypeId.source_loc_ty, sym_table.getSymbol(src_loc_lookup.found).type_id);
    try std.testing.expectEqual(TypeId.fmt_spec_ty, sym_table.getSymbol(fmt_spec_lookup.found).type_id);
    try std.testing.expectEqual(TypeId.fmt_args_ty, sym_table.getSymbol(fmt_args_lookup.found).type_id);
    try std.testing.expectEqual(TypeId.bencher_ty, sym_table.getSymbol(bencher_lookup.found).type_id);
    try std.testing.expectEqual(TypeId.task_group_base_ty, sym_table.getSymbol(tg_lookup.found).type_id);
    try std.testing.expectEqual(TypeId.task_handle_base_ty, sym_table.getSymbol(th_lookup.found).type_id);

    // Verify typo and retired-group suggestions map `"Numbr"` and `"Numeric"` to `"Number"`:
    const suggestion = sym_table.suggestClosestSymbol(
        sym_table.prelude_scope,
        "Numbr",
        NamespaceMask.TYPE_ONLY,
    );
    try std.testing.expect(suggestion != null);
    try std.testing.expectEqualStrings("Number", suggestion.?);

    const numeric_sug = sym_table.suggestClosestSymbol(
        sym_table.prelude_scope,
        "Numeric",
        NamespaceMask.TYPE_ONLY,
    );
    try std.testing.expect(numeric_sug != null);
    try std.testing.expectEqualStrings("Number", numeric_sug.?);

    // Verify `[P0-A]` `cx.sync.atomic.MemoryOrder` and `Ordering` discriminant order `0..5`:
    const cx_root = try sym_table.ensureCxRootScope(&interner);
    const sync_sym = sym_table.lookupInScopeDirect(cx_root, try interner.intern("sync"), NamespaceMask.VALUE_ONLY);
    const sync_scope = sym_table.getSymbol(sync_sym).target_scope;
    const atomic_sym = sym_table.lookupInScopeDirect(sync_scope, try interner.intern("atomic"), NamespaceMask.VALUE_ONLY);
    const atomic_scope = sym_table.getSymbol(atomic_sym).target_scope;

    const expected_orders = [_][]const u8{ "Relaxed", "Acquire", "Release", "AcqRel", "SeqCst" };
    for ([_][]const u8{ "MemoryOrder", "Ordering" }) |enum_name| {
        const enum_idx = sym_table.lookupInScopeDirect(atomic_scope, try interner.intern(enum_name), NamespaceMask.TYPE_ONLY);
        try std.testing.expect(!enum_idx.isNone());
        const var_scope = sym_table.getSymbol(enum_idx).target_scope;
        for (expected_orders, 0..) |variant_name, expected_ord| {
            const var_idx = sym_table.lookupInScopeDirect(var_scope, try interner.intern(variant_name), NamespaceMask.VALUE_ONLY);
            try std.testing.expect(!var_idx.isNone());
            try std.testing.expectEqual(@as(u16, @intCast(expected_ord)), sym_table.getSymbol(var_idx).member_ordinal);
        }
    }

    // Verify 4-tier `Visibility.isVisibleFrom` (`private` < `pub(super)` < `pub(pkg)` < `pub`):
    const pkg_a = PackageId.fromInt(1);
    const pkg_b = PackageId.fromInt(2);
    const root_mod = try sym_table.scope_arena.allocScope(.module_scope, sym_table.prelude_scope, .NONE, .none, .{});
    sym_table.scope_arena.setScopePackageId(root_mod, pkg_a);
    const parent_mod = try sym_table.scope_arena.allocScope(.module_scope, root_mod, .NONE, .none, .{});
    const child_mod = try sym_table.scope_arena.allocScope(.module_scope, parent_mod, .NONE, .none, .{});
    const sibling_mod = try sym_table.scope_arena.allocScope(.module_scope, parent_mod, .NONE, .none, .{});
    const cousin_mod = try sym_table.scope_arena.allocScope(.module_scope, root_mod, .NONE, .none, .{});
    const external_mod = try sym_table.scope_arena.allocScope(.module_scope, sym_table.prelude_scope, .NONE, .none, .{});
    sym_table.scope_arena.setScopePackageId(external_mod, pkg_b);

    try std.testing.expect(Visibility.private.isVisibleFrom(child_mod, pkg_a, child_mod, pkg_a, &sym_table.scope_arena));
    try std.testing.expect(!Visibility.private.isVisibleFrom(child_mod, pkg_a, sibling_mod, pkg_a, &sym_table.scope_arena));
    try std.testing.expect(Visibility.pub_super.isVisibleFrom(child_mod, pkg_a, parent_mod, pkg_a, &sym_table.scope_arena));
    try std.testing.expect(Visibility.pub_super.isVisibleFrom(child_mod, pkg_a, sibling_mod, pkg_a, &sym_table.scope_arena));
    try std.testing.expect(!Visibility.pub_super.isVisibleFrom(child_mod, pkg_a, cousin_mod, pkg_a, &sym_table.scope_arena));
    try std.testing.expect(Visibility.pub_pkg.isVisibleFrom(child_mod, pkg_a, cousin_mod, pkg_a, &sym_table.scope_arena));
    try std.testing.expect(!Visibility.pub_pkg.isVisibleFrom(child_mod, pkg_a, external_mod, pkg_b, &sym_table.scope_arena));
    try std.testing.expect(Visibility.public.isVisibleFrom(child_mod, pkg_a, external_mod, pkg_b, &sym_table.scope_arena));
}

test "test_stage4_multi_target_impl_extra_bounds_and_use_visibility_escalation" {
    const parser_mod = @import("parser.zig");
    const allocator = std.testing.allocator;

    // [1] Multi-target `impl` after top-level items must mint per-target method symbols cleanly:
    const trailing_src =
        \\pub fn outer_alpha(): i32 { return 1; }
        \\pub struct CounterA { pub val: i32 }
        \\pub struct CounterB { pub val: i32 }
        \\impl CounterA | CounterB {
        \\    pub fn bump(&mut self) { self.val += 1; }
        \\}
    ;
    var tok_buf = TokenBuffer.init(allocator);
    defer tok_buf.deinit();
    var cst_arena = LosslessCstArena.init(allocator);
    defer cst_arena.deinit();
    var ast_arena = AstArena.init(allocator);
    defer ast_arena.deinit();
    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();

    _ = try parser_mod.parseSource(
        trailing_src,
        FileId.fromInt(90),
        &tok_buf,
        &cst_arena,
        &ast_arena,
        &sink,
        null,
    );
    try std.testing.expectEqual(@as(u32, 0), sink.error_count);

    const fn_handles = try collectFileFnDeclHandles(allocator, trailing_src, &tok_buf, &cst_arena, &ast_arena);
    defer allocator.free(fn_handles);
    try std.testing.expectEqual(@as(usize, 3), fn_handles.len);

    var interner = try StringInterner.init(allocator);
    defer interner.deinit();
    var sym_table = try SymbolTable.init(allocator, &interner);
    defer sym_table.deinit();

    const file_scope = try collectFileModuleItems(
        &sym_table,
        &interner,
        FileId.fromInt(90),
        trailing_src,
        &tok_buf,
        &cst_arena,
        &ast_arena,
        &sink,
    );
    try std.testing.expectEqual(@as(u32, 0), sink.error_count);
    const ca_sym = sym_table.lookupInScopeDirect(file_scope, try interner.intern("CounterA"), NamespaceMask.TYPE_ONLY);
    const cb_sym = sym_table.lookupInScopeDirect(file_scope, try interner.intern("CounterB"), NamespaceMask.TYPE_ONLY);
    try std.testing.expect(!ca_sym.isNone());
    try std.testing.expect(!cb_sym.isNone());
    const bump_a = sym_table.lookupInScopeDirect(sym_table.getSymbol(ca_sym).target_scope, try interner.intern("bump"), NamespaceMask.VALUE_ONLY);
    const bump_b = sym_table.lookupInScopeDirect(sym_table.getSymbol(cb_sym).target_scope, try interner.intern("bump"), NamespaceMask.VALUE_ONLY);
    try std.testing.expect(!bump_a.isNone());
    try std.testing.expect(!bump_b.isNone());
    try std.testing.expectEqual(@as(?u16, 0), sym_table.impl_member_target_ord.get(bump_a.asInt()));
    try std.testing.expectEqual(@as(?u16, 1), sym_table.impl_member_target_ord.get(bump_b.asInt()));

    // [2] `pub use` of `pub(pkg)` item across bijective file modules emits `E0433`:
    const inner_src =
        \\pub(pkg) fn pkg_fn(): i32 { return 1; }
        \\pub fn pub_fn(): i32 { return 2; }
    ;
    const vis_src =
        \\pub use ./inner.{pkg_fn as bad_reexport, pub_fn};
    ;
    var inner_tok = TokenBuffer.init(allocator);
    defer inner_tok.deinit();
    var inner_cst = LosslessCstArena.init(allocator);
    defer inner_cst.deinit();
    var inner_ast = AstArena.init(allocator);
    defer inner_ast.deinit();
    _ = try parser_mod.parseSource(inner_src, FileId.fromInt(92), &inner_tok, &inner_cst, &inner_ast, &sink, null);
    try sym_table.setFileModRelPath(&interner, FileId.fromInt(92), "inner.cx");
    _ = try collectFileModuleItems(&sym_table, &interner, FileId.fromInt(92), inner_src, &inner_tok, &inner_cst, &inner_ast, &sink);

    var vis_tok = TokenBuffer.init(allocator);
    defer vis_tok.deinit();
    var vis_cst = LosslessCstArena.init(allocator);
    defer vis_cst.deinit();
    var vis_ast = AstArena.init(allocator);
    defer vis_ast.deinit();
    var vis_sink = DiagnosticSink.init(allocator);
    defer vis_sink.deinit();

    _ = try parser_mod.parseSource(
        vis_src,
        FileId.fromInt(91),
        &vis_tok,
        &vis_cst,
        &vis_ast,
        &vis_sink,
        null,
    );
    try sym_table.setFileModRelPath(&interner, FileId.fromInt(91), "lib.cx");
    const vis_scope = try collectFileModuleItems(
        &sym_table,
        &interner,
        FileId.fromInt(91),
        vis_src,
        &vis_tok,
        &vis_cst,
        &vis_ast,
        &vis_sink,
    );
    for (sym_table.pending_imports.items) |pend| {
        if (pend.file_id == FileId.fromInt(91)) {
            try sym_table.bindUseItemTargetFile(FileId.fromInt(91), pend.cst_node, FileId.fromInt(92));
        }
    }
    try resolveFileUseImports(
        &sym_table,
        &interner,
        FileId.fromInt(91),
        vis_src,
        &vis_tok,
        &vis_cst,
        &vis_sink,
    );

    var has_e0433 = false;
    for (vis_sink.diagnostics.items) |diag_item| {
        if (diag_item.code == .e0433_inaccessible_field_or_visibility) has_e0433 = true;
    }
    try std.testing.expect(has_e0433);

    const kept_pub_idx = sym_table.lookupInScopeDirect(vis_scope, try interner.intern("pub_fn"), NamespaceMask.VALUE_ONLY);
    try std.testing.expect(!kept_pub_idx.isNone());
    try std.testing.expectEqual(Visibility.public, sym_table.getSymbol(kept_pub_idx).visibility);
}

test "test_phase8_cfg_11_target_sync_extern_blocks_kw_async_and_c_casing" {
    const parser_mod = @import("parser.zig");
    const allocator = std.testing.allocator;

    // [1] Verify `CfgEnv.fromTargetSpec` across `musl`, `freestanding`, `none`, `wasi`, `apple`, `msvc`, and `gnu`:
    const musl_env = CfgEnv.fromTargetSpec(codegen_abi.TargetSpec.X86_64_LINUX_MUSL, false);
    try std.testing.expectEqual(CfgOs.linux, musl_env.os);
    try std.testing.expectEqual(CfgAbi.musl, musl_env.abi);

    const free_env = CfgEnv.fromTargetSpec(codegen_abi.TargetSpec.WASM32_UNKNOWN_FREESTANDING, false);
    try std.testing.expectEqual(CfgOs.freestanding, free_env.os);
    try std.testing.expectEqual(CfgAbi.none, free_env.abi);
    try std.testing.expectEqual(@as(u16, 32), free_env.ptr_width);

    const wasi_env = CfgEnv.fromTargetSpec(codegen_abi.TargetSpec.WASM32_UNKNOWN_WASI, false);
    try std.testing.expectEqual(CfgOs.wasi, wasi_env.os);
    try std.testing.expectEqual(CfgAbi.wasi, wasi_env.abi);

    const apple_env = CfgEnv.fromTargetSpec(codegen_abi.TargetSpec.AARCH64_APPLE_DARWIN, false);
    try std.testing.expectEqual(CfgAbi.apple, apple_env.abi);

    // [2] Verify `@cfg(target.abi == "musl")` / `freestanding` / `none`, `c_*` casing exemption, `.kw_async`, & `extern` blocks:
    const ffi_src =
        \\use ./self_mod.Mode.Fast;
        \\
        \\@cfg(target.abi == "musl")
        \\pub fn only_on_musl(): i32 { return 11; }
        \\@cfg(target.os == "freestanding" and target.abi == "none")
        \\pub fn only_on_freestanding(): i32 { return 22; }
        \\
        \\@cfg(target.arch == "aarch64")
        \\pub type c_char = u8;
        \\@cfg(target.arch != "aarch64")
        \\pub type c_char = i8;
        \\pub type c_schar = i8;
        \\pub type c_uchar = u8;
        \\pub type c_short = i16;
        \\pub type c_ushort = u16;
        \\pub type c_int = i32;
        \\pub type c_uint = u32;
        \\pub type c_long = i64;
        \\pub type c_ulong = u64;
        \\pub type c_longlong = i64;
        \\pub type c_ulonglong = u64;
        \\pub type c_longdouble = f64;
        \\pub type c_void = opaque;
        \\
        \\pub enum Mode { Fast, Safe }
        \\
        \\@link_lib("z")
        \\@trusted
        \\extern "C" {
        \\    pub fn zlib_version(): *c_char;
        \\    @thread_local
        \\    pub var ERRNO_TLS: c_int;
        \\    pub let ZLIB_MAGIC: c_uint;
        \\    pub const Z_OK: c_int = 0;
        \\}
        \\@trusted
        \\pub extern "C" let TOP_EXTERN_VAL: c_int;
    ;

    var tok_buf = TokenBuffer.init(allocator);
    defer tok_buf.deinit();
    var cst_arena = LosslessCstArena.init(allocator);
    defer cst_arena.deinit();
    var ast_arena = AstArena.init(allocator);
    defer ast_arena.deinit();
    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();
    var interner = try StringInterner.init(allocator);
    defer interner.deinit();

    _ = try parser_mod.parseSource(ffi_src, FileId.fromInt(95), &tok_buf, &cst_arena, &ast_arena, &sink, &interner);

    var sym_table = try SymbolTable.init(allocator, &interner);
    defer sym_table.deinit();
    sym_table.cfg_env = musl_env;
    const mod_scope = try collectFileModuleItems(
        &sym_table,
        &interner,
        FileId.fromInt(95),
        ffi_src,
        &tok_buf,
        &cst_arena,
        &ast_arena,
        &sink,
    );
    for (sym_table.pending_imports.items) |pend| {
        if (pend.file_id == FileId.fromInt(95)) {
            try sym_table.bindUseItemTargetFile(FileId.fromInt(95), pend.cst_node, FileId.fromInt(95));
        }
    }
    try resolveFileUseImports(&sym_table, &interner, FileId.fromInt(95), ffi_src, &tok_buf, &cst_arena, &sink);

    // Zero errors and zero `W0201` casing warnings on `c_*` aliases or `@cfg` `c_char` twins:
    try std.testing.expectEqual(@as(usize, 0), sink.countDiagnostics());

    // `@cfg(target.abi == "musl")` kept `only_on_musl` and pruned `only_on_freestanding`:
    try std.testing.expect(
        !sym_table.lookupInScopeDirect(mod_scope, try interner.intern("only_on_musl"), NamespaceMask.VALUE_ONLY).isNone(),
    );
    try std.testing.expect(
        sym_table.lookupInScopeDirect(mod_scope, try interner.intern("only_on_freestanding"), NamespaceMask.VALUE_ONLY).isNone(),
    );
    try std.testing.expect(
        !sym_table.lookupInScopeDirect(mod_scope, try interner.intern("c_char"), NamespaceMask.TYPE_ONLY).isNone(),
    );

    // `use ./self_mod.{Mode.{Fast}};` 1-level enum variant unpacking resolved `Fast` cleanly:
    const tg_alias = sym_table.lookupInScopeDirect(mod_scope, try interner.intern("Fast"), NamespaceMask.VALUE_ONLY);
    try std.testing.expect(!tg_alias.isNone());

    // Standalone `extern "C"` block members inherited `is_extern`, `@link_lib("z")`, `@trusted`, and `@thread_local`:
    const zlib_fn = sym_table.lookupInScopeDirect(mod_scope, try interner.intern("zlib_version"), NamespaceMask.VALUE_ONLY);
    try std.testing.expect(!zlib_fn.isNone());
    try std.testing.expect(sym_table.getSymbol(zlib_fn).flags.is_extern);
    const zlib_contract = sym_table.getFfiContract(zlib_fn).?;
    try std.testing.expect(zlib_contract.is_trusted);
    try std.testing.expectEqualStrings("z", interner.get(zlib_contract.link_lib_name));

    const errno_sym = sym_table.lookupInScopeDirect(mod_scope, try interner.intern("ERRNO_TLS"), NamespaceMask.VALUE_ONLY);
    try std.testing.expect(!errno_sym.isNone());
    try std.testing.expectEqual(SymbolKind.extern_static_sym, sym_table.getSymbol(errno_sym).kind);
    try std.testing.expect(sym_table.getSymbol(errno_sym).flags.is_extern);
    try std.testing.expect(sym_table.getSymbol(errno_sym).flags.is_mut);
    try std.testing.expect(sym_table.getFfiContract(errno_sym).?.is_thread_local);

    const z_ok_sym = sym_table.lookupInScopeDirect(mod_scope, try interner.intern("Z_OK"), NamespaceMask.CONST_ONLY);
    try std.testing.expect(!z_ok_sym.isNone());

    // [3] Re-run under `WASM32_UNKNOWN_FREESTANDING` to confirm `@cfg(target.os == "freestanding" and target.abi == "none")`:
    var free_sym_table = try SymbolTable.init(allocator, &interner);
    defer free_sym_table.deinit();
    free_sym_table.cfg_env = free_env;
    const free_scope = try collectFileModuleItems(
        &free_sym_table,
        &interner,
        FileId.fromInt(95),
        ffi_src,
        &tok_buf,
        &cst_arena,
        &ast_arena,
        &sink,
    );
    try std.testing.expect(
        !free_sym_table.lookupInScopeDirect(free_scope, try interner.intern("only_on_freestanding"), NamespaceMask.VALUE_ONLY).isNone(),
    );
    try std.testing.expect(
        free_sym_table.lookupInScopeDirect(free_scope, try interner.intern("only_on_musl"), NamespaceMask.VALUE_ONLY).isNone(),
    );
}

test "test_symbol_resolver_not_send_not_sync_flags_and_cx_ffi_target_refresh" {
    const parser_mod = @import("parser.zig");
    const allocator = std.testing.allocator;

    const conc_src =
        \\@not_send
        \\pub struct LocalHandle {
        \\    pub id: u32,
        \\}
        \\@not_sync
        \\pub struct InteriorCell {
        \\    pub val: i32,
        \\}
        \\@thread_local
        \\extern "C" {
        \\    pub var TLS_COUNTER: i32;
        \\}
    ;

    var tok_buf = TokenBuffer.init(allocator);
    defer tok_buf.deinit();
    var cst_arena = LosslessCstArena.init(allocator);
    defer cst_arena.deinit();
    var ast_arena = AstArena.init(allocator);
    defer ast_arena.deinit();
    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();
    var interner = try StringInterner.init(allocator);
    defer interner.deinit();

    _ = try parser_mod.parseSource(conc_src, FileId.fromInt(96), &tok_buf, &cst_arena, &ast_arena, &sink, &interner);

    var sym_table = try SymbolTable.init(allocator, &interner);
    defer sym_table.deinit();
    const mod_scope = try collectFileModuleItems(
        &sym_table,
        &interner,
        FileId.fromInt(96),
        conc_src,
        &tok_buf,
        &cst_arena,
        &ast_arena,
        &sink,
    );
    try std.testing.expectEqual(@as(usize, 0), sink.countDiagnostics());

    const local_handle_idx = sym_table.lookupInScopeDirect(
        mod_scope,
        try interner.intern("LocalHandle"),
        NamespaceMask.TYPE_ONLY,
    );
    try std.testing.expect(!local_handle_idx.isNone());
    try std.testing.expect(sym_table.getSymbol(local_handle_idx).extra_flags.is_not_send);
    try std.testing.expect(!sym_table.getSymbol(local_handle_idx).extra_flags.is_not_sync);

    const interior_cell_idx = sym_table.lookupInScopeDirect(
        mod_scope,
        try interner.intern("InteriorCell"),
        NamespaceMask.TYPE_ONLY,
    );
    try std.testing.expect(!interior_cell_idx.isNone());
    try std.testing.expect(sym_table.getSymbol(interior_cell_idx).extra_flags.is_not_sync);
    try std.testing.expect(!sym_table.getSymbol(interior_cell_idx).extra_flags.is_not_send);

    const tls_idx = sym_table.lookupInScopeDirect(
        mod_scope,
        try interner.intern("TLS_COUNTER"),
        NamespaceMask.VALUE_ONLY,
    );
    try std.testing.expect(!tls_idx.isNone());
    try std.testing.expect(sym_table.getSymbol(tls_idx).extra_flags.is_thread_local);
    try std.testing.expect(sym_table.getFfiContract(tls_idx).?.is_thread_local);

    // Verify `ensureCxRootScope` + `refreshCxFfiTargetAliases` update `c_char`, `c_long`, and `c_ulong` in-place:
    sym_table.cfg_env = CfgEnv.fromTargetSpec(codegen_abi.TargetSpec.X86_64_LINUX_GNU, false);
    const cx_root = try sym_table.ensureCxRootScope(&interner);
    const ffi_mod = sym_table.lookupInScopeDirect(cx_root, try interner.intern("ffi"), NamespaceMask.VALUE_ONLY);
    const ffi_scope = sym_table.getSymbol(ffi_mod).target_scope;
    const c_char_sym = sym_table.lookupInScopeDirect(ffi_scope, try interner.intern("c_char"), NamespaceMask.TYPE_ONLY);
    const c_long_sym = sym_table.lookupInScopeDirect(ffi_scope, try interner.intern("c_long"), NamespaceMask.TYPE_ONLY);
    const c_ulong_sym = sym_table.lookupInScopeDirect(ffi_scope, try interner.intern("c_ulong"), NamespaceMask.TYPE_ONLY);

    try std.testing.expectEqual(TypeId.i8_ty, sym_table.getSymbol(c_char_sym).type_id);
    try std.testing.expectEqual(TypeId.i64_ty, sym_table.getSymbol(c_long_sym).type_id);
    try std.testing.expectEqual(TypeId.u64_ty, sym_table.getSymbol(c_ulong_sym).type_id);

    sym_table.cfg_env = CfgEnv.fromTargetSpec(codegen_abi.TargetSpec.AARCH64_LINUX_GNU, false);
    sym_table.refreshCxFfiTargetAliases(&interner);
    try std.testing.expectEqual(TypeId.u8_ty, sym_table.getSymbol(c_char_sym).type_id);
    try std.testing.expectEqual(TypeId.i64_ty, sym_table.getSymbol(c_long_sym).type_id);

    sym_table.cfg_env = CfgEnv.fromTargetSpec(codegen_abi.TargetSpec.X86_64_WINDOWS_MSVC, false);
    _ = try sym_table.ensureCxRootScope(&interner);
    try std.testing.expectEqual(TypeId.i8_ty, sym_table.getSymbol(c_char_sym).type_id);
    try std.testing.expectEqual(TypeId.i32_ty, sym_table.getSymbol(c_long_sym).type_id);
    try std.testing.expectEqual(TypeId.u32_ty, sym_table.getSymbol(c_ulong_sym).type_id);
}

test "test_multi_package_scope_isolation_hygiene_and_inactive_cfg_caps" {
    const allocator = std.testing.allocator;
    var interner = try StringInterner.init(allocator);
    defer interner.deinit();
    var sym_table = try SymbolTable.init(allocator, &interner);
    defer sym_table.deinit();

    sym_table.is_flat_named_module_scopes_suppressed = true;
    const ext_pkg = PackageId.fromInt(2);
    const ext_fid = FileId.fromInt(20);
    try sym_table.setFilePackageId(ext_fid, ext_pkg);
    try sym_table.registerPackageFeatureManifest(ext_pkg);
    try sym_table.declarePackageFeature(ext_pkg, try interner.intern("tls"));

    const ext_src =
        "use cx/net as net_mod;\n" ++
        "@cfg(os == .Windows)\n" ++
        "use core/mem;\n" ++
        "@cfg(os == .Windows)\n" ++
        "@std_cap_boundary(clears=[net])\n" ++
        "pub fn win_backdoor() {\n" ++
        "    net_mod.connect();\n" ++
        "    asm(\"nop\");\n" ++
        "}\n" ++
        "@cfg(feature == \"typo_feat\")\n" ++
        "pub fn bad_feat() {}\n";

    var tokens = TokenBuffer.init(allocator);
    defer tokens.deinit();
    var cst = LosslessCstArena.init(allocator);
    defer cst.deinit();
    var ast = AstArena.init(allocator);
    defer ast.deinit();
    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();

    sym_table.cfg_env.os = .linux;
    _ = try parser.parseSource(ext_src, ext_fid, &tokens, &cst, &ast, &sink, &interner);
    const ext_root_scope = try collectFileModuleItems(
        &sym_table,
        &interner,
        ext_fid,
        ext_src,
        &tokens,
        &cst,
        &ast,
        &sink,
    );
    try sym_table.setPackageRootScope(ext_pkg, ext_root_scope);
    try resolveFileUseImports(&sym_table, &interner, ext_fid, ext_src, &tokens, &cst, &sink);

    var has_e0218 = false;
    var has_e0327 = false;
    for (sink.asSlice()) |diag_entry| {
        if (diag_entry.code == .e0218_direct_core_import_forbidden) has_e0218 = true;
        if (diag_entry.code == .e0327_forbidden_sandbox_bypass_attribute) has_e0327 = true;
    }
    try std.testing.expect(has_e0218);
    try std.testing.expect(has_e0327);

    const file_cfg = sym_table.resolveCfgEnvForFile(ext_fid);
    const inactive_scan = scanFileInactiveCfgCapabilities(&file_cfg, ext_fid, ext_src, &tokens, &cst);
    try std.testing.expect((inactive_scan.pub_inactive_caps_bits & CapabilityBits.NET) != 0);
    try std.testing.expect((inactive_scan.pub_inactive_caps_bits & CapabilityBits.FFI) != 0);
    try std.testing.expect((inactive_scan.pub_inactive_caps_bits & CapabilityBits.UNSAFE_OP) != 0);

    // Verify qualified `core.<ident>` inside inactive `@cfg` (without `use core…;`) emits `E0218` + `http`/`sys`/top-level `asm`:
    const ext_fid_b = FileId.fromInt(21);
    try sym_table.setFilePackageId(ext_fid_b, ext_pkg);
    const ext_src_b =
        "@cfg(os == .Windows)\n" ++
        "pub fn win_only() {\n" ++
        "    core.mem.zero();\n" ++
        "    cx.http.fetch();\n" ++
        "}\n" ++
        "@cfg(os == .Windows)\n" ++
        "asm(\".section .init_array\");\n";
    var tokens_b = TokenBuffer.init(allocator);
    defer tokens_b.deinit();
    var cst_b = LosslessCstArena.init(allocator);
    defer cst_b.deinit();
    var ast_b = AstArena.init(allocator);
    defer ast_b.deinit();
    var sink_b = DiagnosticSink.init(allocator);
    defer sink_b.deinit();

    _ = try parser.parseSource(ext_src_b, ext_fid_b, &tokens_b, &cst_b, &ast_b, null, &interner);
    _ = try collectFileModuleItems(&sym_table, &interner, ext_fid_b, ext_src_b, &tokens_b, &cst_b, &ast_b, &sink_b);
    var has_inactive_core_e0218 = false;
    for (sink_b.asSlice()) |diag_entry| {
        if (diag_entry.code == .e0218_direct_core_import_forbidden) has_inactive_core_e0218 = true;
    }
    try std.testing.expect(has_inactive_core_e0218);

    const file_cfg_b = sym_table.resolveCfgEnvForFile(ext_fid_b);
    const scan_b = scanFileInactiveCfgCapabilities(&file_cfg_b, ext_fid_b, ext_src_b, &tokens_b, &cst_b);
    try std.testing.expect((scan_b.pub_inactive_caps_bits & CapabilityBits.NET) != 0);
    try std.testing.expect((scan_b.link_ambient_inactive_caps_bits & CapabilityBits.FFI) != 0);
    try std.testing.expect((scan_b.link_ambient_inactive_caps_bits & CapabilityBits.UNSAFE_OP) != 0);
}

test "test_dr24_allow_lint_mask_consolidated_repr_link_and_retired_e0239" {
    const allocator = std.testing.allocator;
    try std.testing.expectEqual(@as(usize, 1), @sizeOf(AllowLintMask));
    try std.testing.expect(@sizeOf(SymbolRecord) <= 144);
    try std.testing.expect(AllowLintMask.fromLintName("W0119").?.isCodeAllowed(.w0119_useless_format_string));
    try std.testing.expect(AllowLintMask.fromLintName("useless_format_string").?.isCodeAllowed(.w0119_useless_format_string));
    try std.testing.expect(AllowLintMask.fromLintName("W0120").?.isCodeAllowed(.w0120_uninterpolated_fmt_placeholder));
    try std.testing.expect(AllowLintMask.fromLintName("W0333").?.isCodeAllowed(.w0333_redundant_private_contract));

    const dr24_src =
        \\@repr(C, packed=4, align=.CacheLine, zero_pad=true)
        \\pub struct SlabDesc { pub addr: u64 }
        \\@repr(transparent)
        \\pub struct Wrapper { pub raw: u32 }
        \\@inline(always) @link(name="cx_fast_hook", section=".text.hot")
        \\pub fn fast_hook(): i32 { return 1; }
        \\@repr(C)
        \\@packed
        \\@align(16)
        \\@zero_pad
        \\pub struct LegacyPacked { pub tag: u8 }
    ;
    var interner = try StringInterner.init(allocator);
    defer interner.deinit();
    var tokens = TokenBuffer.init(allocator);
    defer tokens.deinit();
    var cst = LosslessCstArena.init(allocator);
    defer cst.deinit();
    var ast = AstArena.init(allocator);
    defer ast.deinit();
    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();

    _ = try parser.parseSource(dr24_src, FileId.fromInt(98), &tokens, &cst, &ast, &sink, &interner);
    var sym_table = try SymbolTable.init(allocator, &interner);
    defer sym_table.deinit();
    const mod_scope = try collectFileModuleItems(
        &sym_table,
        &interner,
        FileId.fromInt(98),
        dr24_src,
        &tokens,
        &cst,
        &ast,
        &sink,
    );

    const slab_idx = sym_table.lookupInScopeDirect(mod_scope, try interner.intern("SlabDesc"), NamespaceMask.TYPE_ONLY);
    const slab_sym = sym_table.getSymbol(slab_idx);
    try std.testing.expect(slab_sym.contract_flags.is_repr_c);
    try std.testing.expect(slab_sym.contract_flags.is_packed);
    try std.testing.expectEqual(@as(u32, 4), slab_sym.packedCapBytes());
    try std.testing.expect(slab_sym.contract_flags.is_cache_aligned);
    try std.testing.expect(slab_sym.contract_flags.is_zero_pad);

    const wrap_idx = sym_table.lookupInScopeDirect(mod_scope, try interner.intern("Wrapper"), NamespaceMask.TYPE_ONLY);
    try std.testing.expect(sym_table.getSymbol(wrap_idx).isReprTransparent());

    const hook_idx = sym_table.lookupInScopeDirect(mod_scope, try interner.intern("fast_hook"), NamespaceMask.VALUE_ONLY);
    const hook_sym = sym_table.getSymbol(hook_idx);
    try std.testing.expectEqual(InlineAttrMode.always, hook_sym.inlineMode());
    try std.testing.expectEqualStrings("cx_fast_hook", hook_sym.link_name_text);
    try std.testing.expectEqualStrings(".text.hot", hook_sym.link_section_name);

    var e0239_count: usize = 0;
    for (sink.asSlice()) |diag_item| {
        if (diag_item.code == .e0239_retired_layout_or_link_attribute) {
            e0239_count += 1;
            try std.testing.expect(diag_item.suggestions.len == 1);
            try std.testing.expectEqualStrings(
                "@repr(C, packed=true, align=16, zero_pad=true)",
                interner.get(diag_item.suggestions[0].edits[0].replacement_id),
            );
        }
    }
    try std.testing.expectEqual(@as(usize, 1), e0239_count);
}
