//! Fault-Tolerant Incremental Parser & Lossless CST-to-AST Lowerer
//!
//! Implements the explicit-stack `LL(k)` recursive-descent and 14-tier Pratt precedence-climbing
//! parser for the CoreX surface grammar (`DR-03`, `DR-21`–`DR-24`, `DR-26`, `DR-29`–`DR-32`),
//! producing a pre-order `LosslessCstArena` and lowered Structure-of-Arrays `AstArena` in one pass.
//!
//! Enforces `MAX_PARSE_DEPTH` (`512`, `E0203`), $O(1)$ 128-bit `TokenSet128` anchor synchronization
//! (`E0201`, `E0202`), cross-namespace casing recovery with in-place `W0201` autofixes, `DR-22`–`DR-32`
//! syntax canonicalization diagnostics (`E0219`–`E0264`), mid-keystroke IDE completion nodes
//! (`incomplete_member_access`, `incomplete_call`, `type_hole`), and $O(K)$ top-level item incremental
//! re-parsing (`reparseIncremental`, `DR-12` Sections 1–2).

const std = @import("std");
const mem_foundation = @import("mem_foundation.zig");
const syntax_arenas = @import("syntax_arenas.zig");
const lexer = @import("lexer.zig");
const vfs_sourcemap = @import("vfs_sourcemap.zig");
const diagnostic = @import("diag/diagnostic.zig");
const lint_filter = @import("lint_filter.zig");

const FileId = mem_foundation.FileId;
const Span = mem_foundation.Span;
const StringInterner = mem_foundation.StringInterner;
const TokenIndex = mem_foundation.TokenIndex;
const CstNodeIndex = mem_foundation.CstNodeIndex;
const NodeIndex = mem_foundation.NodeIndex;
const ExtraIndex = mem_foundation.ExtraIndex;
const PackedOperand = mem_foundation.PackedOperand;

const TokenKind = syntax_arenas.TokenKind;
const TokenFlags = syntax_arenas.TokenFlags;
const TokenRecord = syntax_arenas.TokenRecord;
const TriviaPiece = syntax_arenas.TriviaPiece;
const TokenBuffer = syntax_arenas.TokenBuffer;
const CstNodeKind = syntax_arenas.CstNodeKind;
const CstNodeFlags = syntax_arenas.CstNodeFlags;
const CstNodeRecord = syntax_arenas.CstNodeRecord;
const ParseStateKind = syntax_arenas.ParseStateKind;
const ParseState = syntax_arenas.ParseState;
const LosslessCstArena = syntax_arenas.LosslessCstArena;
const AstTag = syntax_arenas.AstTag;
const AstNode = syntax_arenas.AstNode;
const AstArena = syntax_arenas.AstArena;
const ExternVisibility = syntax_arenas.ExternVisibility;
const ExternBlockFlags = syntax_arenas.ExternBlockFlags;
const ExternStaticFlags = syntax_arenas.ExternStaticFlags;
const MAX_PARSE_DEPTH: u32 = @intCast(syntax_arenas.MAX_PARSE_DEPTH);

const IdentifierCase = lexer.IdentifierCase;
const DiagnosticCode = diagnostic.DiagnosticCode;
const DiagnosticSink = diagnostic.DiagnosticSink;
const LabeledSpan = diagnostic.LabeledSpan;
const SuggestedFix = diagnostic.SuggestedFix;
const TextEdit = diagnostic.TextEdit;
const LintSettings = lint_filter.LintSettings;
const RawLintCandidate = lint_filter.RawLintCandidate;

// ---------------------------------------- TYPES ----------------------------------------

// --------------------- Token Sets & Edits ---------------------

/// 128-bit bitset indexing all 123 `TokenKind` variants (`0..122`) for $O(1)$ membership queries.
pub const TokenSet128 = struct {
    /// Underlying 128-bit bitmask where bit `@intFromEnum(kind)` encodes presence.
    mask: u128 = 0,

    /// Canonical empty token bitset constant.
    pub const EMPTY: TokenSet128 = .{ .mask = 0 };

    /// Constructs a `TokenSet128` containing a single `TokenKind`.
    pub inline fn initOne(kind: TokenKind) TokenSet128 {
        return .{ .mask = @as(u128, 1) << @intCast(@backingInt(kind)) };
    }

    /// Constructs a `TokenSet128` containing all token kinds in `kinds`.
    pub fn initMany(kinds: []const TokenKind) TokenSet128 {
        var combined_mask: u128 = 0;
        for (kinds) |kind_item| {
            combined_mask |= @as(u128, 1) << @intCast(@backingInt(kind_item));
        }
        return .{ .mask = combined_mask };
    }

    /// Returns `true` if `kind` is a member of `self` in $O(1)$ time.
    pub inline fn contains(self: TokenSet128, kind: TokenKind) bool {
        return ((self.mask >> @as(u7, @intCast(@backingInt(kind)))) & 1) != 0;
    }

    /// Returns the bitwise union (`self | other`) of two token sets.
    pub inline fn unionWith(self: TokenSet128, other: TokenSet128) TokenSet128 {
        return .{ .mask = self.mask | other.mask };
    }

    /// Returns the set difference (`self & ~other`) removing all tokens in `other`.
    pub inline fn without(self: TokenSet128, other: TokenSet128) TokenSet128 {
        return .{ .mask = self.mask & ~other.mask };
    }
};

/// 12-byte half-open source byte edit window describing a text modification for `reparseIncremental`.
pub const EditRange = extern struct {
    /// Inclusive starting byte offset of the edit in both the old and new source buffers.
    start_byte: u32,
    /// Exclusive ending byte offset of the replaced region in the old source buffer.
    old_end_byte: u32,
    /// Exclusive ending byte offset of the inserted region in the new source buffer.
    new_end_byte: u32,

    /// Returns the byte length removed from the old source buffer (`old_end_byte -| start_byte`).
    pub inline fn countOldBytes(self: EditRange) u32 {
        return self.old_end_byte -| self.start_byte;
    }

    /// Returns the byte length inserted into the new source buffer (`new_end_byte -| start_byte`).
    pub inline fn countNewBytes(self: EditRange) u32 {
        return self.new_end_byte -| self.start_byte;
    }
};

/// Telemetry and reuse metrics returned by `reparseIncremental` (`DR-12` Section 2).
pub const IncrementalReparseStats = struct {
    /// Number of untouched top-level prefix items `[0 .. p)` reused without re-lexing or re-parsing.
    reused_prefix_items: u32 = 0,
    /// Number of top-level items re-parsed within the modified window.
    reparsed_items: u32 = 0,
    /// Number of untouched top-level suffix items `[s .. K)` reused with shifted token/byte offsets.
    reused_suffix_items: u32 = 0,
    /// `true` if the incremental window splice succeeded without falling back to a full scratch parse.
    is_fast_splice: bool = false,
};

// ------------------- Parser State & Options -------------------

/// Configurable resource caps and lint toggles for `Parser`.
pub const ParserOptions = struct {
    /// Maximum explicit parser state stack depth before emitting `E0203` (`<= MAX_PARSE_DEPTH`).
    max_depth: usize = syntax_arenas.MAX_PARSE_DEPTH,
    /// When `true`, emits `W0201` warnings with `.machine_applicable` autofixes on casing mismatches.
    is_casing_warning_enabled: bool = true,
    /// When `true`, includes top-level `test` and `bench` declarations in `root`'s AST item slice.
    is_including_tests: bool = true,
    /// Effective `[lint.settings]` configuration for `W0203` (`allowed-ident-names`).
    lint_settings: LintSettings = .{},
    /// Optional collector receiving 24-byte `RawLintCandidate`s (`CompilerDb` mode) instead of direct `DiagnosticSink` warnings.
    raw_lint_candidates_out: ?*std.ArrayListUnmanaged(RawLintCandidate) = null,
    /// `true` when parsing a synthetic `@c_import` header buffer where C identifiers and signatures are lint-exempt.
    is_c_import_virtual: bool = false,
    /// When `true`, halts parsing immediately after a file-top `@cfg(expr);` directive (`<= 11` tokens, `DR-30`).
    stop_after_file_cfg: bool = false,
    /// Optional opaque evaluation context passed to `file_cfg_eval_fn`.
    file_cfg_eval_ctx: ?*const anyopaque = null,
    /// Optional callback evaluating file-top `@cfg(expr);`; returning `false` triggers Early Cutoff (`DR-30`).
    file_cfg_eval_fn: ?*const fn (
        ctx: ?*const anyopaque,
        ast: *const AstArena,
        tokens: *const TokenBuffer,
        source: []const u8,
        pred_node: NodeIndex,
    ) bool = null,
};

/// Canonical alias for `ParserOptions`.
pub const ParseOptions = ParserOptions;

/// Pratt infix binding power pair `(left_bp, right_bp)` and non-associativity flag (`DR-03` Section 5.3).
const InfixBindingPower = struct {
    /// Left binding power checked against `min_bp` before consuming the operator.
    left_bp: u8,
    /// Right binding power passed as `min_bp` when parsing the right-hand operand.
    right_bp: u8,
    /// `true` for relational (`==`, `!=`, `<`, `<=`, `>`, `>=`), `is`, and range (`..`, `..=`) operators.
    is_non_associative: bool = false,
};

/// Controls whether `parseTypeWithMode` consumes trailing `is Pattern` / `where Expr` refinements.
const TypeRefinementMode = enum(u8) {
    /// Do not consume trailing `is` or `where` (used after `as` and inside `type` / `where` headers).
    none = 0,
    /// Consume trailing `is Pattern` only, leaving `where` for item-level `WhereClause`s.
    is_only = 1,
    /// Consume trailing `is Pattern` or `where Expr` into a `.refined_type` CST node.
    all = 2,
};

/// Top-level item CST and token boundary metadata used during `reparseIncremental` window discovery.
const TopLevelItemWindow = struct {
    /// Starting `CstNodeIndex` of this top-level item inside `LosslessCstArena.nodes`.
    cst_start: u32,
    /// Pre-order CST `subtree_size` of this top-level item.
    cst_len: u32,
    /// Inclusive first `TokenIndex` belonging to this item.
    first_token: u32,
    /// Exclusive ending `TokenIndex` (the `first_token` of the next sibling item or `.eof`).
    end_token: u32,
    /// Inclusive earliest byte offset of this item (including its first token's leading trivia).
    start_byte: u32,
    /// Exclusive ending byte offset of this item (where the next sibling's leading trivia begins).
    end_byte: u32,
};

/// Contiguous outer `.attribute` CST range attached to a parsed declaration header.
const ParsedAttrSlice = struct {
    /// Starting `CstNodeIndex` of the first `.attribute` CST node (`CstNodeIndex.none.asInt()` when `attr_len == 0`).
    attr_start: u32 = std.math.maxInt(u32),
    /// Total number of `.attribute` CST subtrees parsed on the declaration header.
    attr_len: u32 = 0,
};

/// Borrowed structural view over an inline package `use "<spec>" as <alias>;` item (`DR-11` §2.1).
pub const InlineUseDeclView = struct {
    /// AST `.use_decl` node index (`NodeIndex.none` when extracted directly from CST).
    ast_node: NodeIndex = .none,
    /// Enclosing `.use_item` CST node index.
    item_cst: CstNodeIndex = .none,
    /// `.string_lit` token carrying the quoted package specifier.
    spec_token: TokenIndex,
    /// Unquoted dependency specifier slice (`<pkg>@<req>`, `https://…`, `git+…`, `./…`).
    unquoted_spec: []const u8,
    /// Identifier token carrying the `<snake_alias>` package binding (`TokenIndex.none` on missing alias).
    alias_token: TokenIndex,
    /// Borrowed `<snake_alias>` identifier slice (`""` when `alias_token` is missing).
    alias_slice: []const u8,
    /// Byte span of `spec_token`.
    spec_span: Span,
    /// Byte span of `alias_token` (or `spec_span` when `alias_token` is missing).
    alias_span: Span,
    /// Byte span covering the full `.use_item` declaration.
    decl_span: Span,
    /// `true` when the `.use_item` carries a `pub` visibility modifier.
    is_pub: bool = false,
};

/// Retired `DR-22` parameter or call-site mode identifier classified via $O(1)$ static lookup (`E0221`).
const RetiredParamModeKind = enum(u8) {
    /// Retired `inout` exclusive borrow convention (`&mut`).
    inout,
    /// Retired leading `out` out-parameter convention (`&out`).
    out,
    /// Retired `ref` / `ref mut` borrow convention (`&` / `&mut`).
    ref,
    /// Retired `set` out-parameter convention (`&out`).
    set,
    /// Retired `sink` ownership transfer convention (`own`).
    sink,
    /// Retired post-colon `yielded` convention (`&mut`).
    yielded,
};

// --------------------------------------- CONSTS ----------------------------------------

/// Hard upper bound on non-mutating `LL(k)` token lookahead steps (`DR-21` Section 1.5).
pub const MAX_TYPE_LOOKAHEAD: usize = 64;

/// Maximum byte length of an unquoted inline `use "<spec>" as <alias>;` package specifier.
pub const MAX_INLINE_USE_SPEC_BYTES: usize = 512;

/// Reserved identifiers forbidden as inline package import aliases (`E0013`, `DR-11` §2.1).
pub const RESERVED_INLINE_USE_ALIAS_MAP = std.StaticStringMap(void).initComptime(.{
    .{ "Self", {} },
    .{ "_", {} },
    .{ "core", {} },
    .{ "cx", {} },
    .{ "pkg", {} },
    .{ "self", {} },
    .{ "std", {} },
    .{ "super", {} },
});

/// Canonical C ABI primitive type alias identifiers exempted from `W0201` `PascalCase` checks (`DR-10` §2.1).
pub const CANONICAL_C_TYPE_ALIASES = std.StaticStringMap(void).initComptime(.{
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

/// $O(1)$ static lookup map of retired `DR-22` parameter and call-site mode identifiers (`E0221`).
const RETIRED_PARAM_MODE_MAP = std.StaticStringMap(RetiredParamModeKind).initComptime(.{
    .{ "inout", .inout },
    .{ "out", .out },
    .{ "ref", .ref },
    .{ "set", .set },
    .{ "sink", .sink },
    .{ "yielded", .yielded },
});

/// $O(1)$ static lookup map of foreign chained-conditional keywords (`ADR-23C`, `E0233`).
const FOREIGN_ELIF_KEYWORD_MAP = std.StaticStringMap(void).initComptime(.{
    .{ "elif", {} },
    .{ "elseif", {} },
    .{ "elsif", {} },
});

/// $O(1)$ static lookup map of foreign prefix type modifiers recognized by `E0236` missing-`:` recovery.
const FOREIGN_TYPE_PREFIX_MODIFIER_MAP = std.StaticStringMap(void).initComptime(.{
    .{ "any", {} },
    .{ "distinct", {} },
    .{ "dyn", {} },
});

/// $O(1)$ static lookup map of foreign lowercase scalar names recognized by `E0236` missing-`:` recovery.
const FOREIGN_LOWERCASE_SCALAR_MAP = std.StaticStringMap(void).initComptime(.{
    .{ "double", {} },
    .{ "float", {} },
    .{ "int", {} },
    .{ "string", {} },
    .{ "uint", {} },
});

// -------------------- Synchronization Sets --------------------

/// Tokens that can legally begin a top-level `Item` after optional attributes and `pub`.
pub const ITEM_STARTER_SET: TokenSet128 = TokenSet128.initMany(&.{
    .at,
    .kw_pub,
    .kw_use,
    .kw_const,
    .kw_type,
    .kw_struct,
    .kw_bit_field,
    .kw_enum,
    .kw_union,
    .kw_trait,
    .kw_impl,
    .kw_comptime,
    .kw_subscript,
    .kw_async,
    .kw_unsafe,
    .kw_extern,
    .kw_fn,
});
/// Tokens that can legally begin a statement inside a `Block`.
pub const STMT_STARTER_SET: TokenSet128 = TokenSet128.initMany(&.{
    .semi,
    .at,
    .caret,
    .kw_let,
    .kw_var,
    .kw_defer,
    .kw_errdefer,
    .kw_return,
    .kw_break,
    .kw_continue,
    .kw_yield,
    .kw_unreachable,
    .kw_for,
    .kw_while,
    .kw_loop,
    .kw_with,
    .kw_if,
    .kw_match,
    .kw_comptime,
});
/// Tokens that can legally begin a `Type` expression (`DR-29` & `DR-31`).
pub const TYPE_STARTER_SET: TokenSet128 = TokenSet128.initMany(&.{
    .prim_type,
    .kw_self_type,
    .amp,
    .star,
    .kw_own,
    .tilde,
    .lbracket,
    .lparen,
    .pipe,
    .pipepipe,
    .at,
    .kw_async,
    .kw_unsafe,
    .kw_extern,
    .kw_fn,
    .ident,
    .type_ident,
    .const_ident,
});
/// Tokens (excluding `.lbrace`) that can begin a prefix or primary expression (`DR-32` Section 2.1).
pub const EXPR_STARTER_NO_LBRACE_SET: TokenSet128 = TokenSet128.initMany(&.{
    .minus,
    .minus_percent,
    .bang,
    .kw_not,
    .tilde,
    .star,
    .amp,
    .kw_own,
    .caret,
    .dotdot,
    .dotdoteq,
    .int_lit,
    .float_lit,
    .string_lit,
    .char_lit,
    .byte_lit,
    .byte_string_lit,
    .fmt_string_lit,
    .kw_true,
    .kw_false,
    .dollar,
    .underscore,
    .ident,
    .type_ident,
    .const_ident,
    .kw_self_val,
    .kw_self_type,
    .kw_context,
    .prim_type,
    .at,
    .dot,
    .lparen,
    .lbracket,
    .pipe,
    .pipepipe,
    .kw_if,
    .kw_match,
    .kw_for,
    .kw_while,
    .kw_loop,
    .kw_with,
    .kw_return,
    .kw_break,
    .kw_continue,
    .kw_unreachable,
    .kw_comptime,
    .kw_unsafe,
    .kw_async,
});
/// Consume-anchor set for top-level `Item` recovery (`DR-12` Section 2.2 Deliverable 2A).
pub const ITEM_CONSUME_SET: TokenSet128 = TokenSet128.initMany(&.{.semi});
/// Stop-before anchor set for top-level `Item` recovery (`DR-12` Section 2.2 Deliverable 2A).
pub const ITEM_STOP_SET: TokenSet128 = ITEM_STARTER_SET.unionWith(TokenSet128.initMany(&.{
    .rbrace,
    .eof,
}));
/// Consume-anchor set for `struct`, `union`, and `bit_field` member loops.
pub const STRUCT_FIELD_CONSUME_SET: TokenSet128 = TokenSet128.initMany(&.{ .comma, .semi });
/// Stop-before anchor set for `struct`, `union`, and `bit_field` member loops.
pub const STRUCT_FIELD_STOP_SET: TokenSet128 = TokenSet128.initMany(&.{
    .rbrace,
    .at,
    .kw_pub,
    .underscore,
    .ident,
    .type_ident,
    .const_ident,
    .eof,
}).unionWith(ITEM_STARTER_SET);
/// Consume-anchor set for `enum` variant declaration loops.
pub const ENUM_VARIANT_CONSUME_SET: TokenSet128 = TokenSet128.initMany(&.{ .comma, .semi });
/// Stop-before anchor set for `enum` variant declaration loops.
pub const ENUM_VARIANT_STOP_SET: TokenSet128 = TokenSet128.initMany(&.{
    .rbrace,
    .at,
    .type_ident,
    .ident,
    .const_ident,
    .eof,
}).unionWith(ITEM_STARTER_SET);
/// Stop-before anchor set for `trait` and `impl` member declaration loops.
pub const MEMBER_STOP_SET: TokenSet128 = TokenSet128.initMany(&.{
    .rbrace,
    .at,
    .kw_pub,
    .kw_type,
    .kw_const,
    .kw_comptime,
    .kw_subscript,
    .kw_async,
    .kw_unsafe,
    .kw_extern,
    .kw_fn,
    .eof,
});
/// Stop-before anchor set for `extern` block member declaration loops.
pub const EXTERN_MEMBER_STOP_SET: TokenSet128 = TokenSet128.initMany(&.{
    .rbrace,
    .at,
    .kw_pub,
    .kw_let,
    .kw_var,
    .kw_const,
    .kw_unsafe,
    .kw_extern,
    .kw_fn,
    .eof,
});
/// Consume-anchor set for function parameter lists.
pub const PARAM_CONSUME_SET: TokenSet128 = TokenSet128.initMany(&.{.comma});
/// Stop-before anchor set for function parameter lists.
pub const PARAM_STOP_SET: TokenSet128 = TokenSet128.initMany(&.{
    .rparen,
    .colon,
    .fat_arrow,
    .kw_where,
    .eq,
    .lbrace,
    .semi,
    .slash,
    .star,
    .dotdotdot,
    .kw_var,
    .kw_comptime,
    .kw_mut,
    .kw_own,
    .amp,
    .kw_self_val,
    .ident,
    .underscore,
    .eof,
});
/// Stop-before anchor set for generic `[TypeParams]` and `[TypeArgs]` lists.
pub const TYPE_ARG_STOP_SET: TokenSet128 = TokenSet128.initMany(&.{
    .rbracket,
    .lparen,
    .lbrace,
    .colon,
    .fat_arrow,
    .eq,
    .semi,
    .kw_where,
    .rbrace,
    .rparen,
    .eof,
});
/// Consume-anchor set for `Block` statement loops.
pub const BLOCK_STMT_CONSUME_SET: TokenSet128 = TokenSet128.initMany(&.{.semi});
/// Stop-before anchor set for `Block` statement loops.
pub const BLOCK_STMT_STOP_SET: TokenSet128 = STMT_STARTER_SET.unionWith(TokenSet128.initMany(&.{
    .rbrace,
    .eof,
}));
/// Stop-before anchor set for local `let` / `var` initializer expressions.
pub const LOCAL_INIT_STOP_SET: TokenSet128 = STMT_STARTER_SET.unionWith(TokenSet128.initMany(&.{
    .kw_else,
    .rbrace,
    .eof,
}));
/// Consume-anchor set for `match` arm loops.
pub const MATCH_ARM_CONSUME_SET: TokenSet128 = TokenSet128.initMany(&.{.comma});
/// Stop-before anchor set for `match` arm loops.
pub const MATCH_ARM_STOP_SET: TokenSet128 = TokenSet128.initMany(&.{
    .rbrace,
    .at,
    .fat_arrow,
    .underscore,
    .dot,
    .dotdot,
    .dotdoteq,
    .minus,
    .amp,
    .kw_var,
    .kw_mut,
    .kw_own,
    .type_ident,
    .const_ident,
    .ident,
    .int_lit,
    .float_lit,
    .string_lit,
    .char_lit,
    .byte_lit,
    .byte_string_lit,
    .fmt_string_lit,
    .kw_true,
    .kw_false,
    .lparen,
    .lbracket,
    .eof,
});
/// Stop-before anchor set for Pratt expressions and postfix call argument lists.
pub const EXPR_SYNC_STOP_SET: TokenSet128 = TokenSet128.initMany(&.{
    .comma,
    .rparen,
    .rbracket,
    .rbrace,
    .semi,
    .colon,
    .fat_arrow,
    .kw_orelse,
    .kw_catch,
    .eof,
}).unionWith(STMT_STARTER_SET);
/// Bitset of all 17 statement-level assignment operators (`=`, `+=`..`>>=`, `+%=`..`*|=`, `DR-26` `ADR-26B.2`).
pub const ASSIGN_OP_SET: TokenSet128 = TokenSet128.initMany(&.{
    .eq,
    .plus_eq,
    .minus_eq,
    .star_eq,
    .slash_eq,
    .percent_eq,
    .amp_eq,
    .pipe_eq,
    .caret_eq,
    .shl_eq,
    .shr_eq,
    .plus_percent_eq,
    .minus_percent_eq,
    .star_percent_eq,
    .plus_pipe_eq,
    .minus_pipe_eq,
    .star_pipe_eq,
});
/// Bitset of all 6 non-associative relational and equality operators (`==`, `!=`, `<`, `<=`, `>`, `>=`).
pub const RELATIONAL_OP_SET: TokenSet128 = TokenSet128.initMany(&.{
    .eqeq,
    .bang_eq,
    .lt,
    .le,
    .gt,
    .ge,
});
/// Bitset of non-associative range operators (`..`, `..=`).
pub const RANGE_OP_SET: TokenSet128 = TokenSet128.initMany(&.{
    .dotdot,
    .dotdoteq,
});

// -------------------------------------- INTERNALS --------------------------------------

// ------------------- Pratt & Token Helpers --------------------

/// Returns `true` if `record` is a zero-length synthesized trivia carrier token (`!has_lexer_error`).
inline fn isCarrierToken(record: TokenRecord) bool {
    return record.kind == .invalid_token and record.flags.is_synthesized and !record.flags.has_lexer_error;
}

/// Returns `true` if `kind` belongs to one of the three cased identifier categories.
inline fn isIdentifierKind(kind: TokenKind) bool {
    return kind == .ident or kind == .type_ident or kind == .const_ident;
}

/// Returns `true` if `kind` is a `snake_case` identifier, primitive type name, or lowercase keyword module segment.
inline fn isIdentOrModuleSegment(kind: TokenKind) bool {
    return kind == .ident or kind == .prim_type or (isKeywordKind(kind) and kind != .kw_self_type);
}

/// Returns `true` if `kind` is one of the 49 language keywords (`0..48`).
inline fn isKeywordKind(kind: TokenKind) bool {
    return @backingInt(kind) <= @backingInt(TokenKind.kw_self_type);
}

/// Returns `true` if `kind` can begin an expression under the active `is_struct_lit_allowed` guard.
inline fn isExprStart(kind: TokenKind, is_struct_lit_allowed: bool) bool {
    if (kind == .lbrace) return is_struct_lit_allowed;
    return EXPR_STARTER_NO_LBRACE_SET.contains(kind);
}

/// Returns `true` if `kind` is one of the 17 assignment operators (`DR-26` & `DR-32` Tier 0).
inline fn isAssignOp(kind: TokenKind) bool {
    return ASSIGN_OP_SET.contains(kind);
}

/// Returns `true` if `kind` is a non-associative relational or equality operator (`DR-03` Tier 4).
inline fn isRelationalOp(kind: TokenKind) bool {
    return RELATIONAL_OP_SET.contains(kind);
}

/// Returns `true` if `kind` is a non-associative range constructor operator (`..` or `..=`, Tier 5).
inline fn isRangeOp(kind: TokenKind) bool {
    return RANGE_OP_SET.contains(kind);
}

/// Returns `true` if `kind` is a scalar or byte literal (`int`, `float`, `string`, `char`, `byte`, `bool`).
inline fn isLiteralToken(kind: TokenKind) bool {
    return switch (kind) {
        .int_lit,
        .float_lit,
        .string_lit,
        .char_lit,
        .byte_lit,
        .byte_string_lit,
        .kw_true,
        .kw_false,
        => true,
        else => false,
    };
}

/// Returns `true` if `byte_val` can continue an ASCII identifier (`[A-Za-z0-9_]`).
inline fn isAsciiIdentContinue(byte_val: u8) bool {
    return std.ascii.isAlphanumeric(byte_val) or byte_val == '_';
}

/// Extracts the inner unquoted slice of a plain single-line `.string_lit` lexeme (`null` on multiline or interpolated).
fn extractSingleLineUnquotedSpec(lexeme: []const u8) ?[]const u8 {
    if (lexeme.len < 2) return null;
    if (std.mem.startsWith(u8, lexeme, "\"\"\"")) return null;
    if (lexeme[0] == 'r') {
        var hash_count: usize = 0;
        var idx: usize = 1;
        while (idx < lexeme.len and lexeme[idx] == '#') : (idx += 1) {
            hash_count += 1;
        }
        if (idx >= lexeme.len or lexeme[idx] != '"') return null;
        if (std.mem.startsWith(u8, lexeme[idx..], "\"\"\"")) return null;
        const suffix_len = 1 + hash_count;
        if (lexeme.len < idx + 1 + suffix_len) return null;
        const close_pos = lexeme.len - suffix_len;
        if (lexeme[close_pos] != '"') return null;
        const inner_raw = lexeme[idx + 1 .. close_pos];
        if (std.mem.indexOfAny(u8, inner_raw, "\r\n") != null) return null;
        return inner_raw;
    }
    if (lexeme[0] != '"' or lexeme[lexeme.len - 1] != '"') return null;
    const inner_slice = lexeme[1 .. lexeme.len - 1];
    var i: usize = 0;
    while (i < inner_slice.len) : (i += 1) {
        const byte_val = inner_slice[i];
        if (byte_val == '\n' or byte_val == '\r' or byte_val == 0) return null;
        if (byte_val == '\\') {
            if (i + 1 >= inner_slice.len) return null;
            i += 1;
            continue;
        }
    }
    return inner_slice;
}

/// Returns `true` if `subpath` is a non-empty `/`-separated sequence of `snake_case` module segments (`DR-30`).
fn isValidInlineSubpath(subpath: []const u8) bool {
    if (subpath.len == 0 or subpath[0] == '/' or subpath[subpath.len - 1] == '/') return false;
    var seg_iter = std.mem.splitScalar(u8, subpath, '/');
    while (seg_iter.next()) |seg| {
        if (seg.len == 0 or seg.len > 64) return false;
        if (std.mem.eql(u8, seg, "mod") or std.mem.eql(u8, seg, "index")) return false;
        if (!std.ascii.isLower(seg[0])) return false;
        var has_prev_underscore = false;
        for (seg) |byte_val| {
            if (byte_val == '_') {
                if (has_prev_underscore) return false;
                has_prev_underscore = true;
            } else if (std.ascii.isLower(byte_val) or std.ascii.isDigit(byte_val)) {
                has_prev_underscore = false;
            } else {
                return false;
            }
        }
    }
    return true;
}

/// Validates syntactic well-formedness of an unquoted inline `use "<spec>"` package specifier (`DR-11` §1.2 & `DR-30`).
pub fn isValidInlineUseSpec(raw_spec: []const u8) bool {
    if (raw_spec.len == 0 or raw_spec.len > MAX_INLINE_USE_SPEC_BYTES) return false;
    if (raw_spec[0] == ' ' or raw_spec[raw_spec.len - 1] == ' ') return false;
    for (raw_spec) |byte_val| {
        if (byte_val < 0x20 or byte_val == 0x7F or byte_val == '\\') return false;
    }

    // [1] Local relative directory paths (`./…` or `../…`):
    if (std.mem.startsWith(u8, raw_spec, "./") or std.mem.startsWith(u8, raw_spec, "../")) {
        if (std.mem.indexOfScalar(u8, raw_spec, ' ') != null) return false;
        return (if (std.mem.startsWith(u8, raw_spec, "./")) raw_spec[2..] else raw_spec[3..]).len > 0;
    }

    const split = vfs_sourcemap.splitInlinePackageSpecSubpath(raw_spec);
    if (raw_spec.len > split.base_spec.len and !isValidInlineSubpath(split.subpath)) return false;
    const base_spec = split.base_spec;

    // [2] Shorthand GitHub / GitLab repository specifiers (`github.com/<org>/<repo>[@<rev>][/<subpath>]`):
    if (std.mem.startsWith(u8, base_spec, "github.com/") or std.mem.startsWith(u8, base_spec, "gitlab.com/")) {
        if (std.mem.indexOfScalar(u8, base_spec, ' ') != null) return false;
        const after_host = base_spec["github.com/".len..];
        const repo_path = if (std.mem.lastIndexOfAny(u8, after_host, "@#")) |sep_pos| blk: {
            if (sep_pos == 0 or sep_pos + 1 >= after_host.len) return false;
            if (std.mem.indexOfScalar(u8, after_host[sep_pos + 1 ..], '/') != null) return false;
            break :blk after_host[0..sep_pos];
        } else after_host;
        const slash_pos = std.mem.indexOfScalar(u8, repo_path, '/') orelse return false;
        if (slash_pos == 0 or slash_pos + 1 >= repo_path.len) return false;
        return repo_path[repo_path.len - 1] != '/' and std.mem.indexOf(u8, repo_path, "//") == null;
    }

    // [3] Explicit Git / HTTPS URLs (`https://…`, `git+https://…`, `git+ssh://…`, `git+file://…`):
    const url_schemes = [_][]const u8{
        "https://",
        "git+https://",
        "git+ssh://",
        "git+file://",
    };
    for (url_schemes) |scheme| {
        if (std.mem.startsWith(u8, base_spec, scheme)) {
            if (std.mem.indexOfScalar(u8, base_spec, ' ') != null or base_spec[scheme.len..].len == 0) return false;
            if (std.mem.lastIndexOfAny(u8, base_spec, "@#")) |sep_idx| {
                if (!(std.mem.startsWith(u8, base_spec, "git+ssh://git@") and sep_idx < 16) and sep_idx >= scheme.len) {
                    if (sep_idx == scheme.len or sep_idx + 1 >= base_spec.len) return false;
                    if (std.mem.indexOfScalar(u8, base_spec[sep_idx + 1 ..], '/') != null) return false;
                }
            }
            return true;
        }
    }

    // [4] Registry specifier (`[registry:]<kebab>@<non_empty_ver>[/<subpath>]`):
    const stripped = if (std.mem.startsWith(u8, base_spec, "registry:")) base_spec[9..] else base_spec;
    const at_pos = std.mem.indexOfScalar(u8, stripped, '@') orelse return false;
    const pkg_part = stripped[0..at_pos];
    const ver_part = std.mem.trim(u8, stripped[at_pos + 1 ..], " ");
    if (ver_part.len == 0 or std.mem.indexOfScalar(u8, ver_part, '/') != null) return false;
    if (pkg_part.len == 0 or pkg_part.len > 64) return false;
    if (RESERVED_INLINE_USE_ALIAS_MAP.has(pkg_part) or lexer.KEYWORD_OR_PRIM_MAP.has(pkg_part)) return false;
    if (!std.ascii.isLower(pkg_part[0]) or pkg_part[pkg_part.len - 1] == '-') return false;

    var snake_buf: [64]u8 = undefined;
    var has_prev_dash = false;
    for (pkg_part, 0..) |pkg_ch, i| {
        if (pkg_ch == '-') {
            if (has_prev_dash) return false;
            has_prev_dash = true;
            snake_buf[i] = '_';
        } else if (std.ascii.isLower(pkg_ch) or std.ascii.isDigit(pkg_ch)) {
            has_prev_dash = false;
            snake_buf[i] = pkg_ch;
        } else {
            return false;
        }
    }
    const snake_view = snake_buf[0..pkg_part.len];
    return !RESERVED_INLINE_USE_ALIAS_MAP.has(snake_view) and !lexer.KEYWORD_OR_PRIM_MAP.has(snake_view);
}

/// Returns `true` if `kind` is an unambiguous place/value starter after contextual `&out` or `&raw`.
inline fn isUnambiguousAddrOperandStart(kind: TokenKind, next_after_lparen: TokenKind) bool {
    return switch (kind) {
        .ident, .type_ident, .const_ident, .kw_self_val, .star => true,
        .lparen => next_after_lparen != .rparen,
        else => false,
    };
}

/// Returns `true` if `kind` is a closing delimiter (`}`, `)`, `]`) or `.eof`.
inline fn isClosingDelimiter(kind: TokenKind) bool {
    return switch (kind) {
        .rbrace, .rparen, .rbracket, .eof => true,
        else => false,
    };
}

/// Returns `true` if `tag` is an unconditionally block-bodied expression (`.if_expr` depends on its `then` arm).
inline fn isBlockBodiedAstTag(tag: AstTag) bool {
    return switch (tag) {
        .block,
        .match_expr,
        .for_stmt,
        .while_stmt,
        .loop_expr,
        .with_expr,
        => true,
        else => false,
    };
}

/// Returns `true` if `slice` contains any retired comment (`/*`, `///`, `//!`) marker.
inline fn hasRetiredCommentMarker(slice: []const u8) bool {
    var idx: usize = 0;
    while (idx + 1 < slice.len) : (idx += 1) {
        if (slice[idx] == '/') {
            const next_byte = slice[idx + 1];
            if (next_byte == '*') return true;
            if (next_byte == '/' and idx + 2 < slice.len) {
                const third_byte = slice[idx + 2];
                if (third_byte == '!') return true;
                if (third_byte == '/' and
                    (idx + 3 >= slice.len or
                        (slice[idx + 3] != '/' and slice[idx + 3] != '|' and slice[idx + 3] != '#')))
                {
                    return true;
                }
            }
        }
    }
    return false;
}

/// Returns the right binding power (`26`) for unary prefix operators (`DR-32` Section 2.1 Tier 13).
inline fn getPrefixRightBindingPower(kind: TokenKind) ?u8 {
    return switch (kind) {
        .minus,
        .minus_percent,
        .bang,
        .kw_not,
        .tilde,
        .star,
        .amp,
        .kw_own,
        => 26,
        else => null,
    };
}

/// Returns the 14-tier Pratt `(left_bp, right_bp, is_non_associative)` descriptor for `kind` (`DR-32` Section 2.1).
fn getInfixBindingPower(kind: TokenKind) ?InfixBindingPower {
    return switch (kind) {
        // Tier 12 – Explicit Type Cast (`as Type`):
        .kw_as => .{ .left_bp = 24, .right_bp = 25 },
        // Tier 11 – Multiplicative (`*`, `/`, `%`, `*%`, `*|`):
        .star, .slash, .percent, .star_percent, .star_pipe => .{ .left_bp = 22, .right_bp = 23 },
        // Tier 10 – Additive (`+`, `-`, `+%`, `-%`, `+|`, `-|`):
        .plus, .minus, .plus_percent, .minus_percent, .plus_pipe, .minus_pipe => .{
            .left_bp = 20,
            .right_bp = 21,
        },
        // Tier 9 – Bitwise Shift (`<<`, `>>`):
        .shl, .shr => .{ .left_bp = 18, .right_bp = 19 },
        // Tier 8 – Bitwise AND (`&`):
        .amp => .{ .left_bp = 16, .right_bp = 17 },
        // Tier 7 – Bitwise XOR (`^`):
        .caret => .{ .left_bp = 14, .right_bp = 15 },
        // Tier 6 – Bitwise OR (`|`):
        .pipe => .{ .left_bp = 12, .right_bp = 13 },
        // Tier 5 – Range Constructors (`..`, `..=`), Non-Associative:
        .dotdot, .dotdoteq => .{ .left_bp = 10, .right_bp = 11, .is_non_associative = true },
        // Tier 4 – Inline Option / Error Fallback (`orelse`, `catch`, Right-to-Left):
        .kw_orelse, .kw_catch => .{ .left_bp = 9, .right_bp = 8 },
        // Tier 3 – Relational, Equality & Pattern Test (`==`..`>=`, `is`, `is not`), Non-Associative:
        .eqeq, .bang_eq, .lt, .le, .gt, .ge, .kw_is => .{
            .left_bp = 6,
            .right_bp = 7,
            .is_non_associative = true,
        },
        // Tier 2 – Logical Short-Circuit AND (`and`):
        .kw_and => .{ .left_bp = 4, .right_bp = 5 },
        // Tier 1 – Logical Short-Circuit OR (`or`):
        .kw_or => .{ .left_bp = 2, .right_bp = 3 },
        else => null,
    };
}

// -------------------- Incremental Helpers ---------------------

/// Returns the earliest source byte offset covered by `token_id`, including its leading trivia pieces.
fn getTokenEarliestByte(token_buffer: *const TokenBuffer, token_id: TokenIndex) u32 {
    const leading_pieces = token_buffer.getLeadingTrivia(token_id);
    if (leading_pieces.len > 0) {
        return leading_pieces[0].byte_offset;
    }
    return token_buffer.getToken(token_id).byte_offset;
}

/// Returns `true` if `token_buffer` and `cst_arena` contain zero lexical, synthesis, or syntax errors.
fn hasCleanTokensAndCst(
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
) bool {
    if (cst_arena.has_parse_errors or cst_arena.countNodes() < 2) return false;
    if (token_buffer.countTokens() == 0) return false;

    const root_rec = cst_arena.getNode(CstNodeIndex.fromInt(0));
    if (root_rec.kind != .file_end or root_rec.subtree_size != cst_arena.countNodes()) {
        return false;
    }

    const token_count = token_buffer.countTokens();
    const flag_slice = token_buffer.tokens.items(.flags);
    const kind_slice = token_buffer.tokens.items(.kind);
    if (kind_slice[token_count - 1] != .eof) return false;

    var i: usize = 0;
    while (i < token_count) : (i += 1) {
        const flags = flag_slice[i];
        if ((flags.has_lexer_error and !isIdentifierKind(kind_slice[i])) or flags.is_synthesized) {
            return false;
        }
    }
    return true;
}

/// Re-emits lexer-originated `W0201` warnings for spliced identifier tokens carrying `has_lexer_error`.
fn replayLexerCasingWarnings(
    source: []const u8,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    diagnostic_sink: ?*DiagnosticSink,
    interner: ?*StringInterner,
) !void {
    const sink = diagnostic_sink orelse return;
    const total_tokens = token_buffer.countTokens();
    const kind_slice = token_buffer.tokens.items(.kind);
    const flag_slice = token_buffer.tokens.items(.flags);

    var tok_i: usize = 0;
    while (tok_i < total_tokens) : (tok_i += 1) {
        if (!flag_slice[tok_i].has_lexer_error or !isIdentifierKind(kind_slice[tok_i])) continue;
        const tok_id = TokenIndex.fromInt(@intCast(tok_i));
        const record = token_buffer.getToken(tok_id);
        const start_off: usize = record.byte_offset;
        const end_off: usize = @min(start_off + @as(usize, record.byte_len), source.len);
        const lexeme = source[start_off..end_off];
        const classification = lexer.classifyIdentifierOrKeyword(lexeme);
        if (!classification.has_case_violation) continue;

        const ident_span = Span.init(file_id, @intCast(start_off), @intCast(end_off));
        const label_msg = switch (classification.expected_case) {
            .snake_case => "value/function identifiers must use `snake_case`",
            .pascal_case => "type/variant identifiers must use `PascalCase` without underscores",
            .screaming_snake_case => "constant identifiers must use `SCREAMING_SNAKE_CASE`",
            .reserved_or_wildcard => "identifier does not follow canonical CoreX casing",
        };
        const primary_labels = [_]LabeledSpan{.{
            .span = ident_span,
            .label = label_msg,
            .style = .primary,
        }};

        if (interner) |str_interner| {
            const converted = switch (classification.expected_case) {
                .snake_case => try lexer.toSnakeCase(sink.arena.asAllocator(), lexeme),
                .pascal_case => try lexer.toPascalCase(sink.arena.asAllocator(), lexeme),
                .screaming_snake_case => try lexer.toScreamingSnakeCase(sink.arena.asAllocator(), lexeme),
                .reserved_or_wildcard => lexeme,
            };
            const fix_edits = [_]TextEdit{.{
                .file_id = file_id,
                .start_byte = ident_span.start_byte,
                .end_byte = ident_span.end_byte,
                .replacement_id = try str_interner.intern(converted),
            }};
            const fixes = [_]SuggestedFix{.{
                .message = "convert identifier to canonical CoreX casing",
                .applicability = .machine_applicable,
                .priority = .lint_idiom,
                .edits = &fix_edits,
            }};
            try sink.emit(.{
                .code = .w0201_non_canonical_identifier_case,
                .severity = .warning,
                .primary_span = ident_span,
                .message = "identifier does not follow canonical CoreX casing",
                .labels = &primary_labels,
                .suggestions = &fixes,
            });
        } else {
            try sink.emit(.{
                .code = .w0201_non_canonical_identifier_case,
                .severity = .warning,
                .primary_span = ident_span,
                .message = "identifier does not follow canonical CoreX casing",
                .labels = &primary_labels,
            });
        }
    }
}

/// Walks top-level CST children of `.source_file` in $O(K)$ steps using `subtree_size`.
fn extractTopLevelItemWindows(
    allocator: std.mem.Allocator,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
) ![]TopLevelItemWindow {
    var windows: std.ArrayList(TopLevelItemWindow) = .empty;
    errdefer windows.deinit(allocator);

    const total_cst = cst_arena.countNodes();
    if (total_cst < 2) return windows.toOwnedSlice(allocator);

    const eof_cst_idx: u32 = @intCast(total_cst - 1);
    var cst_cursor: u32 = 1;
    while (cst_cursor < eof_cst_idx) {
        const node_rec = cst_arena.getNode(CstNodeIndex.fromInt(cst_cursor));
        if (node_rec.subtree_size == 0 or cst_cursor + node_rec.subtree_size > eof_cst_idx) {
            break;
        }
        const next_cst_idx = cst_cursor + node_rec.subtree_size;
        const next_node_rec = cst_arena.getNode(CstNodeIndex.fromInt(next_cst_idx));
        const first_tok = node_rec.token;
        const next_first_tok = next_node_rec.token;

        try windows.append(allocator, .{
            .cst_start = cst_cursor,
            .cst_len = node_rec.subtree_size,
            .first_token = first_tok.asInt(),
            .end_token = next_first_tok.asInt(),
            .start_byte = getTokenEarliestByte(token_buffer, first_tok),
            .end_byte = getTokenEarliestByte(token_buffer, next_first_tok),
        });
        cst_cursor = next_cst_idx;
    }
    return windows.toOwnedSlice(allocator);
}

/// Splices `window_tokens` (excluding its trailing `.eof` when `is_keeping_window_eof == false`) into `dest`.
fn spliceTokenBufferWindow(
    dest: *TokenBuffer,
    tok_start: usize,
    tok_old_end: usize,
    window_tokens: *const TokenBuffer,
    is_keeping_window_eof: bool,
    byte_delta: i64,
) !void {
    const win_tok_len = if (is_keeping_window_eof)
        window_tokens.countTokens()
    else
        window_tokens.countTokens() -| 1;

    // [1] Determine trivia slice range `[triv_start .. triv_old_end)` in `dest.trivia`:
    const old_tok_total = dest.countTokens();
    const triv_start: usize = if (tok_start < old_tok_total)
        dest.tokens.items(.trivia_span)[tok_start].start_index
    else
        dest.trivia.items.len;
    const triv_old_end: usize = if (tok_old_end < old_tok_total)
        dest.tokens.items(.trivia_span)[tok_old_end].start_index
    else
        dest.trivia.items.len;

    const win_triv_len: usize = if (is_keeping_window_eof)
        window_tokens.trivia.items.len
    else if (win_tok_len < window_tokens.countTokens())
        window_tokens.tokens.items(.trivia_span)[win_tok_len].start_index
    else
        window_tokens.trivia.items.len;

    // [2] Rebuild `dest.trivia` with prefix, window trivia, and byte-shifted suffix trivia:
    var new_trivia: std.ArrayList(TriviaPiece) = .empty;
    errdefer new_trivia.deinit(dest.allocator);
    try new_trivia.ensureTotalCapacity(
        dest.allocator,
        triv_start + win_triv_len + (dest.trivia.items.len - triv_old_end),
    );

    new_trivia.appendSliceAssumeCapacity(dest.trivia.items[0..triv_start]);
    new_trivia.appendSliceAssumeCapacity(window_tokens.trivia.items[0..win_triv_len]);
    for (dest.trivia.items[triv_old_end..]) |suffix_piece| {
        var shifted_piece = suffix_piece;
        shifted_piece.byte_offset = @intCast(@as(i64, suffix_piece.byte_offset) + byte_delta);
        new_trivia.appendAssumeCapacity(shifted_piece);
    }
    dest.trivia.deinit(dest.allocator);
    dest.trivia = new_trivia;

    // [3] Rebuild `dest.tokens` with prefix, trivia-shifted window tokens, and shifted suffix tokens:
    var new_tokens: std.MultiArrayList(TokenRecord) = .empty;
    errdefer new_tokens.deinit(dest.allocator);
    try new_tokens.ensureTotalCapacity(
        dest.allocator,
        tok_start + win_tok_len + (old_tok_total - tok_old_end),
    );

    var i: usize = 0;
    while (i < tok_start) : (i += 1) {
        new_tokens.appendAssumeCapacity(dest.tokens.get(i));
    }
    i = 0;
    while (i < win_tok_len) : (i += 1) {
        var win_rec = window_tokens.tokens.get(i);
        win_rec.trivia_span.start_index = @intCast(@as(usize, win_rec.trivia_span.start_index) + triv_start);
        new_tokens.appendAssumeCapacity(win_rec);
    }
    const trivia_delta: i64 = @as(i64, @intCast(win_triv_len)) - @as(i64, @intCast(triv_old_end - triv_start));
    i = tok_old_end;
    while (i < old_tok_total) : (i += 1) {
        var suffix_rec = dest.tokens.get(i);
        suffix_rec.byte_offset = @intCast(@as(i64, suffix_rec.byte_offset) + byte_delta);
        suffix_rec.trivia_span.start_index = @intCast(
            @as(i64, suffix_rec.trivia_span.start_index) + trivia_delta,
        );
        new_tokens.appendAssumeCapacity(suffix_rec);
    }
    dest.tokens.deinit(dest.allocator);
    dest.tokens = new_tokens;
}

/// Splices `window_cst` nodes into `dest.nodes[cst_start .. cst_old_end)` and shifts suffix token IDs.
fn spliceCstArenaWindow(
    dest: *LosslessCstArena,
    cst_start: usize,
    cst_old_end: usize,
    window_cst: *const LosslessCstArena,
    token_delta: i64,
) !void {
    const old_cst_total = dest.countNodes();
    const win_cst_len = window_cst.countNodes();

    var new_nodes: std.MultiArrayList(CstNodeRecord) = .empty;
    errdefer new_nodes.deinit(dest.allocator);
    try new_nodes.ensureTotalCapacity(
        dest.allocator,
        cst_start + win_cst_len + (old_cst_total - cst_old_end),
    );

    var i: usize = 0;
    while (i < cst_start) : (i += 1) {
        new_nodes.appendAssumeCapacity(dest.nodes.get(i));
    }
    i = 0;
    while (i < win_cst_len) : (i += 1) {
        new_nodes.appendAssumeCapacity(window_cst.nodes.get(i));
    }
    i = cst_old_end;
    while (i < old_cst_total) : (i += 1) {
        var suffix_node = dest.nodes.get(i);
        if (!suffix_node.token.isNone()) {
            suffix_node.token = TokenIndex.fromInt(
                @intCast(@as(i64, suffix_node.token.asInt()) + token_delta),
            );
        }
        new_nodes.appendAssumeCapacity(suffix_node);
    }

    dest.nodes.deinit(dest.allocator);
    dest.nodes = new_nodes;
    dest.has_parse_errors = dest.has_parse_errors or window_cst.has_parse_errors;
    if (dest.nodes.len > 0) {
        dest.nodes.items(.subtree_size)[0] = @intCast(dest.nodes.len);
    }
}

/// Returns `true` if `kind` can participate as a word segment in a `kebab-case` lint rule selector (`DR-25`).
inline fn isLintSelectorWordKind(kind: TokenKind) bool {
    return isIdentifierKind(kind) or isKeywordKind(kind) or kind == .prim_type;
}

/// Returns `true` if `@<name>` is a built-in statement/block/suppression attribute (never an `@intrinsic` call).
fn isKnownStmtOrBlockAttrName(name: []const u8) bool {
    const ATTR_NAMES = std.StaticStringMap(void).initComptime(.{
        .{ "allow", {} },
        .{ "cfg", {} },
        .{ "cold", {} },
        .{ "deprecated", {} },
        .{ "expect", {} },
        .{ "hot", {} },
        .{ "likely", {} },
        .{ "must_vectorize", {} },
        .{ "no_alloc", {} },
        .{ "no_block", {} },
        .{ "no_panic", {} },
        .{ "state", {} },
        .{ "unlikely", {} },
        .{ "unroll", {} },
        .{ "unused", {} },
        .{ "vectorize_width", {} },
    });
    return ATTR_NAMES.has(name);
}

// ------------------------------------- PUBLIC API --------------------------------------

// ------------------- Parser Implementation --------------------

/// Fault-tolerant `LL(k)` + Pratt precedence-climbing parser and lossless CST-to-AST lowerer.
pub const Parser = struct {
    /// Original UTF-8 source buffer corresponding to `token_buffer`.
    source: []const u8,
    /// Canonical `FileId` for diagnostic span and `TextEdit` generation.
    file_id: FileId,
    /// Read-only Structure-of-Arrays token and trivia buffer produced by `Lexer`.
    token_buffer: *const TokenBuffer,
    /// Target pre-order `LosslessCstArena` populated during parsing.
    cst: *LosslessCstArena,
    /// Target Structure-of-Arrays `AstArena` populated during parsing.
    ast: *AstArena,
    /// Optional diagnostic collector receiving `E0201`–`E0203` errors and `W0201` warnings.
    diagnostic_sink: ?*DiagnosticSink = null,
    /// Optional string interner used to intern `.machine_applicable` `W0201` replacement strings.
    interner: ?*StringInterner = null,
    /// Configurable recursion depth limit and warning flags.
    options: ParserOptions = .{},
    /// Current token index cursor into `token_buffer` (`0 .. token_buffer.countTokens()`).
    cursor: u32 = 0,
    /// `true` while unwinding an active `error.ParseDepthExceeded` recovery (`E0203`).
    is_recovering_depth_overflow: bool = false,
    /// `true` if the most recently completed expression in the current statement ended with a `{ … }` block.
    has_last_expr_block_body: bool = false,
    /// `true` while parsing the candidate LHS lvalue of a block expression/assignment statement.
    is_in_stmt_lhs: bool = false,
    /// `true` while parsing destructuring place targets (`_ = …`, `(a, _) = …`, `Point { x: _ } = …`).
    is_in_lhs_place: bool = false,
    /// `true` while parsing the top-level condition header of an `if`, `while`, or `match` `where` guard.
    is_in_cond_header: bool = false,
    /// `true` while parsing the top-level RHS slot value of a `with context.slot = …` binding (`ADR-26A.4`).
    is_in_with_binding_val: bool = false,
    /// `true` once any non-`use` declaration item has been parsed at top-level file scope (`ADR-30C`, `E0252`).
    has_seen_non_use_item: bool = false,
    /// Nesting depth inside blocks, `impl`, `trait`, or `extern` bodies (`> 0` forbids `use` via `E0252`).
    item_depth: u32 = 0,
    /// `true` while parsing inside a declaration or member annotated with `@allow(non_canonical_case)`.
    is_allowing_non_canonical_case: bool = false,
    /// `true` while parsing an `extern` block, `extern static`, or `extern fn` declaration (`W0201`/`W0203` exempt).
    is_in_extern_context: bool = false,
    /// `true` while parsing an item carrying `@link(name: …)` or `@link_name(…)` (`W0201` exempt).
    has_link_name_exemption: bool = false,
    /// `true` while parsing inside a synthetic `__cx_interp__` or `cx_fmt_hole` `f"…"` interpolation wrapper (`SW-035`).
    is_in_fmt_hole_wrapper: bool = false,
    /// `true` while executing `Parser.parse()`, gating scratch casing-exemption sets freed on exit.
    is_in_full_parse: bool = false,
    /// Nominal type identifiers declared under `@allow(non_canonical_case)` in the active `parse()` pass.
    allowed_non_canonical_types: std.StringHashMapUnmanaged(void) = .empty,
    /// Member, symbol, and foreign `extern` identifiers exempted from `W0201` in the active `parse()` pass.
    allowed_non_canonical_members: std.StringHashMapUnmanaged(void) = .empty,

    /// Initializes a `Parser` with default `ParserOptions`.
    pub fn init(
        source: []const u8,
        file_id: FileId,
        token_buffer: *const TokenBuffer,
        cst_arena: *LosslessCstArena,
        ast_arena: *AstArena,
        diagnostic_sink: ?*DiagnosticSink,
        interner: ?*StringInterner,
    ) Parser {
        return initWithOptions(
            source,
            file_id,
            token_buffer,
            cst_arena,
            ast_arena,
            diagnostic_sink,
            interner,
            .{},
        );
    }

    /// Initializes a `Parser` with explicit `ParserOptions`.
    pub fn initWithOptions(
        source: []const u8,
        file_id: FileId,
        token_buffer: *const TokenBuffer,
        cst_arena: *LosslessCstArena,
        ast_arena: *AstArena,
        diagnostic_sink: ?*DiagnosticSink,
        interner: ?*StringInterner,
        options: ParserOptions,
    ) Parser {
        return .{
            .source = source,
            .file_id = file_id,
            .token_buffer = token_buffer,
            .cst = cst_arena,
            .ast = ast_arena,
            .diagnostic_sink = diagnostic_sink,
            .interner = interner,
            .options = options,
        };
    }

    /// Parses the entire `token_buffer` into `self.cst` and `self.ast`, returning `NodeIndex.root` (`0`).
    pub fn parse(self: *Parser) !NodeIndex {
        self.cst.parse_stack.clearRetainingCapacity();
        self.is_recovering_depth_overflow = false;
        self.is_in_full_parse = true;
        defer self.clearAllowedNonCanonicalNames();
        try self.precollectAllowedNonCanonicalNames();

        try self.flushCarrierTokens();
        const first_tok = self.peekTokenIndexNth(0);
        const root_cst = try self.cst.startNode(.source_file, first_tok);
        const root_ast = try self.ast.appendNodeWithCst(.{
            .tag = .root,
            .main_token = first_tok,
        }, root_cst);

        var item_indices: std.ArrayList(u32) = .empty;
        defer item_indices.deinit(self.ast.allocator);
        self.has_seen_non_use_item = false;
        self.item_depth = 0;

        // [1] Optional file-top `@cfg(expr);` directive (`DR-30` `ADR-30A`, `O(1)` Early Cutoff):
        var is_early_cutoff = false;
        if (self.isFileTopCfgDirective()) {
            const cfg_decl = try self.parseFileCfgDirective(false);
            try item_indices.append(self.ast.allocator, cfg_decl.asInt());
            const pred_op = self.ast.getNode(cfg_decl).lhs;
            const pred_node = if (pred_op.tag == .node) NodeIndex.fromInt(pred_op.payload) else NodeIndex.none;
            const is_inactive_eval = if (self.options.file_cfg_eval_fn) |eval_fn|
                !eval_fn(self.options.file_cfg_eval_ctx, self.ast, self.token_buffer, self.source, pred_node)
            else
                false;
            if (self.options.stop_after_file_cfg or is_inactive_eval) {
                is_early_cutoff = true;
                if (self.token_buffer.countTokens() > 0) {
                    self.cursor = @intCast(self.token_buffer.countTokens() - 1);
                }
            }
        }

        while (!is_early_cutoff and self.peekKind() != .eof) {
            const cursor_before = self.cursor;
            self.is_recovering_depth_overflow = false;
            if (self.isFileTopCfgDirective()) {
                const dup_cfg = try self.parseFileCfgDirective(true);
                try item_indices.append(self.ast.allocator, dup_cfg.asInt());
                continue;
            }
            const parsed_item = try self.parseItem();
            const parsed_tag = self.ast.getNode(parsed_item).tag;
            if (parsed_tag != .use_decl and parsed_tag != .file_cfg_decl) {
                self.has_seen_non_use_item = true;
            }
            if (self.options.is_including_tests or (parsed_tag != .test_decl and parsed_tag != .bench_decl)) {
                try item_indices.append(self.ast.allocator, parsed_item.asInt());
            }

            // Guarantee strict monotonic forward progress at top level:
            if (self.cursor == cursor_before and self.peekKind() != .eof) {
                _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
            }
        }

        // Consume the final `.eof` token as a CST leaf so 100% of tokens are covered:
        if (!is_early_cutoff) {
            try self.flushCarrierTokens();
        }
        if (self.cursor < self.token_buffer.countTokens()) {
            const eof_tok = TokenIndex.fromInt(self.cursor);
            const eof_rec = self.token_buffer.getToken(eof_tok);
            _ = try self.cst.appendLeafNode(.token_leaf, eof_tok, .{
                .has_error = eof_rec.flags.has_lexer_error,
                .is_missing_or_injected = eof_rec.flags.is_synthesized,
            });
            self.cursor += 1;
        }

        self.cst.finishNode(root_cst, .{ .has_error = self.cst.has_parse_errors });
        if (!is_early_cutoff) {
            try self.validateFileDocComments(root_cst);
        }

        if (item_indices.items.len > 0) {
            self.ast.nodes.items(.lhs)[root_ast.asInt()] = PackedOperand.initExtra(
                try self.ast.appendExtraSlice(item_indices.items),
            );
            self.ast.nodes.items(.rhs)[root_ast.asInt()] = .{
                .tag = .extra,
                .payload = @intCast(item_indices.items.len),
            };
        }
        return root_ast;
    }

    /// Trivia comment classification scanned directly from `self.source` (`ADR-24A`, `TRIVIA_FLAG_COALESCED`-safe).
    const ScannedTriviaCommentKind = enum(u8) {
        /// `/#` module header doc comment (`2` bytes).
        module_doc,
        /// `/|` outer declaration doc comment (`2` bytes).
        outer_doc,
        /// Retired `//!` line at file top (already diagnosed with `E0118` by `Lexer`; must not trip `E0229` on `/#`).
        retired_module_doc,
        /// Ordinary `//` (including `///|`, `///#`, `////`+) or retired `/* … */` comment.
        ordinary_comment,
    };

    /// Single comment entry extracted from an inter-token trivia slice `[region_start .. region_end)`.
    const ScannedTriviaComment = struct {
        /// Classified comment kind.
        kind: ScannedTriviaCommentKind,
        /// Inclusive byte offset of `/` opening the comment.
        start_byte: u32,
        /// Exclusive byte offset at the end of the comment (before `\r`/`\n`).
        end_byte: u32,
        /// Count of line breaks (`\n` / `\r\n` / `\r`) between `end_byte` and the next comment or token.
        newlines_after: u32,
    };

    /// Advances past a nested `/* … */` block comment in `src` starting at `open_pos`, tracking crossed line breaks.
    fn skipNestedBlockCommentInSource(src: []const u8, open_pos: usize, limit: usize, crossed_newline: *bool) usize {
        var pos = @min(open_pos + 2, limit);
        var depth: u32 = 1;
        while (pos < limit and depth > 0) {
            const cur = src[pos];
            if (cur == '/' and pos + 1 < limit and src[pos + 1] == '*') {
                depth += 1;
                pos += 2;
            } else if (cur == '*' and pos + 1 < limit and src[pos + 1] == '/') {
                depth -= 1;
                pos += 2;
            } else if (cur == '\r') {
                crossed_newline.* = true;
                pos += 1;
                if (pos < limit and src[pos] == '\n') pos += 1;
            } else if (cur == '\n') {
                crossed_newline.* = true;
                pos += 1;
            } else {
                pos += 1;
            }
        }
        return pos;
    }

    /// Validates `ADR-23A` `//!` placement (`E0229`) and `///` declaration attachment (`E0230`) across `self.source`.
    fn validateFileDocComments(self: *Parser, root_cst: CstNodeIndex) !void {
        const sink = self.diagnostic_sink orelse return;
        const total_tokens = self.token_buffer.countTokens();
        if (total_tokens == 0) return;

        const alloc = self.ast.allocator;
        const is_doc_target = try alloc.alloc(bool, total_tokens);
        defer alloc.free(is_doc_target);
        @memset(is_doc_target, false);

        const is_error_hole_tok = try alloc.alloc(bool, total_tokens);
        defer alloc.free(is_error_hole_tok);
        @memset(is_error_hole_tok, false);

        const attr_head_for_decl_tok = try alloc.alloc(TokenIndex, total_tokens);
        defer alloc.free(attr_head_for_decl_tok);
        @memset(attr_head_for_decl_tok, .none);

        const cst_count = self.cst.countNodes();
        var cst_i: usize = 0;
        while (cst_i < cst_count) : (cst_i += 1) {
            const cst_id = CstNodeIndex.fromInt(@intCast(cst_i));
            const rec = self.cst.getNode(cst_id);
            const sub_end = @min(cst_i + @max(@as(usize, rec.subtree_size), 1), cst_count);

            if (rec.kind == .invalid_parse_subtree) {
                var sub_i = cst_i;
                while (sub_i < sub_end) : (sub_i += 1) {
                    const sub_rec = self.cst.getNode(CstNodeIndex.fromInt(@intCast(sub_i)));
                    if (!sub_rec.token.isNone() and sub_rec.token.asInt() < total_tokens) {
                        is_error_hole_tok[sub_rec.token.asInt()] = true;
                    }
                }
                continue;
            }

            if (rec.kind.isDocumentable() and !rec.token.isNone() and rec.token.asInt() < total_tokens) {
                is_doc_target[rec.token.asInt()] = true;
                var attr_scan = cst_i + 1;
                var has_leading_attr = false;
                while (attr_scan < sub_end) {
                    const attr_rec = self.cst.getNode(CstNodeIndex.fromInt(@intCast(attr_scan)));
                    if (attr_rec.kind == .attribute) {
                        has_leading_attr = true;
                        attr_scan += @max(@as(usize, attr_rec.subtree_size), 1);
                        continue;
                    }
                    if (has_leading_attr and !attr_rec.token.isNone() and
                        attr_rec.token.asInt() < total_tokens and
                        attr_rec.token != rec.token)
                    {
                        attr_head_for_decl_tok[attr_rec.token.asInt()] = rec.token;
                    }
                    break;
                }
            }
        }

        const ast_count = self.ast.countNodes();
        var ast_i: usize = 0;
        while (ast_i < ast_count) : (ast_i += 1) {
            const ast_id = NodeIndex.fromInt(@intCast(ast_i));
            const tag = self.ast.getNode(ast_id).tag;
            if (tag == .item_hole or tag == .stmt_hole) {
                const orig_cst = self.ast.getCstOrigin(ast_id);
                if (!orig_cst.isNone() and orig_cst.asInt() < cst_count) {
                    const hole_start: usize = orig_cst.asInt();
                    const hole_rec = self.cst.getNode(orig_cst);
                    const hole_end = @min(hole_start + @max(@as(usize, hole_rec.subtree_size), 1), cst_count);
                    var sub_i = hole_start;
                    while (sub_i < hole_end) : (sub_i += 1) {
                        const sub_rec = self.cst.getNode(CstNodeIndex.fromInt(@intCast(sub_i)));
                        if (!sub_rec.token.isNone() and sub_rec.token.asInt() < total_tokens) {
                            is_error_hole_tok[sub_rec.token.asInt()] = true;
                        }
                    }
                }
            }
        }

        const has_outer_doc_on_tok = try alloc.alloc(bool, total_tokens);
        defer alloc.free(has_outer_doc_on_tok);
        @memset(has_outer_doc_on_tok, false);

        var comments: std.ArrayListUnmanaged(ScannedTriviaComment) = .empty;
        defer comments.deinit(alloc);

        var has_emitted_doc_err = false;
        var prev_tok_end: usize = 0;
        var real_ordinal: usize = 0;
        var tok_raw: usize = 0;

        while (tok_raw < total_tokens) : (tok_raw += 1) {
            const tok_id = TokenIndex.fromInt(@intCast(tok_raw));
            const tok_rec = self.token_buffer.getToken(tok_id);
            if (isCarrierToken(tok_rec)) continue;

            const region_start: usize = @min(prev_tok_end, self.source.len);
            const region_end: usize = @min(@as(usize, tok_rec.byte_offset), self.source.len);
            defer {
                prev_tok_end = @min(
                    @as(usize, tok_rec.byte_offset) + @as(usize, tok_rec.byte_len),
                    self.source.len,
                );
                real_ordinal += 1;
            }
            if (region_start >= region_end) continue;

            var pos: usize = region_start;

            // [1] Scan same-line trailing trivia belonging to `prev_tok` when `real_ordinal > 0`:
            if (real_ordinal > 0) {
                while (pos < region_end) {
                    const ch = self.source[pos];
                    if (ch == ' ' or ch == '\t') {
                        pos += 1;
                    } else if (ch == '\r') {
                        pos += 1;
                        if (pos < region_end and self.source[pos] == '\n') pos += 1;
                        break;
                    } else if (ch == '\n') {
                        pos += 1;
                        break;
                    } else if (ch == '/' and pos + 1 < region_end and self.source[pos + 1] == '*') {
                        var crossed_nl = false;
                        pos = skipNestedBlockCommentInSource(self.source, pos, region_end, &crossed_nl);
                        if (crossed_nl) break;
                    } else if (ch == '/' and pos + 1 < region_end and
                        (self.source[pos + 1] == '/' or self.source[pos + 1] == '|' or self.source[pos + 1] == '#'))
                    {
                        const c_start: u32 = @intCast(pos);
                        const is_mod_doc = self.source[pos + 1] == '#';
                        const is_item_doc = self.source[pos + 1] == '|';
                        pos += 2;
                        while (pos < region_end and self.source[pos] != '\n' and self.source[pos] != '\r') {
                            pos += 1;
                        }
                        const c_end: u32 = @intCast(pos);
                        if (is_mod_doc) {
                            has_emitted_doc_err = true;
                            try self.emitDiagnosticWithFix(
                                .e0229_misplaced_module_doc_comment,
                                Span.init(self.file_id, c_start, c_end),
                                "module doc comment `/#` is only allowed at the very top of a `.cx` file (`ADR-24A`)",
                                "trailing same-line `/#` comment is not allowed here",
                                Span.init(self.file_id, c_start, c_start + 2),
                                "//",
                                "convert `/#` to an ordinary `//` comment",
                            );
                        } else if (is_item_doc) {
                            has_emitted_doc_err = true;
                            try self.emitDiagnosticWithFix(
                                .e0230_unattached_doc_comment,
                                Span.init(self.file_id, c_start, c_end),
                                "trailing same-line `/|` doc comment does not document any declaration (`ADR-24A`)",
                                "unattached trailing `/|` comment; write `//` for end-of-line comments",
                                Span.init(self.file_id, c_start, c_start + 2),
                                "//",
                                "convert `/|` to an ordinary `//` comment",
                            );
                        }
                        if (pos < region_end and self.source[pos] == '\r') {
                            pos += 1;
                            if (pos < region_end and self.source[pos] == '\n') pos += 1;
                        } else if (pos < region_end and self.source[pos] == '\n') {
                            pos += 1;
                        }
                        break;
                    } else {
                        pos += 1;
                    }
                }
            } else if (pos == 0) {
                if (region_end >= 3 and
                    self.source[0] == 0xEF and
                    self.source[1] == 0xBB and
                    self.source[2] == 0xBF)
                {
                    pos = 3;
                }
                if (pos + 1 < region_end and self.source[pos] == '#' and self.source[pos + 1] == '!') {
                    pos += 2;
                    while (pos < region_end and self.source[pos] != '\n' and self.source[pos] != '\r') {
                        pos += 1;
                    }
                    if (pos < region_end and self.source[pos] == '\r') {
                        pos += 1;
                        if (pos < region_end and self.source[pos] == '\n') pos += 1;
                    } else if (pos < region_end and self.source[pos] == '\n') {
                        pos += 1;
                    }
                }
                if (lexer.matchScriptFrontmatterEnd(self.source[0..region_end], pos)) |fm_end| {
                    pos = fm_end;
                    if (pos < region_end and self.source[pos] == '\r') {
                        pos += 1;
                        if (pos < region_end and self.source[pos] == '\n') pos += 1;
                    } else if (pos < region_end and self.source[pos] == '\n') {
                        pos += 1;
                    }
                }
            }

            // [2] Collect leading comments in `[pos .. region_end)`:
            comments.clearRetainingCapacity();
            while (pos < region_end) {
                const ch = self.source[pos];
                if (ch == ' ' or ch == '\t') {
                    pos += 1;
                } else if (ch == '\r') {
                    pos += 1;
                    if (pos < region_end and self.source[pos] == '\n') pos += 1;
                    if (comments.items.len > 0) comments.items[comments.items.len - 1].newlines_after += 1;
                } else if (ch == '\n') {
                    pos += 1;
                    if (comments.items.len > 0) comments.items[comments.items.len - 1].newlines_after += 1;
                } else if (ch == '/' and pos + 1 < region_end and self.source[pos + 1] == '*') {
                    const c_start: u32 = @intCast(pos);
                    var dummy_nl = false;
                    pos = skipNestedBlockCommentInSource(self.source, pos, region_end, &dummy_nl);
                    try comments.append(alloc, .{
                        .kind = .ordinary_comment,
                        .start_byte = c_start,
                        .end_byte = @intCast(pos),
                        .newlines_after = 0,
                    });
                } else if (ch == '/' and pos + 1 < region_end and
                    (self.source[pos + 1] == '/' or self.source[pos + 1] == '|' or self.source[pos + 1] == '#'))
                {
                    const c_start: u32 = @intCast(pos);
                    const second_ch = self.source[pos + 1];
                    const c_kind: ScannedTriviaCommentKind = if (second_ch == '#')
                        .module_doc
                    else if (second_ch == '|')
                        .outer_doc
                    else if (pos + 2 < region_end and self.source[pos + 2] == '!')
                        .retired_module_doc
                    else
                        .ordinary_comment;
                    pos += 2;
                    while (pos < region_end and self.source[pos] != '\n' and self.source[pos] != '\r') {
                        pos += 1;
                    }
                    try comments.append(alloc, .{
                        .kind = c_kind,
                        .start_byte = c_start,
                        .end_byte = @intCast(pos),
                        .newlines_after = 0,
                    });
                } else {
                    pos += 1;
                }
            }
            if (comments.items.len == 0) continue;

            // [3] Validate `E0229` (`/#` placement):
            var has_seen_non_mod_doc_on_tok0 = false;
            for (comments.items) |c_item| {
                if (c_item.kind == .retired_module_doc) continue;
                if (c_item.kind != .module_doc) {
                    has_seen_non_mod_doc_on_tok0 = true;
                    continue;
                }
                if (real_ordinal == 0 and !has_seen_non_mod_doc_on_tok0) continue;

                has_emitted_doc_err = true;
                try self.emitDiagnosticWithFix(
                    .e0229_misplaced_module_doc_comment,
                    Span.init(self.file_id, c_item.start_byte, c_item.end_byte),
                    "module doc comment `/#` may only appear at the top of a `.cx` file before any `/|` or non-doc comment",
                    "misplaced `/#` module doc comment",
                    Span.init(self.file_id, c_item.start_byte, c_item.start_byte + 2),
                    "//",
                    "convert `/#` to an ordinary `//` comment",
                );
            }

            // [4] Validate `E0230` (`/| ` attachment on contiguous outer-doc blocks):
            var idx: usize = 0;
            while (idx < comments.items.len) {
                if (comments.items[idx].kind != .outer_doc) {
                    idx += 1;
                    continue;
                }
                var run_end = idx + 1;
                while (run_end < comments.items.len and
                    comments.items[run_end].kind == .outer_doc and
                    comments.items[run_end - 1].newlines_after == 1) : (run_end += 1)
                {}

                const first_doc = comments.items[idx];
                const last_doc = comments.items[run_end - 1];
                const block_span = Span.init(self.file_id, first_doc.start_byte, last_doc.end_byte);
                const is_final_block = (run_end == comments.items.len);

                if (!is_final_block) {
                    has_emitted_doc_err = true;
                    try self.emitUnattachedDocBlockConvertFix(
                        sink,
                        block_span,
                        comments.items[idx..run_end],
                        "outer `/|` doc comment is separated from its target declaration by a blank line or non-doc comment",
                        "detached `/|` doc comment",
                    );
                } else if (last_doc.newlines_after >= 2) {
                    has_emitted_doc_err = true;
                    const can_delete_blank = is_doc_target[tok_raw] and
                        !is_error_hole_tok[tok_raw] and
                        tok_rec.kind != .eof;
                    if (can_delete_blank) {
                        var first_nl_end: usize = @intCast(last_doc.end_byte);
                        while (first_nl_end < region_end and
                            (self.source[first_nl_end] == ' ' or self.source[first_nl_end] == '\t'))
                        {
                            first_nl_end += 1;
                        }
                        if (first_nl_end < region_end and self.source[first_nl_end] == '\r') {
                            first_nl_end += 1;
                            if (first_nl_end < region_end and self.source[first_nl_end] == '\n') first_nl_end += 1;
                        } else if (first_nl_end < region_end and self.source[first_nl_end] == '\n') {
                            first_nl_end += 1;
                        }
                        var tok_line_start: usize = region_end;
                        while (tok_line_start > first_nl_end and
                            (self.source[tok_line_start - 1] == ' ' or self.source[tok_line_start - 1] == '\t'))
                        {
                            tok_line_start -= 1;
                        }
                        if (first_nl_end < tok_line_start) {
                            try self.emitDiagnosticWithFix(
                                .e0230_unattached_doc_comment,
                                block_span,
                                "outer `/|` doc comment cannot be separated from its declaration by a blank line (`ADR-24A`)",
                                "blank line detaches `/|` from the following declaration",
                                Span.init(self.file_id, @intCast(first_nl_end), @intCast(tok_line_start)),
                                "",
                                "remove blank line after `/|` doc comment",
                            );
                        } else {
                            try self.emitUnattachedDocBlockConvertFix(
                                sink,
                                block_span,
                                comments.items[idx..run_end],
                                "outer `/|` doc comment cannot be separated from its declaration by a blank line (`ADR-24A`)",
                                "blank line detaches `/|` from the following declaration",
                            );
                        }
                    } else {
                        try self.emitUnattachedDocBlockConvertFix(
                            sink,
                            block_span,
                            comments.items[idx..run_end],
                            "unattached `/|` doc comment followed by a blank line does not document any declaration",
                            "unattached `/|` doc comment",
                        );
                    }
                } else if (is_doc_target[tok_raw]) {
                    has_outer_doc_on_tok[tok_raw] = true;
                } else if (!attr_head_for_decl_tok[tok_raw].isNone() and !is_error_hole_tok[tok_raw]) {
                    has_emitted_doc_err = true;
                    const attr_first_tok = attr_head_for_decl_tok[tok_raw];
                    const can_hoist_above_attr = attr_first_tok.asInt() < total_tokens and
                        !has_outer_doc_on_tok[attr_first_tok.asInt()] and
                        self.interner != null;
                    if (can_hoist_above_attr) {
                        const attr_tok_byte: usize = @intCast(self.getTokenSpan(attr_first_tok).start_byte);
                        var attr_line_start: usize = attr_tok_byte;
                        while (attr_line_start > 0 and
                            self.source[attr_line_start - 1] != '\n' and
                            self.source[attr_line_start - 1] != '\r')
                        {
                            attr_line_start -= 1;
                        }
                        const attr_indent = self.source[attr_line_start..attr_tok_byte];
                        const arena_alloc = sink.arena.asAllocator();
                        var hoisted_attr_doc: std.ArrayListUnmanaged(u8) = .empty;
                        for (comments.items[idx..run_end]) |doc_item| {
                            try hoisted_attr_doc.appendSlice(arena_alloc, attr_indent);
                            try hoisted_attr_doc.appendSlice(
                                arena_alloc,
                                self.source[@intCast(doc_item.start_byte)..@intCast(doc_item.end_byte)],
                            );
                            try hoisted_attr_doc.append(arena_alloc, '\n');
                        }
                        var del_start: usize = @intCast(first_doc.start_byte);
                        while (del_start > region_start and
                            (self.source[del_start - 1] == ' ' or self.source[del_start - 1] == '\t'))
                        {
                            del_start -= 1;
                        }
                        var del_end: usize = @intCast(last_doc.end_byte);
                        if (del_end < region_end and self.source[del_end] == '\r') {
                            del_end += 1;
                            if (del_end < region_end and self.source[del_end] == '\n') del_end += 1;
                        } else if (del_end < region_end and self.source[del_end] == '\n') {
                            del_end += 1;
                        }
                        if (attr_line_start <= del_start) {
                            const str_interner = self.interner.?;
                            const edits = try arena_alloc.alloc(TextEdit, 2);
                            edits[0] = .{
                                .file_id = self.file_id,
                                .start_byte = @intCast(attr_line_start),
                                .end_byte = @intCast(attr_line_start),
                                .replacement_id = try str_interner.intern(hoisted_attr_doc.items),
                            };
                            edits[1] = .{
                                .file_id = self.file_id,
                                .start_byte = @intCast(del_start),
                                .end_byte = @intCast(del_end),
                                .replacement_id = try str_interner.intern(""),
                            };
                            const fixes = try arena_alloc.alloc(SuggestedFix, 1);
                            fixes[0] = .{
                                .message = "hoist `/|` doc comments above `@attribute` annotations",
                                .applicability = .machine_applicable,
                                .priority = .syntax_canonicalization,
                                .edits = edits,
                            };
                            const labels = try arena_alloc.alloc(LabeledSpan, 1);
                            labels[0] = .{
                                .span = block_span,
                                .label = "place `/|` doc comments above `@attribute` annotations",
                                .style = .primary,
                            };
                            try sink.emit(.{
                                .code = .e0230_unattached_doc_comment,
                                .severity = .err,
                                .primary_span = block_span,
                                .message = "outer `/|` doc comment must precede `@attribute` annotations (`ADR-24A`)",
                                .labels = labels,
                                .suggestions = fixes,
                            });
                        } else {
                            try self.emitUnattachedDocBlockConvertFix(
                                sink,
                                block_span,
                                comments.items[idx..run_end],
                                "outer `/|` doc comment must precede `@attribute` annotations (`ADR-24A`)",
                                "place `/|` doc comments above `@attribute` annotations",
                            );
                        }
                    } else {
                        try self.emitUnattachedDocBlockConvertFix(
                            sink,
                            block_span,
                            comments.items[idx..run_end],
                            "outer `/|` doc comment must precede `@attribute` annotations (`ADR-24A`)",
                            "place `/|` doc comments above `@attribute` annotations",
                        );
                    }
                } else if (!is_error_hole_tok[tok_raw]) {
                    has_emitted_doc_err = true;
                    try self.emitUnattachedDocBlockConvertFix(
                        sink,
                        block_span,
                        comments.items[idx..run_end],
                        "outer `/|` doc comment does not precede a documentable declaration (`ADR-24A`)",
                        "`/|` cannot attach to `use`, `let`/`var`, statements, `}`, or end of file",
                    );
                }

                idx = run_end;
            }
        }

        if (has_emitted_doc_err) {
            self.cst.has_parse_errors = true;
            if (!root_cst.isNone() and root_cst.asInt() < self.cst.countNodes()) {
                self.cst.nodes.items(.flags)[root_cst.asInt()].has_error = true;
            }
        }
    }

    /// Emits `E0230` on `block_span` with an atomic `SuggestedFix` converting every `/|` line in `doc_lines` to `//`.
    fn emitUnattachedDocBlockConvertFix(
        self: *Parser,
        sink: *DiagnosticSink,
        block_span: Span,
        doc_lines: []const ScannedTriviaComment,
        message: []const u8,
        label_text: []const u8,
    ) !void {
        const arena_alloc = sink.arena.asAllocator();
        const labels = try arena_alloc.alloc(LabeledSpan, 1);
        labels[0] = .{
            .span = block_span,
            .label = label_text,
            .style = .primary,
        };
        if (self.interner) |str_interner| {
            const slash_pair_id = try str_interner.intern("//");
            const edits = try arena_alloc.alloc(TextEdit, doc_lines.len);
            for (doc_lines, 0..) |line_item, i| {
                edits[i] = .{
                    .file_id = self.file_id,
                    .start_byte = line_item.start_byte,
                    .end_byte = line_item.start_byte + 2,
                    .replacement_id = slash_pair_id,
                };
            }
            const fixes = try arena_alloc.alloc(SuggestedFix, 1);
            fixes[0] = .{
                .message = "convert unattached `/|` doc comment to ordinary `//` comment",
                .applicability = .machine_applicable,
                .priority = .syntax_canonicalization,
                .edits = edits,
            };
            try sink.emit(.{
                .code = .e0230_unattached_doc_comment,
                .severity = .err,
                .primary_span = block_span,
                .message = message,
                .labels = labels,
                .suggestions = fixes,
            });
        } else {
            try sink.emit(.{
                .code = .e0230_unattached_doc_comment,
                .severity = .err,
                .primary_span = block_span,
                .message = message,
                .labels = labels,
            });
        }
    }

    /// Flushes any pending pure trivia carrier tokens at `self.cursor` into `self.cst`.
    fn flushCarrierTokens(self: *Parser) !void {
        const total_tokens = self.token_buffer.countTokens();
        while (self.cursor < total_tokens) {
            const token_id = TokenIndex.fromInt(self.cursor);
            const record = self.token_buffer.getToken(token_id);
            if (!isCarrierToken(record)) break;
            _ = try self.cst.appendLeafNode(.token_leaf, token_id, .{
                .is_missing_or_injected = true,
            });
            self.cursor += 1;
        }
    }

    /// Returns the `TokenIndex` at `lookahead` non-carrier tokens ahead of `self.cursor`.
    fn peekTokenIndexNth(self: *const Parser, lookahead: usize) TokenIndex {
        const total_tokens = self.token_buffer.countTokens();
        if (total_tokens == 0 or self.cursor >= total_tokens) {
            return TokenIndex.fromInt(@intCast(total_tokens));
        }

        var scan_idx: usize = self.cursor;
        var remaining: usize = lookahead;
        while (scan_idx < total_tokens) : (scan_idx += 1) {
            const candidate_id = TokenIndex.fromInt(@intCast(scan_idx));
            if (isCarrierToken(self.token_buffer.getToken(candidate_id))) continue;
            if (remaining == 0 or scan_idx + 1 == total_tokens) {
                return candidate_id;
            }
            remaining -= 1;
        }
        return TokenIndex.fromInt(@intCast(total_tokens));
    }

    /// Returns the `TokenRecord` at `lookahead` non-carrier tokens ahead of `self.cursor`.
    fn peekNth(self: *const Parser, lookahead: usize) TokenRecord {
        const tok_idx = self.peekTokenIndexNth(lookahead);
        if (tok_idx.asInt() >= self.token_buffer.countTokens()) {
            return .{
                .kind = .eof,
                .flags = .{ .is_synthesized = true },
                .byte_offset = @intCast(self.source.len),
                .byte_len = 0,
                .trivia_span = .{},
            };
        }
        return self.token_buffer.getToken(tok_idx);
    }

    /// Returns the `TokenKind` of the current non-carrier token (`peekNth(0).kind`).
    inline fn peekKind(self: *const Parser) TokenKind {
        return self.peekNth(0).kind;
    }

    /// Returns the `TokenKind` at `lookahead` non-carrier tokens ahead of `self.cursor`.
    inline fn peekKindNth(self: *const Parser, lookahead: usize) TokenKind {
        return self.peekNth(lookahead).kind;
    }

    /// Advances `start_raw` past any carrier tokens, returning the index of the next non-carrier token.
    fn skipCarrierRawIndex(self: *const Parser, start_raw: usize) usize {
        const total_tokens = self.token_buffer.countTokens();
        var scan_idx = start_raw;
        while (scan_idx < total_tokens) : (scan_idx += 1) {
            if (!isCarrierToken(self.token_buffer.getToken(TokenIndex.fromInt(@intCast(scan_idx))))) {
                return scan_idx;
            }
        }
        return total_tokens;
    }

    /// Advances `start_raw` by `count` non-carrier tokens in $O(\text{count})$ raw steps.
    fn advanceNonCarrierRawIndex(self: *const Parser, start_raw: usize, count: usize) usize {
        const total_tokens = self.token_buffer.countTokens();
        var cur_raw = self.skipCarrierRawIndex(start_raw);
        var rem = count;
        while (rem > 0 and cur_raw < total_tokens) : (rem -= 1) {
            cur_raw = self.skipCarrierRawIndex(cur_raw + 1);
        }
        return cur_raw;
    }

    /// Returns the non-carrier `TokenKind` at `raw_idx` (`.eof` when out of bounds).
    inline fn rawTokenKindAt(self: *const Parser, raw_idx: usize) TokenKind {
        const cur_raw = self.skipCarrierRawIndex(raw_idx);
        if (cur_raw >= self.token_buffer.countTokens()) return .eof;
        return self.token_buffer.getToken(TokenIndex.fromInt(@intCast(cur_raw))).kind;
    }

    /// Returns the source `Span` for `token_id`, clamping out-of-bounds synthetic EOF indices.
    fn getTokenSpan(self: *const Parser, token_id: TokenIndex) Span {
        if (token_id.asInt() >= self.token_buffer.countTokens()) {
            const end_off: u32 = @intCast(self.source.len);
            return .{
                .file_id = self.file_id,
                .start_byte = end_off,
                .end_byte = end_off,
            };
        }
        return self.token_buffer.getTokenSpan(self.file_id, token_id);
    }

    /// Returns the UTF-8 source slice of `token_id`.
    fn getTokenLexeme(self: *const Parser, token_id: TokenIndex) []const u8 {
        if (token_id.asInt() >= self.token_buffer.countTokens()) return "";
        const record = self.token_buffer.getToken(token_id);
        const start_off: usize = record.byte_offset;
        const end_off: usize = @min(start_off + @as(usize, record.byte_len), self.source.len);
        return self.source[start_off..end_off];
    }

    /// Returns the UTF-8 source slice of the token at `lookahead` non-carrier tokens ahead.
    fn peekLexemeNth(self: *const Parser, lookahead: usize) []const u8 {
        return self.getTokenLexeme(self.peekTokenIndexNth(lookahead));
    }

    /// Consumes the current non-carrier token (after flushing carriers) and appends a CST leaf node.
    fn consumeLeaf(self: *Parser, cst_kind: CstNodeKind, extra_flags: CstNodeFlags) !TokenIndex {
        try self.flushCarrierTokens();
        const total_tokens = self.token_buffer.countTokens();
        if (self.cursor >= total_tokens) {
            const fallback_tok = TokenIndex.fromInt(@intCast(total_tokens -| 1));
            _ = try self.cst.appendLeafNode(cst_kind, fallback_tok, .{
                .has_error = extra_flags.has_error,
                .is_missing_or_injected = true,
                .is_bracketed = extra_flags.is_bracketed,
                .child_arity_small = extra_flags.child_arity_small,
            });
            return fallback_tok;
        }

        const token_id = TokenIndex.fromInt(self.cursor);
        const record = self.token_buffer.getToken(token_id);
        if (record.flags.has_lexer_error and isIdentifierKind(record.kind)) {
            const lexeme = self.getTokenLexeme(token_id);
            if (self.is_allowing_non_canonical_case or
                self.allowed_non_canonical_types.contains(lexeme) or
                self.allowed_non_canonical_members.contains(lexeme))
            {
                self.suppressCasingWarningAtToken(token_id);
            }
        }
        const is_lexer_non_case_err = record.flags.has_lexer_error and
            (!isIdentifierKind(record.kind) or
                !lexer.classifyIdentifierOrKeyword(self.getTokenLexeme(token_id)).has_case_violation);
        _ = try self.cst.appendLeafNode(cst_kind, token_id, .{
            .has_error = extra_flags.has_error or is_lexer_non_case_err,
            .is_missing_or_injected = extra_flags.is_missing_or_injected or record.flags.is_synthesized,
            .is_bracketed = extra_flags.is_bracketed,
            .child_arity_small = extra_flags.child_arity_small,
        });

        // Advance `self.cursor` across non-EOF tokens (or when more tokens follow):
        if (record.kind != .eof or self.cursor + 1 < total_tokens) {
            self.cursor += 1;
        }
        return token_id;
    }

    /// Starts a pre-order composite CST node after flushing any pending trivia carrier tokens.
    fn startCstNode(self: *Parser, kind: CstNodeKind) !CstNodeIndex {
        try self.flushCarrierTokens();
        return self.cst.startNode(kind, self.peekTokenIndexNth(0));
    }

    /// Inserts a composite CST parent node at `lhs_cst_start` before an already-parsed left-hand child.
    pub fn precedeNode(
        self: *Parser,
        lhs_cst_start: CstNodeIndex,
        lhs_ast_start: usize,
        kind: CstNodeKind,
        token: TokenIndex,
    ) !CstNodeIndex {
        const insert_idx: usize = lhs_cst_start.asInt();
        const old_len: usize = self.cst.countNodes();
        std.debug.assert(insert_idx <= old_len);

        if (old_len >= syntax_arenas.MAX_CST_NODES) return error.CstNodeLimitExceeded;
        try self.cst.nodes.append(self.cst.allocator, .{
            .kind = kind,
            .flags = .{ .is_bracketed = true },
            .token = token,
            .subtree_size = 1,
        });

        if (insert_idx < old_len) {
            const kinds_slice = self.cst.nodes.items(.kind);
            const flags_slice = self.cst.nodes.items(.flags);
            const tokens_slice = self.cst.nodes.items(.token);
            const sizes_slice = self.cst.nodes.items(.subtree_size);

            std.mem.copyBackwards(
                CstNodeKind,
                kinds_slice[insert_idx + 1 .. old_len + 1],
                kinds_slice[insert_idx..old_len],
            );
            std.mem.copyBackwards(
                CstNodeFlags,
                flags_slice[insert_idx + 1 .. old_len + 1],
                flags_slice[insert_idx..old_len],
            );
            std.mem.copyBackwards(
                TokenIndex,
                tokens_slice[insert_idx + 1 .. old_len + 1],
                tokens_slice[insert_idx..old_len],
            );
            std.mem.copyBackwards(
                u32,
                sizes_slice[insert_idx + 1 .. old_len + 1],
                sizes_slice[insert_idx..old_len],
            );

            kinds_slice[insert_idx] = kind;
            flags_slice[insert_idx] = .{ .is_bracketed = true };
            tokens_slice[insert_idx] = token;
            sizes_slice[insert_idx] = 1;
        }

        // Shift `ast_to_cst` origins and CST-indexed `attr_start` fields inside the LHS subtree:
        var ast_idx: usize = lhs_ast_start;
        while (ast_idx < self.ast.ast_to_cst.items.len) : (ast_idx += 1) {
            const origin = self.ast.ast_to_cst.items[ast_idx];
            if (!origin.isNone() and origin.asInt() >= insert_idx) {
                self.ast.ast_to_cst.items[ast_idx] = CstNodeIndex.fromInt(origin.asInt() + 1);
            }
            const node = self.ast.nodes.get(ast_idx);
            if (node.tag == .extern_block_decl and node.lhs.tag == .extra) {
                const base: usize = node.lhs.payload;
                if (base + 3 < self.ast.extra_data.items.len and
                    self.ast.extra_data.items[base + 3] > 0 and
                    self.ast.extra_data.items[base + 2] >= insert_idx)
                {
                    self.ast.extra_data.items[base + 2] += 1;
                }
            } else if (node.tag == .extern_static_decl and node.rhs.tag == .extra) {
                const base: usize = node.rhs.payload;
                if (base + 4 < self.ast.extra_data.items.len and
                    self.ast.extra_data.items[base + 4] > 0 and
                    self.ast.extra_data.items[base + 3] >= insert_idx)
                {
                    self.ast.extra_data.items[base + 3] += 1;
                }
            }
        }
        return lhs_cst_start;
    }

    /// Pushes `state` onto `self.cst.parse_stack`, enforcing `self.options.max_depth` (`E0203`).
    fn pushState(self: *Parser, kind: ParseStateKind, subtree_start: CstNodeIndex) !void {
        if (self.cst.parse_stack.items.len >= self.options.max_depth) {
            return error.ParseDepthExceeded;
        }
        try self.cst.pushParseState(.{
            .kind = kind,
            .subtree_start = subtree_start.asInt(),
        });
    }

    /// Pops `count` frames from `self.cst.parse_stack`.
    fn popStates(self: *Parser, count: usize) void {
        var i: usize = 0;
        while (i < count) : (i += 1) {
            _ = self.cst.popParseState();
        }
    }

    /// Emits `E0201` (`e0201_unexpected_token`) at `token_id` unless it is a pre-diagnosed lexer error.
    fn emitUnexpectedToken(
        self: *Parser,
        token_id: TokenIndex,
        message: []const u8,
        label_text: []const u8,
    ) !void {
        if (token_id.asInt() < self.token_buffer.countTokens()) {
            const record = self.token_buffer.getToken(token_id);
            if (record.kind == .invalid_token and record.flags.has_lexer_error) {
                return;
            }
        }
        const sink = self.diagnostic_sink orelse return;
        const token_span = self.getTokenSpan(token_id);
        const labels = [_]LabeledSpan{.{
            .span = token_span,
            .label = label_text,
            .style = .primary,
        }};
        try sink.emit(.{
            .code = .e0201_unexpected_token,
            .severity = .err,
            .primary_span = token_span,
            .labels = &labels,
            .message = message,
        });
    }

    /// Emits `E0202` (`e0202_unclosed_delimiter`) with primary span at cursor and secondary at `open_tok`.
    fn emitUnclosedDelimiter(
        self: *Parser,
        open_tok: TokenIndex,
        expected_close_desc: []const u8,
    ) !void {
        const sink = self.diagnostic_sink orelse return;
        const current_tok = self.peekTokenIndexNth(0);
        const current_span = self.getTokenSpan(current_tok);
        const open_span = self.getTokenSpan(open_tok);
        const labels = [_]LabeledSpan{
            .{
                .span = current_span,
                .label = expected_close_desc,
                .style = .primary,
            },
            .{
                .span = open_span,
                .label = "unclosed delimiter opened here",
                .style = .secondary,
            },
        };
        try sink.emit(.{
            .code = .e0202_unclosed_delimiter,
            .severity = .err,
            .primary_span = current_span,
            .message = "unclosed block, group, or generic delimiter",
            .labels = &labels,
        });
    }

    /// Emits `E0203` (`e0203_parse_depth_exceeded`) once and non-recursively skips balanced tokens.
    fn recoverDepthOverflow(
        self: *Parser,
        cst_start: CstNodeIndex,
        stop_set: TokenSet128,
        hole_tag: AstTag,
    ) !NodeIndex {
        const err_tok = self.peekTokenIndexNth(0);
        if (!self.is_recovering_depth_overflow) {
            self.is_recovering_depth_overflow = true;
            if (self.diagnostic_sink) |sink| {
                const err_span = self.getTokenSpan(err_tok);
                const labels = [_]LabeledSpan{.{
                    .span = err_span,
                    .label = "maximum parser recursion depth exceeded here",
                    .style = .primary,
                }};
                try sink.emit(.{
                    .code = .e0203_parse_depth_exceeded,
                    .severity = .err,
                    .primary_span = err_span,
                    .message = "parser recursion depth limit exceeded",
                    .labels = &labels,
                });
            }
        }

        // Non-recursively consume balanced delimiter groups until reaching `stop_set` at depth 0:
        var delim_depth: u32 = 0;
        var has_consumed_any = false;
        while (self.peekKind() != .eof) {
            const cur_kind = self.peekKind();
            if (delim_depth == 0) {
                if (cur_kind == .rbrace or
                    cur_kind == .rparen or
                    cur_kind == .rbracket or
                    cur_kind == .semi or
                    cur_kind == .comma)
                {
                    break;
                }
                if (has_consumed_any and stop_set.contains(cur_kind)) {
                    break;
                }
            }
            if (cur_kind == .lbrace or cur_kind == .lparen or cur_kind == .lbracket) {
                delim_depth += 1;
            } else if (cur_kind == .rbrace or cur_kind == .rparen or cur_kind == .rbracket) {
                if (delim_depth == 0) break;
                delim_depth -= 1;
            }
            _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
            has_consumed_any = true;
        }

        self.cst.nodes.items(.kind)[cst_start.asInt()] = .invalid_parse_subtree;
        self.cst.finishNode(cst_start, .{ .has_error = true });
        return self.ast.appendNodeWithCst(.{
            .tag = hole_tag,
            .main_token = err_tok,
        }, cst_start);
    }

    /// Appends `lint_cand` to `raw_lint_candidates_out` (`CompilerDb`) or materializes into `diagnostic_sink`.
    fn recordOrEmitParserLintCandidate(self: *Parser, lint_cand: RawLintCandidate) !void {
        if (self.options.is_c_import_virtual) return;
        if (self.options.raw_lint_candidates_out) |raw_out| {
            try raw_out.append(self.token_buffer.allocator, lint_cand);
            return;
        }
        if (lint_cand.rule_id != .non_canonical_case) return;
        if (self.diagnostic_sink) |sink| {
            try lint_filter.materializeLexCstLintCandidate(
                self.source,
                self.file_id,
                self.interner,
                lint_cand,
                sink,
            );
        }
    }

    /// Checks a value-binding identifier token for `W0203` (`single-char-ident`, `DR-25` §2.2).
    fn checkSingleCharBinding(self: *Parser, token_id: TokenIndex, binding_role: u16) !void {
        if (self.options.is_c_import_virtual or self.is_in_extern_context or token_id.isNone()) return;
        const ident_str = self.getTokenLexeme(token_id);
        if (ident_str.len == 0 or (ident_str.len == 1 and ident_str[0] == '_')) return;
        const ALLOWED_SINGLE_CHAR_MASK: u32 =
            (@as(u32, 1) << ('i' - 'a')) |
            (@as(u32, 1) << ('j' - 'a')) |
            (@as(u32, 1) << ('k' - 'a')) |
            (@as(u32, 1) << ('n' - 'a')) |
            (@as(u32, 1) << ('x' - 'a')) |
            (@as(u32, 1) << ('y' - 'a')) |
            (@as(u32, 1) << ('z' - 'a')) |
            (@as(u32, 1) << ('w' - 'a'));
        if (ident_str.len == 1 and ident_str[0] >= 'a' and ident_str[0] <= 'z') {
            if ((ALLOWED_SINGLE_CHAR_MASK & (@as(u32, 1) << @intCast(ident_str[0] - 'a'))) != 0) return;
        } else if (ident_str.len > 1) {
            const cp_len = std.unicode.utf8CountCodepoints(ident_str) catch 2;
            if (cp_len != 1) return;
        }
        if (self.interner) |str_interner| {
            if (self.options.lint_settings.isAllowedIdentName(str_interner, ident_str)) return;
        }
        const tok_span = self.getTokenSpan(token_id);
        try self.recordOrEmitParserLintCandidate(.{
            .rule_id = .single_char_ident,
            .fix_kind = 0,
            .aux_u16 = binding_role,
            .start_byte = tok_span.start_byte,
            .end_byte = tok_span.end_byte,
            .node_or_tok = token_id.asInt(),
            .aux_payload = 0,
        });
    }

    /// Emits `W0202` (`fix_kind = 10`) when a function or closure specifies an explicit `-> unit` / `-> ()` return type.
    fn maybeEmitRedundantUnitReturn(
        self: *Parser,
        prev_end_byte: u32,
        arrow_tok: TokenIndex,
        ret_type_node: NodeIndex,
    ) !void {
        if (self.options.is_c_import_virtual or ret_type_node.isNone() or
            ret_type_node.asInt() >= self.ast.countNodes() or self.cursor == 0)
        {
            return;
        }
        const ret_node = self.ast.getNode(ret_type_node);
        const last_tok_span = self.getTokenSpan(TokenIndex.fromInt(self.cursor - 1));
        const is_bare_unit = switch (ret_node.tag) {
            .prim_type => !ret_node.main_token.isNone() and
                std.mem.eql(u8, self.getTokenLexeme(ret_node.main_token), "unit") and
                self.getTokenSpan(ret_node.main_token).end_byte == last_tok_span.end_byte,
            .tuple_type => ret_node.lhs.tag == .none and ret_node.rhs.tag == .none,
            else => false,
        };
        if (!is_bare_unit) return;

        const arrow_span = self.getTokenSpan(arrow_tok);
        const ret_end_byte = last_tok_span.end_byte;
        const has_cmt = hasCommentMarkerInSlice(self.source, prev_end_byte, ret_end_byte);
        try self.recordOrEmitParserLintCandidate(.{
            .rule_id = .non_idiomatic_syntax,
            .fix_kind = 10,
            .start_byte = arrow_span.start_byte,
            .end_byte = ret_end_byte,
            .node_or_tok = ret_type_node.asInt(),
            .aux_payload = if (has_cmt) std.math.maxInt(u64) else prev_end_byte,
        });
    }

    /// Emits or updates in-place `W0201` (`w0201_non_canonical_identifier_case`) for `token_id`.
    fn emitOrUpdateCasingWarning(
        self: *Parser,
        token_id: TokenIndex,
        expected_case: IdentifierCase,
    ) !void {
        if (!self.options.is_casing_warning_enabled or self.options.is_c_import_virtual) return;
        if (self.options.raw_lint_candidates_out) |raw_out| {
            const ident_span = self.getTokenSpan(token_id);
            const case_fix_kind: u8 = switch (expected_case) {
                .snake_case => 1,
                .pascal_case => 2,
                .screaming_snake_case => 3,
                .reserved_or_wildcard => 0,
            };
            try raw_out.append(self.token_buffer.allocator, .{
                .rule_id = .non_canonical_case,
                .fix_kind = case_fix_kind,
                .start_byte = ident_span.start_byte,
                .end_byte = ident_span.end_byte,
                .node_or_tok = token_id.asInt(),
            });
            return;
        }
        const sink = self.diagnostic_sink orelse return;
        const ident_span = self.getTokenSpan(token_id);
        const lexeme = self.getTokenLexeme(token_id);

        const label_msg = switch (expected_case) {
            .snake_case => "value/function/field/module identifiers must use `snake_case`",
            .pascal_case => "type/trait/variant identifiers must use `PascalCase` without underscores",
            .screaming_snake_case => "constant identifiers must use `SCREAMING_SNAKE_CASE`",
            .reserved_or_wildcard => "identifier does not follow canonical CoreX casing",
        };

        var fix_slice: []const SuggestedFix = &.{};
        var local_edit: [1]TextEdit = undefined;
        var local_fix: [1]SuggestedFix = undefined;
        if (self.interner) |str_interner| {
            const converted = switch (expected_case) {
                .snake_case => try lexer.toSnakeCase(sink.arena.asAllocator(), lexeme),
                .pascal_case => try lexer.toPascalCase(sink.arena.asAllocator(), lexeme),
                .screaming_snake_case => try lexer.toScreamingSnakeCase(sink.arena.asAllocator(), lexeme),
                .reserved_or_wildcard => lexeme,
            };
            local_edit[0] = .{
                .file_id = self.file_id,
                .start_byte = ident_span.start_byte,
                .end_byte = ident_span.end_byte,
                .replacement_id = try str_interner.intern(converted),
            };
            local_fix[0] = .{
                .message = "convert identifier to canonical CoreX casing",
                .applicability = .machine_applicable,
                .priority = .lint_idiom,
                .edits = &local_edit,
            };
            fix_slice = &local_fix;
        }

        // Update any existing `lexer` `W0201` at `ident_span` in-place with the slot-specific autofix:
        for (sink.diagnostics.items) |*existing_diag| {
            if (existing_diag.code == .w0201_non_canonical_identifier_case and
                existing_diag.primary_span.file_id == ident_span.file_id and
                existing_diag.primary_span.start_byte == ident_span.start_byte and
                existing_diag.primary_span.end_byte == ident_span.end_byte)
            {
                const cloned_labels = try sink.arena.allocSlice(LabeledSpan, 1);
                cloned_labels[0] = .{
                    .span = ident_span,
                    .label = try sink.arena.dupe(u8, label_msg),
                    .style = .primary,
                };
                existing_diag.labels = cloned_labels;

                if (fix_slice.len > 0) {
                    const cloned_fixes = try sink.arena.allocSlice(SuggestedFix, 1);
                    cloned_fixes[0] = .{
                        .message = try sink.arena.dupe(u8, fix_slice[0].message),
                        .applicability = fix_slice[0].applicability,
                        .priority = fix_slice[0].priority,
                        .edits = try sink.arena.dupe(TextEdit, fix_slice[0].edits),
                    };
                    existing_diag.suggestions = cloned_fixes;
                }
                return;
            }
        }

        const primary_labels = [_]LabeledSpan{.{
            .span = ident_span,
            .label = label_msg,
            .style = .primary,
        }};
        try sink.emit(.{
            .code = .w0201_non_canonical_identifier_case,
            .severity = .warning,
            .primary_span = ident_span,
            .message = "identifier does not follow canonical CoreX casing",
            .labels = &primary_labels,
            .suggestions = fix_slice,
        });
    }

    /// Emits a parser diagnostic at `primary_span` with an optional `.machine_applicable` `TextEdit`.
    fn emitDiagnosticWithFix(
        self: *Parser,
        code: DiagnosticCode,
        primary_span: Span,
        message: []const u8,
        label_text: []const u8,
        opt_fix_span: ?Span,
        opt_replacement: ?[]const u8,
        opt_fix_message: ?[]const u8,
    ) !void {
        self.cst.has_parse_errors = true;
        const sink = self.diagnostic_sink orelse return;
        const labels = [_]LabeledSpan{.{
            .span = primary_span,
            .label = label_text,
            .style = .primary,
        }};
        var fix_slice: []const SuggestedFix = &.{};
        var local_edit: [1]TextEdit = undefined;
        var local_fix: [1]SuggestedFix = undefined;
        if (opt_fix_span != null and opt_replacement != null and self.interner != null) {
            const fix_span = opt_fix_span.?;
            local_edit[0] = .{
                .file_id = self.file_id,
                .start_byte = fix_span.start_byte,
                .end_byte = fix_span.end_byte,
                .replacement_id = try self.interner.?.intern(opt_replacement.?),
            };
            local_fix[0] = .{
                .message = opt_fix_message orelse "replace with canonical CoreX syntax",
                .applicability = .machine_applicable,
                .priority = .syntax_canonicalization,
                .edits = &local_edit,
            };
            fix_slice = &local_fix;
        }
        try sink.emit(.{
            .code = code,
            .severity = .err,
            .primary_span = primary_span,
            .message = message,
            .labels = &labels,
            .suggestions = fix_slice,
        });
    }

    /// Emits `E0219` (`e0219_retired_logical_or`) for an infix `||` token with a spacing-safe `or` autofix.
    fn emitRetiredLogicalOr(self: *Parser, op_tok: TokenIndex) !void {
        const op_span = self.getTokenSpan(op_tok);
        const needs_left_space = op_span.start_byte > 0 and
            op_span.start_byte <= self.source.len and
            isAsciiIdentContinue(self.source[op_span.start_byte - 1]);
        const needs_right_space = op_span.end_byte < self.source.len and
            isAsciiIdentContinue(self.source[op_span.end_byte]);
        const replacement: []const u8 = if (needs_left_space and needs_right_space)
            " or "
        else if (needs_left_space)
            " or"
        else if (needs_right_space)
            "or "
        else
            "or";
        try self.emitDiagnosticWithFix(
            .e0219_retired_logical_or,
            op_span,
            "infix `||` logical OR operator has been retired; use `or` instead (`||` is reserved for 0-argument closures)",
            "retired logical `||`; write `or` here",
            op_span,
            replacement,
            "replace `||` with `or`",
        );
    }

    /// Emits `E0215` (`e0215_invalid_walrus_position`) for a non-dominating or misplaced `:=` binding (`SW-035`).
    fn emitWalrusPositionError(
        self: *Parser,
        err_span: Span,
        label_text: []const u8,
        help_note: []const u8,
    ) !void {
        self.cst.has_parse_errors = true;
        const sink = self.diagnostic_sink orelse return;
        const labels = [_]LabeledSpan{.{
            .span = err_span,
            .label = label_text,
            .style = .primary,
        }};
        const notes = [_][]const u8{help_note};
        try sink.emit(.{
            .code = .e0215_invalid_walrus_position,
            .severity = .err,
            .primary_span = err_span,
            .message = "`:=` expression binding is only valid where initialization strictly dominates its lexical scope (`SW-035`)",
            .labels = &labels,
            .notes = &notes,
        });
    }

    /// Parses retired `if let` / `while let`, emitting `E0216` with a `.machine_applicable` `is` rewrite.
    fn parseRetiredIfWhileLet(
        self: *Parser,
        cond_cst: CstNodeIndex,
        keyword_label: []const u8,
        has_error: *bool,
    ) anyerror!NodeIndex {
        const let_tok = try self.consumeLeaf(.token_leaf, .{});
        const let_span = self.getTokenSpan(let_tok);

        const pat_start_tok = self.peekTokenIndexNth(0);
        const saved_cond_header = self.is_in_cond_header;
        self.is_in_cond_header = false;
        const pat_node = blk_pat: {
            defer self.is_in_cond_header = saved_cond_header;
            break :blk_pat try self.parsePatternWithOptions(false, true);
        };
        const pat_end_tok = if (self.cursor > 0)
            TokenIndex.fromInt(self.cursor - 1)
        else
            pat_start_tok;

        var has_inner_err = false;
        _ = try self.expectToken(
            .eq,
            &has_inner_err,
            "expected `=` after retired `let` condition pattern",
            "expected `=` here",
        );

        const rhs_start_tok = self.peekTokenIndexNth(0);
        const rhs_expr = blk_rhs: {
            self.is_in_cond_header = false;
            defer self.is_in_cond_header = saved_cond_header;
            break :blk_rhs try self.parseExprBp(6, false);
        };
        const rhs_end_tok = if (self.cursor > 0)
            TokenIndex.fromInt(self.cursor - 1)
        else
            rhs_start_tok;

        const pat_start_span = self.getTokenSpan(pat_start_tok);
        const pat_end_span = self.getTokenSpan(pat_end_tok);
        const rhs_start_span = self.getTokenSpan(rhs_start_tok);
        const rhs_end_span = self.getTokenSpan(rhs_end_tok);
        const replace_end = @max(let_span.end_byte, rhs_end_span.end_byte);
        const replace_span = Span.init(self.file_id, let_span.start_byte, replace_end);

        if (self.diagnostic_sink) |sink| {
            var fix_slice: []const SuggestedFix = &.{};
            var local_edit: [1]TextEdit = undefined;
            var local_fix: [1]SuggestedFix = undefined;

            if (!has_inner_err and
                self.interner != null and
                pat_start_span.start_byte <= pat_end_span.end_byte and
                pat_end_span.end_byte <= self.source.len and
                rhs_start_span.start_byte <= rhs_end_span.end_byte and
                rhs_end_span.end_byte <= self.source.len)
            {
                const str_interner = self.interner.?;
                const pat_raw = self.source[pat_start_span.start_byte..pat_end_span.end_byte];
                const rhs_raw = self.source[rhs_start_span.start_byte..rhs_end_span.end_byte];
                const pat_text = std.mem.trim(u8, pat_raw, " \t\r\n");
                const rhs_text = std.mem.trim(u8, rhs_raw, " \t\r\n");
                if (pat_text.len > 0 and rhs_text.len > 0) {
                    const needs_pat_parens = std.mem.indexOfScalar(u8, pat_text, '{') != null or
                        std.mem.indexOfScalar(u8, pat_text, '|') != null;
                    const rhs_tag = self.ast.getNode(rhs_expr).tag;
                    const needs_rhs_parens = rhs_tag == .binary_expr or rhs_tag == .is_expr;
                    const arena_alloc = sink.arena.asAllocator();
                    const rewritten = if (needs_rhs_parens and needs_pat_parens)
                        try std.fmt.allocPrint(arena_alloc, "({s}) is ({s})", .{ rhs_text, pat_text })
                    else if (needs_rhs_parens)
                        try std.fmt.allocPrint(arena_alloc, "({s}) is {s}", .{ rhs_text, pat_text })
                    else if (needs_pat_parens)
                        try std.fmt.allocPrint(arena_alloc, "{s} is ({s})", .{ rhs_text, pat_text })
                    else
                        try std.fmt.allocPrint(arena_alloc, "{s} is {s}", .{ rhs_text, pat_text });

                    local_edit[0] = .{
                        .file_id = self.file_id,
                        .start_byte = replace_span.start_byte,
                        .end_byte = replace_span.end_byte,
                        .replacement_id = try str_interner.intern(rewritten),
                    };
                    local_fix[0] = .{
                        .message = "rewrite retired `let` condition using `is` pattern matching",
                        .applicability = .machine_applicable,
                        .priority = .syntax_canonicalization,
                        .edits = &local_edit,
                    };
                    fix_slice = &local_fix;
                }
            }

            const labels = [_]LabeledSpan{.{
                .span = replace_span,
                .label = "retired conditional `let` syntax; write `<scrutinee> is <pattern>` instead",
                .style = .primary,
            }};
            const headline = if (std.mem.eql(u8, keyword_label, "while"))
                "`while let` has been retired; use `while expr is Pattern` instead"
            else
                "`if let` has been retired; use `if expr is Pattern` instead";
            try sink.emit(.{
                .code = .e0216_retired_if_while_let,
                .severity = .err,
                .primary_span = replace_span,
                .message = headline,
                .labels = &labels,
                .suggestions = fix_slice,
            });
        }

        has_error.* = true;
        var cond_expr = try self.ast.appendNodeWithCst(.{
            .tag = .is_expr,
            .main_token = let_tok,
            .lhs = PackedOperand.initNode(rhs_expr),
            .rhs = PackedOperand.initNode(pat_node),
        }, cond_cst);

        // Consume any trailing `and` / `or` guard conjuncts in the `if`/`while` condition header:
        self.is_in_cond_header = true;
        defer self.is_in_cond_header = saved_cond_header;
        while (self.peekKind() == .kw_and or
            self.peekKind() == .kw_or or
            self.peekKind() == .pipepipe)
        {
            const logic_tok = try self.consumeLeaf(.token_leaf, .{});
            const logic_kind = self.token_buffer.getToken(logic_tok).kind;
            if (logic_kind == .pipepipe) {
                try self.emitRetiredLogicalOr(logic_tok);
            }
            const right_bp: u8 = if (logic_kind == .kw_and) 5 else 3;
            const guard_rhs = try self.parseExprBp(right_bp, false);
            cond_expr = try self.ast.appendNodeWithCst(.{
                .tag = .binary_expr,
                .main_token = logic_tok,
                .lhs = PackedOperand.initNode(cond_expr),
                .rhs = PackedOperand.initNode(guard_rhs),
            }, cond_cst);
        }
        return cond_expr;
    }

    /// Returns `true` if `lexeme` is an ASCII `[A-Z][0-9]*` identifier (valid as both `PascalCase` and `SCREAMING_SNAKE_CASE`).
    fn isCanonicalSingleCapConstIdent(lexeme: []const u8) bool {
        if (lexeme.len == 0 or !std.ascii.isUpper(lexeme[0])) return false;
        for (lexeme[1..]) |ch| {
            if (!std.ascii.isDigit(ch)) return false;
        }
        return true;
    }

    /// Consumes a declaration identifier, recovering cross-namespace and hybrid casing violations via `W0201`.
    fn expectIdentifierWithCasing(
        self: *Parser,
        expected_kind: TokenKind,
        expected_case: IdentifierCase,
        has_error: *bool,
        missing_msg: []const u8,
    ) !TokenIndex {
        return self.expectIdentifierSlotWithCasing(expected_kind, expected_case, true, has_error, missing_msg);
    }

    /// Consumes a reference-site identifier, suppressing duplicate `W0201` candidates in `CompilerDb` mode.
    fn expectIdentifierRefWithCasing(
        self: *Parser,
        expected_kind: TokenKind,
        expected_case: IdentifierCase,
        has_error: *bool,
        missing_msg: []const u8,
    ) !TokenIndex {
        return self.expectIdentifierSlotWithCasing(expected_kind, expected_case, false, has_error, missing_msg);
    }

    /// Shared implementation for `expectIdentifierWithCasing` (`is_decl_site == true`) and reference sites.
    fn expectIdentifierSlotWithCasing(
        self: *Parser,
        expected_kind: TokenKind,
        expected_case: IdentifierCase,
        is_decl_site: bool,
        has_error: *bool,
        missing_msg: []const u8,
    ) !TokenIndex {
        const cur_rec = self.peekNth(0);
        if (isIdentifierKind(cur_rec.kind)) {
            const preview_lexeme = self.peekLexemeNth(0);
            const is_c_alias = expected_case == .pascal_case and CANONICAL_C_TYPE_ALIASES.has(preview_lexeme);
            const is_single_cap_const = expected_case == .screaming_snake_case and
                cur_rec.kind == .type_ident and isCanonicalSingleCapConstIdent(preview_lexeme);
            const is_intrinsic_exempt = self.is_in_extern_context or self.has_link_name_exemption or is_c_alias;
            if (self.options.raw_lint_candidates_out != null) {
                const tok_id = try self.consumeLeaf(.token_leaf, .{});
                if (is_decl_site and !is_intrinsic_exempt and !is_single_cap_const) {
                    const cls = lexer.classifyIdentifierOrKeyword(preview_lexeme);
                    const is_delta_snake = preview_lexeme.len >= 3 and
                        (std.mem.startsWith(u8, preview_lexeme, "\xCE\x94") or
                            std.mem.startsWith(u8, preview_lexeme, "_\xCE\x94")) and
                        expected_case == .snake_case and !cls.has_case_violation;
                    if (!is_delta_snake and (cur_rec.kind != expected_kind or cls.has_case_violation)) {
                        try self.emitOrUpdateCasingWarning(tok_id, expected_case);
                    }
                }
                return tok_id;
            }
            if (is_single_cap_const) {
                return self.consumeLeaf(.token_leaf, .{});
            }
            const is_exempt_type = expected_case == .pascal_case and
                (is_c_alias or self.allowed_non_canonical_types.contains(preview_lexeme));
            const is_exempt_member = expected_case == .snake_case and
                self.allowed_non_canonical_members.contains(preview_lexeme);
            if (is_intrinsic_exempt or self.is_allowing_non_canonical_case or is_exempt_type or is_exempt_member) {
                const tok_id = try self.consumeLeaf(.token_leaf, .{});
                self.suppressCasingWarningAtToken(tok_id);
                if ((self.is_allowing_non_canonical_case or is_intrinsic_exempt) and
                    self.is_in_full_parse and preview_lexeme.len > 0)
                {
                    if (expected_case == .pascal_case) {
                        try self.allowed_non_canonical_types.put(self.ast.allocator, preview_lexeme, {});
                    } else {
                        try self.allowed_non_canonical_members.put(self.ast.allocator, preview_lexeme, {});
                    }
                }
                return tok_id;
            }
        }
        if (cur_rec.kind == expected_kind) {
            const tok_id = try self.consumeLeaf(.token_leaf, .{});
            if (cur_rec.flags.has_lexer_error and
                lexer.classifyIdentifierOrKeyword(self.getTokenLexeme(tok_id)).has_case_violation)
            {
                try self.emitOrUpdateCasingWarning(tok_id, expected_case);
            }
            return tok_id;
        }
        if (isIdentifierKind(cur_rec.kind)) {
            const tok_id = try self.consumeLeaf(.token_leaf, .{});
            try self.emitOrUpdateCasingWarning(tok_id, expected_case);
            return tok_id;
        }
        has_error.* = true;
        const err_tok = self.peekTokenIndexNth(0);
        try self.emitUnexpectedToken(err_tok, missing_msg, "expected identifier here");
        return err_tok;
    }

    /// Removes any pre-emitted lexer `W0201` casing warning at `token_id` for foreign `extern` or `@allow` symbols.
    fn suppressCasingWarningAtToken(self: *Parser, token_id: TokenIndex) void {
        const sink = self.diagnostic_sink orelse return;
        const ident_span = self.getTokenSpan(token_id);
        var diag_idx: usize = 0;
        while (diag_idx < sink.diagnostics.items.len) {
            const existing_diag = sink.diagnostics.items[diag_idx];
            if (existing_diag.code == .w0201_non_canonical_identifier_case and
                existing_diag.primary_span.file_id == ident_span.file_id and
                existing_diag.primary_span.start_byte == ident_span.start_byte and
                existing_diag.primary_span.end_byte == ident_span.end_byte)
            {
                _ = sink.diagnostics.orderedRemove(diag_idx);
                sink.warning_count -|= 1;
            } else {
                diag_idx += 1;
            }
        }
    }

    /// Consumes a foreign `extern` symbol identifier (`CreateFileW`, `sqlite3_open_v2`, `_errno`) without `W0201`.
    fn expectExternSymbolIdentifier(
        self: *Parser,
        has_error: *bool,
        missing_msg: []const u8,
    ) !TokenIndex {
        if (isIdentifierKind(self.peekKind())) {
            const tok_id = try self.consumeLeaf(.token_leaf, .{});
            self.suppressCasingWarningAtToken(tok_id);
            if (self.is_in_full_parse) {
                const sym_lexeme = self.getTokenLexeme(tok_id);
                if (sym_lexeme.len > 0) {
                    try self.allowed_non_canonical_members.put(self.ast.allocator, sym_lexeme, {});
                }
            }
            return tok_id;
        }
        has_error.* = true;
        const err_tok = self.peekTokenIndexNth(0);
        try self.emitUnexpectedToken(err_tok, missing_msg, "expected identifier here");
        return err_tok;
    }

    /// Consumes `expected_kind` if present; otherwise emits `E0201` and marks `has_error = true`.
    fn expectToken(
        self: *Parser,
        expected_kind: TokenKind,
        has_error: *bool,
        message: []const u8,
        label_text: []const u8,
    ) !TokenIndex {
        if (self.peekKind() == expected_kind) {
            return self.consumeLeaf(.token_leaf, .{});
        }
        has_error.* = true;
        const err_tok = self.peekTokenIndexNth(0);
        try self.emitUnexpectedToken(err_tok, message, label_text);
        return err_tok;
    }

    /// Consumes `close_kind` if present; otherwise emits `E0202` pointing back to `open_tok`.
    fn expectClosingDelimiter(
        self: *Parser,
        close_kind: TokenKind,
        open_tok: TokenIndex,
        has_error: *bool,
        expected_desc: []const u8,
    ) !void {
        if (self.peekKind() == close_kind) {
            const close_rec = self.peekNth(0);
            if (close_rec.flags.is_synthesized) {
                has_error.* = true;
                try self.emitUnclosedDelimiter(open_tok, expected_desc);
            }
            _ = try self.consumeLeaf(.token_leaf, .{});
            return;
        }
        has_error.* = true;
        try self.emitUnclosedDelimiter(open_tok, expected_desc);
    }

    /// Skips tokens into an `.invalid_parse_subtree` until reaching `consume_set` or `stop_set`.
    fn skipToRecoveryAnchor(
        self: *Parser,
        consume_set: TokenSet128,
        stop_set: TokenSet128,
        is_rbrace_consumable: bool,
    ) !void {
        const cur_kind = self.peekKind();
        if (cur_kind == .eof) return;
        if (consume_set.contains(cur_kind)) {
            _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
            return;
        }
        if (stop_set.contains(cur_kind) and !(is_rbrace_consumable and cur_kind == .rbrace)) {
            return;
        }

        const err_cst = try self.startCstNode(.invalid_parse_subtree);
        var has_consumed_any = false;
        var nested_depth: u32 = 0;

        while (self.peekKind() != .eof) {
            const kind = self.peekKind();
            if (nested_depth == 0) {
                if (consume_set.contains(kind)) {
                    _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                    break;
                }
                if (has_consumed_any and stop_set.contains(kind)) {
                    break;
                }
                if (!is_rbrace_consumable and (kind == .rbrace or kind == .rparen or kind == .rbracket)) {
                    if (!has_consumed_any and !stop_set.contains(kind)) {
                        _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                    }
                    break;
                }
            }

            if (kind == .lbrace or kind == .lparen or kind == .lbracket) {
                nested_depth += 1;
            } else if (kind == .rbrace or kind == .rparen or kind == .rbracket) {
                if (nested_depth > 0) nested_depth -= 1;
            }
            _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
            has_consumed_any = true;
        }
        self.cst.finishNode(err_cst, .{ .has_error = true });
    }

    /// Parses a sequence of `@attr(key: val)` annotations into `self.cst` (`ADR-22E`).
    fn parseAttributes(self: *Parser, has_error: *bool) anyerror!void {
        _ = try self.parseAttributesWithSlice(has_error);
    }

    /// Parses `( [ [IDENT ":"] Expr { "," [IDENT ":"] Expr } [","] ] )` on an attribute and returns its `end_byte`.
    fn parseAttributeArgList(self: *Parser, has_attr_err: *bool) anyerror!u32 {
        const open_paren = try self.consumeLeaf(.token_leaf, .{});
        while (self.peekKind() != .rparen and
            self.peekKind() != .rbrace and
            self.peekKind() != .eof)
        {
            const loop_start = self.cursor;
            if (isIdentifierKind(self.peekKind()) and
                (self.peekKindNth(1) == .eq or self.peekKindNth(1) == .colon))
            {
                _ = try self.consumeLeaf(.token_leaf, .{});
                const sep_tok = try self.consumeLeaf(.token_leaf, .{});
                if (self.token_buffer.getToken(sep_tok).kind == .eq) {
                    has_attr_err.* = true;
                    const eq_span = self.getTokenSpan(sep_tok);
                    try self.emitDiagnosticWithFix(
                        .e0223_retired_attribute_eq,
                        eq_span,
                        "`=` key-value separator inside `@attr(…)` has been retired; use `:` instead",
                        "retired `=` in attribute argument; write `:`",
                        eq_span,
                        ":",
                        "replace `=` with `:`",
                    );
                }
            }
            _ = try self.parseExpr(true);
            if (self.peekKind() == .comma) {
                _ = try self.consumeLeaf(.token_leaf, .{});
            } else {
                break;
            }
            if (self.cursor == loop_start) break;
        }
        const close_tok = self.peekTokenIndexNth(0);
        const has_close_paren = self.peekKind() == .rparen;
        try self.expectClosingDelimiter(
            .rparen,
            open_paren,
            has_attr_err,
            "expected `)` to close attribute argument list",
        );
        return if (has_close_paren)
            self.getTokenSpan(close_tok).end_byte
        else
            self.getTokenSpan(open_paren).end_byte;
    }

    /// Parses a sequence of `@attr(key: val)` annotations and returns their CST slice descriptor (`ADR-24C`).
    fn parseAttributesWithSlice(self: *Parser, has_error: *bool) anyerror!ParsedAttrSlice {
        var result: ParsedAttrSlice = .{};
        while (self.peekKind() == .at) {
            const attr_cst = try self.startCstNode(.attribute);
            if (result.attr_len == 0) {
                result.attr_start = attr_cst.asInt();
            }
            result.attr_len += 1;
            var has_attr_err = false;
            const at_tok = try self.consumeLeaf(.token_leaf, .{});
            const at_span = self.getTokenSpan(at_tok);

            // Foreign grouped `@[…]` or `@(…)` wrapper (`ADR-24C` `E0239`):
            if (self.peekKind() == .lbracket or self.peekKind() == .lparen) {
                has_attr_err = true;
                has_error.* = true;
                const is_bracket = self.peekKind() == .lbracket;
                const close_kind: TokenKind = if (is_bracket) .rbracket else .rparen;
                const open_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });

                var inner_spans: std.ArrayListUnmanaged(Span) = .empty;
                defer inner_spans.deinit(self.ast.allocator);
                var had_inner_err = false;

                while (self.peekKind() != close_kind and
                    self.peekKind() != .rbrace and
                    self.peekKind() != .eof)
                {
                    const loop_start = self.cursor;
                    if (self.peekKind() == .at) {
                        _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                    }
                    if (isIdentifierKind(self.peekKind()) or isKeywordKind(self.peekKind())) {
                        const inner_name_tok = try self.consumeLeaf(.token_leaf, .{});
                        const inner_name_span = self.getTokenSpan(inner_name_tok);
                        var entry_end = inner_name_span.end_byte;
                        if (self.peekKind() == .lparen) {
                            entry_end = try self.parseAttributeArgList(&had_inner_err);
                        }
                        try inner_spans.append(
                            self.ast.allocator,
                            Span.init(self.file_id, inner_name_span.start_byte, entry_end),
                        );
                    } else {
                        had_inner_err = true;
                        _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                    }
                    if (self.peekKind() == .comma) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                    } else {
                        break;
                    }
                    if (self.cursor == loop_start) break;
                }

                const close_tok = self.peekTokenIndexNth(0);
                const has_close = self.peekKind() == close_kind;
                try self.expectClosingDelimiter(
                    close_kind,
                    open_tok,
                    &had_inner_err,
                    if (is_bracket) "expected `]` to close `@[…]` attribute list" else "expected `)` to close `@(…)` attribute list",
                );
                const wrapper_end: u32 = if (has_close)
                    self.getTokenSpan(close_tok).end_byte
                else
                    self.getTokenSpan(open_tok).end_byte;
                const wrapper_span = Span.init(self.file_id, at_span.start_byte, wrapper_end);

                var opt_unwrapped: ?[]const u8 = null;
                if (!had_inner_err and
                    self.diagnostic_sink != null and
                    !hasCommentMarkerInSlice(self.source, wrapper_span.start_byte, wrapper_span.end_byte))
                {
                    const arena_alloc = self.diagnostic_sink.?.arena.asAllocator();
                    var unwrap_buf: std.ArrayListUnmanaged(u8) = .empty;
                    for (inner_spans.items, 0..) |entry_span, entry_idx| {
                        if (entry_idx > 0) try unwrap_buf.append(arena_alloc, ' ');
                        try unwrap_buf.append(arena_alloc, '@');
                        try unwrap_buf.appendSlice(
                            arena_alloc,
                            self.source[@intCast(entry_span.start_byte)..@intCast(entry_span.end_byte)],
                        );
                    }
                    opt_unwrapped = unwrap_buf.items;
                }
                try self.emitDiagnosticWithFix(
                    .e0239_retired_layout_or_link_attribute,
                    wrapper_span,
                    if (is_bracket)
                        "grouped `@[…]` attribute lists are not valid in CoreX (`ADR-24C`); write `@attr` annotations directly"
                    else
                        "grouped `@(…)` attribute lists are not valid in CoreX (`ADR-24C`); write `@attr` annotations directly",
                    "remove outer brackets and prefix each attribute with `@`",
                    wrapper_span,
                    opt_unwrapped,
                    "unwrap grouped attributes into `@attr` annotations",
                );
                self.cst.finishNode(attr_cst, .{ .has_error = true });
                continue;
            }

            if (isIdentifierKind(self.peekKind()) or isKeywordKind(self.peekKind())) {
                const name_tok = try self.consumeLeaf(.token_leaf, .{});
                const attr_name_lex = self.getTokenLexeme(name_tok);
                if (std.mem.eql(u8, attr_name_lex, "noalloc")) {
                    has_attr_err = true;
                    has_error.* = true;
                    const name_span = self.getTokenSpan(name_tok);
                    const full_span = Span.init(self.file_id, at_span.start_byte, name_span.end_byte);
                    try self.emitDiagnosticWithFix(
                        .e0225_retired_noalloc_attribute,
                        full_span,
                        "`@noalloc` attribute spelling has been retired; use `@no_alloc` instead",
                        "retired `@noalloc`; write `@no_alloc`",
                        full_span,
                        "@no_alloc",
                        "replace `@noalloc` with `@no_alloc`",
                    );
                } else if (std.mem.eql(u8, attr_name_lex, "allow") or std.mem.eql(u8, attr_name_lex, "expect")) {
                    if (self.peekKind() == .lparen) {
                        try self.parseLintSelectorList(at_span.start_byte, &has_attr_err);
                        if (has_attr_err) has_error.* = true;
                    } else {
                        has_attr_err = true;
                        has_error.* = true;
                        const name_span = self.getTokenSpan(name_tok);
                        try self.emitLintSelectorDiagnostic(
                            Span.init(self.file_id, at_span.start_byte, name_span.end_byte),
                            "`@allow` and `@expect` require a non-empty `(rule, …)` selector list",
                            "missing `(rule, …)` selector list",
                            null,
                        );
                    }
                    self.cst.finishNode(attr_cst, .{ .has_error = has_attr_err });
                    continue;
                }
            } else {
                has_attr_err = true;
                has_error.* = true;
                try self.emitUnexpectedToken(
                    self.peekTokenIndexNth(0),
                    "expected attribute identifier after `@`",
                    "missing attribute name",
                );
            }

            if (self.peekKind() == .lparen) {
                _ = try self.parseAttributeArgList(&has_attr_err);
                if (has_attr_err) has_error.* = true;
            }
            self.cst.finishNode(attr_cst, .{ .has_error = has_attr_err });
        }
        return result;
    }

    /// Emits `E0240` (`e0240_invalid_suppression_selector`) with an optional footer `help:` note.
    fn emitLintSelectorDiagnostic(
        self: *Parser,
        span: Span,
        message: []const u8,
        label_text: []const u8,
        opt_note: ?[]const u8,
    ) anyerror!void {
        if (self.diagnostic_sink == null) return;
        const sink = self.diagnostic_sink.?;
        const notes_slice: []const []const u8 = if (opt_note) |note_str| &.{note_str} else &.{};
        try sink.emit(.{
            .code = .e0240_invalid_suppression_selector,
            .severity = .err,
            .message = message,
            .labels = &.{.{
                .span = span,
                .label = label_text,
                .style = .primary,
            }},
            .notes = notes_slice,
        });
    }

    /// Parses `( Selector { "," Selector } [ "," "reason" ":" STRING_LIT ] [","] )` on `@allow` / `@expect` (`DR-25`).
    fn parseLintSelectorList(self: *Parser, attr_start_byte: u32, has_attr_err: *bool) anyerror!void {
        const open_paren = try self.consumeLeaf(.token_leaf, .{});
        var rule_count: u32 = 0;
        var has_seen_reason = false;

        while (self.peekKind() != .rparen and
            self.peekKind() != .rbrace and
            self.peekKind() != .eof)
        {
            const loop_start = self.cursor;
            const cur_kind = self.peekKind();

            if (isIdentifierKind(cur_kind) and
                (self.peekKindNth(1) == .colon or self.peekKindNth(1) == .eq))
            {
                const key_tok = try self.consumeLeaf(.token_leaf, .{});
                const sep_tok = try self.consumeLeaf(.token_leaf, .{});
                if (self.token_buffer.getToken(sep_tok).kind == .eq) {
                    has_attr_err.* = true;
                    const eq_span = self.getTokenSpan(sep_tok);
                    try self.emitDiagnosticWithFix(
                        .e0223_retired_attribute_eq,
                        eq_span,
                        "`=` key-value separator inside `@attr(…)` has been retired; use `:` instead",
                        "retired `=` in attribute argument; write `:`",
                        eq_span,
                        ":",
                        "replace `=` with `:`",
                    );
                }
                const key_lex = self.getTokenLexeme(key_tok);
                if (!std.mem.eql(u8, key_lex, "reason")) {
                    has_attr_err.* = true;
                    try self.emitLintSelectorDiagnostic(
                        self.getTokenSpan(key_tok),
                        "unknown keyword argument in lint suppression; only `reason: \"…\"` is permitted",
                        "expected `reason: \"…\"`",
                        null,
                    );
                    _ = try self.parseExpr(true);
                } else {
                    if (has_seen_reason) {
                        has_attr_err.* = true;
                        try self.emitLintSelectorDiagnostic(
                            self.getTokenSpan(key_tok),
                            "duplicate `reason:` argument in lint suppression",
                            "duplicate `reason:`",
                            null,
                        );
                    }
                    has_seen_reason = true;
                    if (self.peekKind() == .string_lit) {
                        _ = try self.consumeLeaf(.literal_expr, .{});
                    } else {
                        has_attr_err.* = true;
                        try self.emitLintSelectorDiagnostic(
                            self.getTokenSpan(self.peekTokenIndexNth(0)),
                            "`reason:` requires a plain string literal (`reason: \"…\"`)",
                            "expected plain string literal",
                            null,
                        );
                        _ = try self.parseExpr(true);
                    }
                }
            } else if (cur_kind == .star) {
                has_attr_err.* = true;
                rule_count += 1;
                const star_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                try self.emitLintSelectorDiagnostic(
                    self.getTokenSpan(star_tok),
                    "wildcard `*` lint suppression is forbidden; list explicit `kebab-case` slugs or `W0xxx` codes",
                    "blanket `*` suppression is forbidden",
                    null,
                );
            } else if (isLintSelectorWordKind(cur_kind)) {
                const first_tok = try self.consumeLeaf(.token_leaf, .{});
                const sel_start_byte = self.getTokenSpan(first_tok).start_byte;
                var sel_end_byte = self.getTokenSpan(first_tok).end_byte;
                var has_spaced_hyphen = false;

                if (has_seen_reason) {
                    has_attr_err.* = true;
                    try self.emitLintSelectorDiagnostic(
                        self.getTokenSpan(first_tok),
                        "lint rule selectors must precede `reason: \"…\"`",
                        "place rule selector before `reason:`",
                        null,
                    );
                }

                while (self.peekKind() == .minus) {
                    const minus_peek = self.peekTokenIndexNth(0);
                    const minus_span = self.getTokenSpan(minus_peek);
                    if (minus_span.start_byte != sel_end_byte) has_spaced_hyphen = true;
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    sel_end_byte = minus_span.end_byte;

                    const seg_kind = self.peekKind();
                    if (isLintSelectorWordKind(seg_kind) or seg_kind == .int_lit) {
                        const seg_peek = self.peekTokenIndexNth(0);
                        const seg_span = self.getTokenSpan(seg_peek);
                        if (seg_span.start_byte != minus_span.end_byte) has_spaced_hyphen = true;
                        _ = try self.consumeLeaf(.token_leaf, .{});
                        sel_end_byte = seg_span.end_byte;
                    } else {
                        has_spaced_hyphen = true;
                        break;
                    }
                }

                rule_count += 1;
                const sel_span = Span.init(self.file_id, sel_start_byte, sel_end_byte);
                if (has_spaced_hyphen) {
                    has_attr_err.* = true;
                    try self.emitLintSelectorDiagnostic(
                        sel_span,
                        "hyphenated lint rule slug must not contain spaces around `-`",
                        "remove spaces around `-` in lint slug",
                        null,
                    );
                } else {
                    const raw_selector = self.source[@intCast(sel_start_byte)..@intCast(sel_end_byte)];
                    switch (diagnostic.lookupLintRuleBySelector(raw_selector)) {
                        .rule => {},
                        .forbidden_category_or_wildcard => {
                            has_attr_err.* = true;
                            try self.emitLintSelectorDiagnostic(
                                sel_span,
                                "category-wide or blanket lint suppression is forbidden; list explicit rule slugs or `W0xxx` codes",
                                "category/wildcard selector is not allowed",
                                null,
                            );
                        },
                        .non_suppressible_error_code => {
                            has_attr_err.* = true;
                            try self.emitLintSelectorDiagnostic(
                                sel_span,
                                "hard compiler error codes (`E0xxx`) cannot be suppressed with `@allow` or `@expect`",
                                "compiler error cannot be suppressed",
                                null,
                            );
                        },
                        .non_suppressible_subsystem_warning => {
                            has_attr_err.* = true;
                            try self.emitLintSelectorDiagnostic(
                                sel_span,
                                "non-lint subsystem warning cannot be suppressed with `@allow` or `@expect`",
                                "not a suppressible lint rule",
                                null,
                            );
                        },
                        .unknown => {
                            has_attr_err.* = true;
                            if (self.diagnostic_sink) |sink| {
                                const arena_alloc = sink.arena.asAllocator();
                                const msg_text = try std.fmt.allocPrint(
                                    arena_alloc,
                                    "unknown lint rule `{s}`",
                                    .{raw_selector},
                                );
                                const opt_help: ?[]const u8 = if (diagnostic.suggestClosestLintRule(raw_selector)) |closest|
                                    try std.fmt.allocPrint(arena_alloc, "help: did you mean `{s}`?", .{closest})
                                else
                                    null;
                                try self.emitLintSelectorDiagnostic(
                                    sel_span,
                                    msg_text,
                                    "unrecognized lint rule selector",
                                    opt_help,
                                );
                            }
                        },
                    }
                }
            } else {
                has_attr_err.* = true;
                const bad_tok = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                try self.emitLintSelectorDiagnostic(
                    self.getTokenSpan(bad_tok),
                    "expected `kebab-case` lint rule slug, `W0xxx` code, or `reason: \"…\"`",
                    "invalid lint selector token",
                    null,
                );
            }

            if (self.peekKind() == .comma) {
                _ = try self.consumeLeaf(.token_leaf, .{});
            } else {
                break;
            }
            if (self.cursor == loop_start) break;
        }

        const close_tok = self.peekTokenIndexNth(0);
        const has_close_paren = self.peekKind() == .rparen;
        try self.expectClosingDelimiter(
            .rparen,
            open_paren,
            has_attr_err,
            "expected `)` to close lint selector list",
        );

        if (rule_count == 0 and !has_attr_err.*) {
            has_attr_err.* = true;
            const end_byte = if (has_close_paren)
                self.getTokenSpan(close_tok).end_byte
            else
                self.getTokenSpan(open_paren).end_byte;
            try self.emitLintSelectorDiagnostic(
                Span.init(self.file_id, attr_start_byte, end_byte),
                "`@allow` and `@expect` require at least one lint rule selector",
                "empty lint selector list",
                null,
            );
        }
    }

    /// Parses optional `Vis = "pub" [ "(" ( "pkg" | "super" ) ")" ]` into `.visibility_modifier` CST (`ADR-22E`).
    fn parseVisibility(self: *Parser, has_error: *bool) anyerror!void {
        _ = try self.parseVisibilityWithLevel(has_error);
    }

    /// Parses optional `Vis` into `.visibility_modifier` CST and returns its decoded `ExternVisibility`.
    fn parseVisibilityWithLevel(self: *Parser, has_error: *bool) anyerror!ExternVisibility {
        if (self.peekKind() != .kw_pub) return .private;
        if (self.peekKindNth(1) != .lparen) {
            _ = try self.consumeLeaf(.visibility_modifier, .{});
            return .public;
        }

        const vis_cst = try self.startCstNode(.visibility_modifier);
        var has_vis_err = false;
        var parsed_vis: ExternVisibility = .public;
        _ = try self.consumeLeaf(.token_leaf, .{});
        const open_paren = try self.consumeLeaf(.token_leaf, .{});
        if (self.peekKind() == .ident and std.mem.eql(u8, self.peekLexemeNth(0), "pkg")) {
            parsed_vis = .pub_pkg;
            _ = try self.consumeLeaf(.token_leaf, .{});
        } else if (self.peekKind() == .ident and std.mem.eql(u8, self.peekLexemeNth(0), "super")) {
            parsed_vis = .pub_super;
            _ = try self.consumeLeaf(.token_leaf, .{});
        } else {
            has_vis_err = true;
            has_error.* = true;
            const err_tok = self.peekTokenIndexNth(0);
            try self.emitUnexpectedToken(
                err_tok,
                "expected `pkg` or `super` inside `pub(…)` visibility modifier",
                "expected `pkg` or `super` here",
            );
            if (self.peekKind() != .rparen and
                self.peekKind() != .rbrace and
                self.peekKind() != .semi and
                self.peekKind() != .eof)
            {
                _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
            }
        }
        try self.expectClosingDelimiter(
            .rparen,
            open_paren,
            &has_vis_err,
            "expected `)` to close `pub(…)` visibility modifier",
        );
        if (has_vis_err) has_error.* = true;
        self.cst.finishNode(vis_cst, .{ .has_error = has_vis_err });
        return parsed_vis;
    }

    /// Consumes a `,` or retired `;` member separator, emitting `E0224` when `;` is used (`ADR-22D`).
    fn consumeMemberSeparator(self: *Parser, has_member_err: *bool) !void {
        if (self.peekKind() == .comma) {
            _ = try self.consumeLeaf(.token_leaf, .{});
        } else if (self.peekKind() == .semi) {
            const semi_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            has_member_err.* = true;
            const semi_span = self.getTokenSpan(semi_tok);
            try self.emitDiagnosticWithFix(
                .e0224_retired_semicolon_member_sep,
                semi_span,
                "`;` member separator has been retired; separate `struct`, `union`, `enum`, and `bit_field` members with `,`",
                "retired `;` separator; write `,` here",
                semi_span,
                ",",
                "replace `;` with `,`",
            );
        }
    }

    /// Returns `true` if `peek(lookahead)` and `peek(lookahead + 1)` form a byte-adjacent retired `->` arrow (`DR-29`, `E0244`).
    pub fn isRetiredThinArrowAt(self: *const Parser, lookahead: usize) bool {
        if (self.peekKindNth(lookahead) != .minus or self.peekKindNth(lookahead + 1) != .gt) return false;
        const minus_span = self.getTokenSpan(self.peekTokenIndexNth(lookahead));
        const gt_span = self.getTokenSpan(self.peekTokenIndexNth(lookahead + 1));
        return minus_span.end_byte == gt_span.start_byte;
    }

    /// Returns `true` if raw token `raw_idx` and the next non-carrier token form a byte-adjacent retired `->` arrow.
    fn isRetiredThinArrowRawAt(self: *const Parser, raw_idx: usize) bool {
        if (self.rawTokenKindAt(raw_idx) != .minus) return false;
        const gt_raw = self.advanceNonCarrierRawIndex(raw_idx, 1);
        if (self.rawTokenKindAt(gt_raw) != .gt) return false;
        const minus_tok = TokenIndex.fromInt(@intCast(self.skipCarrierRawIndex(raw_idx)));
        const gt_tok = TokenIndex.fromInt(@intCast(self.skipCarrierRawIndex(gt_raw)));
        return self.getTokenSpan(minus_tok).end_byte == self.getTokenSpan(gt_tok).start_byte;
    }

    /// Returns `true` if `peek(0)` starts a semicolon-terminated `@cfg(expr);` file-level directive (`DR-30` `ADR-30A`).
    pub fn isFileTopCfgDirective(self: *const Parser) bool {
        if (self.peekKind() != .at or
            self.peekKindNth(1) != .ident or
            !std.mem.eql(u8, self.peekLexemeNth(1), "cfg") or
            self.peekKindNth(2) != .lparen)
        {
            return false;
        }
        var off: usize = 3;
        var paren_depth: u32 = 1;
        var steps: usize = 0;
        while (steps < 256 and paren_depth > 0) : (steps += 1) {
            const cur_kind = self.peekKindNth(off);
            if (cur_kind == .eof) return false;
            if (cur_kind == .lparen) {
                paren_depth += 1;
            } else if (cur_kind == .rparen) {
                paren_depth -= 1;
            }
            off += 1;
        }
        return paren_depth == 0 and self.peekKindNth(off) == .semi;
    }

    /// Parses `FileCfgDirective = "@" "cfg" "(" Expr ")" ";" ;` into `.file_cfg_directive` CST and `AstTag.file_cfg_decl`.
    fn parseFileCfgDirective(self: *Parser, is_misplaced: bool) anyerror!NodeIndex {
        const cfg_cst = try self.startCstNode(.file_cfg_directive);
        var has_err = is_misplaced;
        const at_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = is_misplaced });
        _ = try self.consumeLeaf(.token_leaf, .{});
        const open_paren = try self.consumeLeaf(.token_leaf, .{});
        const pred_expr = try self.parseExpr(true);
        try self.expectClosingDelimiter(
            .rparen,
            open_paren,
            &has_err,
            "expected `)` to close `@cfg(…);` directive",
        );
        const semi_tok = try self.expectToken(
            .semi,
            &has_err,
            "expected `;` after file-level `@cfg(…)` directive",
            "expected `;` here",
        );
        if (is_misplaced) {
            const diag_span = Span.init(
                self.file_id,
                self.getTokenSpan(at_tok).start_byte,
                self.getTokenSpan(semi_tok).end_byte,
            );
            try self.emitDiagnosticWithFix(
                .e0252_invalid_use_placement_or_alias,
                diag_span,
                "file-level `@cfg(…);` directive must appear once at the very top of a `.cx` file (`DR-30`)",
                "duplicate or misplaced file-level `@cfg(…);` directive",
                null,
                null,
                null,
            );
        }
        self.cst.finishNode(cfg_cst, .{ .has_error = has_err });
        return self.ast.appendNodeWithCst(.{
            .tag = .file_cfg_decl,
            .main_token = at_tok,
            .lhs = PackedOperand.initNode(pred_expr),
        }, cfg_cst);
    }

    /// Returns `true` if `peek(lookahead)` starts a retired `mod <name>;` or `mod <name> { … }` declaration (`E0250`).
    fn isRetiredModDeclAt(self: *const Parser, lookahead: usize) bool {
        if (self.peekKindNth(lookahead) != .ident or
            !std.mem.eql(u8, self.peekLexemeNth(lookahead), "mod"))
        {
            return false;
        }
        const name_kind = self.peekKindNth(lookahead + 1);
        const is_name = isIdentifierKind(name_kind) or
            name_kind == .prim_type or
            (isKeywordKind(name_kind) and name_kind != .kw_self_type);
        if (!is_name) return false;
        const after_name = self.peekKindNth(lookahead + 2);
        return after_name == .semi or after_name == .lbrace;
    }

    /// Decoded result of `parseReturnTypeClause` (`DR-29` `ADR-29A`–`29B`).
    const ParsedReturnType = struct {
        /// Parsed return `Type` operand (`.NONE` when omitted).
        ret_op: PackedOperand = .NONE,
        /// `true` when `:` or retired `->` return-type introducer was present.
        is_present: bool = false,
        /// `true` when `:` was followed immediately by a delimiter/EOF and a `type_hole` was synthesized.
        is_type_hole: bool = false,
    };

    /// Parses optional `: Type` (recovering retired byte-adjacent `-> Type` via `E0244` and incomplete `:` via `type_hole`).
    fn parseReturnTypeClause(
        self: *Parser,
        prev_end_byte: u32,
        wrap_return_cst: bool,
        refinement_mode: TypeRefinementMode,
        can_strip_unit: bool,
        has_error: *bool,
    ) anyerror!ParsedReturnType {
        if (self.peekKind() == .colon) {
            const opt_ret_cst: ?CstNodeIndex = if (wrap_return_cst)
                try self.startCstNode(.return_type)
            else
                null;
            const colon_tok = try self.consumeLeaf(.token_leaf, .{});

            // Synthesize `AstTag.type_hole` when `:` is immediately followed by body/delimiter/EOF (`corex lsp` completion):
            if (!TYPE_STARTER_SET.contains(self.peekKind())) {
                has_error.* = true;
                try self.emitUnexpectedToken(
                    self.peekTokenIndexNth(0),
                    "expected return type after `:`",
                    "expected return type here",
                );
                const hole_cst = try self.startCstNode(.invalid_parse_subtree);
                self.cst.finishNode(hole_cst, .{ .has_error = true });
                const hole_node = try self.ast.appendNodeWithCst(.{
                    .tag = .type_hole,
                    .main_token = colon_tok,
                }, hole_cst);
                if (opt_ret_cst) |ret_cst| {
                    self.cst.finishNode(ret_cst, .{ .has_error = true });
                }
                return .{
                    .ret_op = PackedOperand.initNode(hole_node),
                    .is_present = true,
                    .is_type_hole = true,
                };
            }

            const ret_type_node = try self.parseTypeWithMode(refinement_mode);
            if (opt_ret_cst) |ret_cst| {
                self.cst.finishNode(ret_cst, .{ .has_error = has_error.* });
            }
            if (!has_error.* and can_strip_unit) {
                try self.maybeEmitRedundantUnitReturn(prev_end_byte, colon_tok, ret_type_node);
            }
            return .{
                .ret_op = PackedOperand.initNode(ret_type_node),
                .is_present = true,
                .is_type_hole = false,
            };
        }

        if (self.isRetiredThinArrowAt(0)) {
            has_error.* = true;
            const opt_ret_cst: ?CstNodeIndex = if (wrap_return_cst)
                try self.startCstNode(.return_type)
            else
                null;
            const minus_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            const gt_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            const minus_span = self.getTokenSpan(minus_tok);
            const gt_span = self.getTokenSpan(gt_tok);
            const arrow_span = Span.init(self.file_id, minus_span.start_byte, gt_span.end_byte);

            if (!TYPE_STARTER_SET.contains(self.peekKind())) {
                try self.emitDiagnosticWithFix(
                    .e0244_retired_arrow_return_type,
                    arrow_span,
                    "`->` return-type arrow has been retired (`DR-29`); write `: ReturnType` instead",
                    "retired `->` return-type introducer",
                    arrow_span,
                    ":",
                    "replace `->` with `:`",
                );
                const hole_cst = try self.startCstNode(.invalid_parse_subtree);
                self.cst.finishNode(hole_cst, .{ .has_error = true });
                const hole_node = try self.ast.appendNodeWithCst(.{
                    .tag = .type_hole,
                    .main_token = minus_tok,
                }, hole_cst);
                if (opt_ret_cst) |ret_cst| {
                    self.cst.finishNode(ret_cst, .{ .has_error = true });
                }
                return .{
                    .ret_op = PackedOperand.initNode(hole_node),
                    .is_present = true,
                    .is_type_hole = true,
                };
            }

            const ret_type_node = try self.parseTypeWithMode(refinement_mode);
            if (opt_ret_cst) |ret_cst| {
                self.cst.finishNode(ret_cst, .{ .has_error = true });
            }

            const ret_end_byte = self.prevNonCarrierTokenEndByte(gt_span.end_byte);
            const ret_node = self.ast.getNode(ret_type_node);
            const is_bare_unit = switch (ret_node.tag) {
                .prim_type => !ret_node.main_token.isNone() and
                    std.mem.eql(u8, self.getTokenLexeme(ret_node.main_token), "unit") and
                    self.getTokenSpan(ret_node.main_token).end_byte == ret_end_byte,
                .tuple_type => ret_node.lhs.tag == .none and ret_node.rhs.tag == .none,
                else => false,
            };

            var has_only_horiz_ws_before = prev_end_byte <= minus_span.start_byte and
                @as(usize, minus_span.start_byte) <= self.source.len;
            if (has_only_horiz_ws_before) {
                for (self.source[prev_end_byte..minus_span.start_byte]) |ws_ch| {
                    if (ws_ch != ' ' and ws_ch != '\t') {
                        has_only_horiz_ws_before = false;
                        break;
                    }
                }
            }

            if (can_strip_unit and is_bare_unit and self.peekKind() != .fat_arrow and
                prev_end_byte <= ret_end_byte and
                !hasCommentMarkerInSlice(self.source, prev_end_byte, ret_end_byte))
            {
                try self.emitDiagnosticWithFix(
                    .e0244_retired_arrow_return_type,
                    Span.init(self.file_id, minus_span.start_byte, ret_end_byte),
                    "`->` return-type arrow has been retired (`DR-29`), and explicit `unit` returns are omitted",
                    "retired `-> unit` return clause",
                    Span.init(self.file_id, prev_end_byte, ret_end_byte),
                    "",
                    "remove redundant `-> unit` return annotation",
                );
            } else {
                const fix_start = if (has_only_horiz_ws_before) prev_end_byte else minus_span.start_byte;
                try self.emitDiagnosticWithFix(
                    .e0244_retired_arrow_return_type,
                    arrow_span,
                    "`->` return-type arrow has been retired (`DR-29`); write `: ReturnType` instead",
                    "retired `->` return-type introducer; write `:`",
                    Span.init(self.file_id, fix_start, gt_span.end_byte),
                    ":",
                    "replace `->` with `:`",
                );
            }

            return .{
                .ret_op = PackedOperand.initNode(ret_type_node),
                .is_present = true,
                .is_type_hole = false,
            };
        }

        return .{};
    }

    /// Parses a single top-level `Item` and validates `SW-035` `:=` dominance across its AST range (`DR-22`, `DR-30`, `DR-31`).
    pub fn parseItem(self: *Parser) anyerror!NodeIndex {
        const cst_start = self.cst.countNodes();
        const ast_start = self.ast.countNodes();
        var is_fmt_wrapper_item = false;
        const item_node = try self.parseItemInner(&is_fmt_wrapper_item);
        try self.validateWalrusDominanceInRange(
            cst_start,
            self.cst.countNodes(),
            ast_start,
            self.ast.countNodes(),
            is_fmt_wrapper_item,
            item_node,
        );
        return item_node;
    }

    /// Parses a single top-level or block-local `Item` declaration before post-item `:=` dominance validation.
    fn parseItemInner(self: *Parser, is_fmt_wrapper_out: *bool) anyerror!NodeIndex {
        is_fmt_wrapper_out.* = false;
        const item_cst = try self.startCstNode(.placeholder);
        self.pushState(.item_dispatch, item_cst) catch |err| switch (err) {
            error.ParseDepthExceeded => {
                return self.recoverDepthOverflow(item_cst, ITEM_STOP_SET, .item_hole);
            },
            else => return err,
        };
        defer self.popStates(1);

        var has_error = false;
        const outer_attrs = try self.parseAttributesWithSlice(&has_error);
        const saved_allow_case = self.is_allowing_non_canonical_case;
        const saved_link_exempt = self.has_link_name_exemption;
        if (self.hasAllowNonCanonicalCaseAttr(item_cst)) {
            self.is_allowing_non_canonical_case = true;
        }
        if (self.hasLinkNameAttr(item_cst)) {
            self.has_link_name_exemption = true;
        }
        defer {
            self.is_allowing_non_canonical_case = saved_allow_case;
            self.has_link_name_exemption = saved_link_exempt;
        }
        const vis_start_tok = self.peekTokenIndexNth(0);
        const vis_cst_idx = self.cst.countNodes();
        const outer_vis = try self.parseVisibilityWithLevel(&has_error);
        const vis_last_tok: TokenIndex = if (outer_vis != .private and self.cursor > 0)
            TokenIndex.fromInt(self.cursor - 1)
        else
            vis_start_tok;

        if (outer_vis != .private and
            (self.peekKind() == .kw_impl or (self.peekKind() == .kw_unsafe and self.peekKindNth(1) == .kw_impl)))
        {
            has_error = true;
            if (vis_cst_idx < self.cst.countNodes()) {
                self.cst.nodes.items(.flags)[vis_cst_idx].has_error = true;
            }
            const vis_span = Span.init(
                self.file_id,
                self.getTokenSpan(vis_start_tok).start_byte,
                self.getTokenSpan(vis_last_tok).end_byte,
            );
            const next_start = self.getTokenSpan(self.peekTokenIndexNth(0)).start_byte;
            var del_end: u32 = vis_span.end_byte;
            if (next_start > vis_span.end_byte and @as(usize, next_start) <= self.source.len) {
                var is_horiz_ws = true;
                for (self.source[vis_span.end_byte..next_start]) |ws_byte| {
                    if (ws_byte != ' ' and ws_byte != '\t') {
                        is_horiz_ws = false;
                        break;
                    }
                }
                if (is_horiz_ws) del_end = next_start;
            }
            try self.emitDiagnosticWithFix(
                .e0231_visibility_on_impl_block,
                vis_span,
                "visibility modifier is not allowed on an `impl` block (`ADR-23B`); mark individual methods or items `pub` instead",
                "redundant visibility modifier on `impl` block",
                Span.init(self.file_id, vis_span.start_byte, del_end),
                "",
                "remove visibility modifier before `impl`",
            );
        }

        switch (self.peekKind()) {
            .kw_use => return self.parseUseItem(item_cst, &has_error),
            .kw_const => return self.parseConstItem(item_cst, &has_error),
            .kw_type => return self.parseTypeAliasItem(item_cst, &has_error),
            .kw_struct => return self.parseStructOrUnionItem(item_cst, false, &has_error),
            .kw_union => return self.parseStructOrUnionItem(item_cst, true, &has_error),
            .kw_bit_field => return self.parseBitFieldItem(item_cst, &has_error),
            .kw_enum => return self.parseEnumItem(item_cst, &has_error),
            .kw_trait => return self.parseTraitItem(item_cst, &has_error),
            .kw_impl => return self.parseImplItem(item_cst, &has_error),
            .kw_subscript => return self.parseSubscriptItem(item_cst, &has_error),
            .kw_comptime => {
                if (self.peekKindNth(1) != .lbrace) {
                    return self.parseFunctionItem(item_cst, &has_error);
                }
                self.cst.nodes.items(.kind)[item_cst.asInt()] = .block;
                _ = try self.consumeLeaf(.token_leaf, .{});
                const block_node = try self.parseBlock();
                self.cst.finishNode(item_cst, .{ .has_error = has_error });
                return block_node;
            },
            .kw_async, .kw_unsafe, .kw_extern, .kw_fn => {
                if (self.peekKind() == .kw_async and
                    self.peekKindNth(1) == .ident and
                    self.peekKindNth(2) == .string_lit)
                {
                    const async_item_kw = self.peekLexemeNth(1);
                    if (std.mem.eql(u8, async_item_kw, "test")) {
                        return self.parseTestItem(item_cst, &has_error);
                    } else if (std.mem.eql(u8, async_item_kw, "bench")) {
                        return self.parseBenchItem(item_cst, &has_error);
                    }
                }
                if (self.peekKind() == .kw_unsafe and self.peekKindNth(1) == .kw_impl) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    return self.parseImplItem(item_cst, &has_error);
                }
                if (self.peekKind() == .kw_unsafe and self.peekKindNth(1) == .kw_trait) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    return self.parseTraitItem(item_cst, &has_error);
                }
                if (self.peekKind() == .kw_unsafe and
                    self.peekKindNth(1) == .ident and
                    std.mem.eql(u8, self.peekLexemeNth(1), "static"))
                {
                    return self.parseRetiredTopLevelStaticItem(item_cst);
                }
                if (self.peekKind() == .kw_extern or
                    (self.peekKind() == .kw_unsafe and self.peekKindNth(1) == .kw_extern))
                {
                    const is_unsafe_extern = self.peekKind() == .kw_unsafe;
                    const ext_idx: usize = if (is_unsafe_extern) 1 else 0;
                    const after_abi_idx: usize = if (self.peekKindNth(ext_idx + 1) == .string_lit)
                        ext_idx + 2
                    else
                        ext_idx + 1;
                    const after_abi_kind = self.peekKindNth(after_abi_idx);
                    if (after_abi_kind == .lbrace) {
                        if (is_unsafe_extern) _ = try self.consumeLeaf(.token_leaf, .{});
                        return self.parseExternBlockItem(
                            item_cst,
                            outer_vis,
                            is_unsafe_extern,
                            outer_attrs,
                            &has_error,
                        );
                    }
                    if (after_abi_kind == .kw_let or
                        after_abi_kind == .kw_var or
                        (after_abi_kind == .ident and
                            std.mem.eql(u8, self.peekLexemeNth(after_abi_idx), "static")))
                    {
                        if (is_unsafe_extern) _ = try self.consumeLeaf(.token_leaf, .{});
                        return self.parseExternStaticItem(
                            item_cst,
                            .none,
                            outer_vis,
                            is_unsafe_extern,
                            outer_attrs,
                            &has_error,
                        );
                    }
                }
                if (self.peekKind() == .kw_fn) {
                    const fn_name = self.peekLexemeNth(1);
                    if (std.mem.eql(u8, fn_name, "__cx_interp__") or std.mem.eql(u8, fn_name, "cx_fmt_hole")) {
                        is_fmt_wrapper_out.* = true;
                    }
                }
                return self.parseFunctionItem(item_cst, &has_error);
            },
            .ident => {
                if (self.isRetiredModDeclAt(0)) {
                    return self.parseRetiredModItem(item_cst);
                }
                if (std.mem.eql(u8, self.peekLexemeNth(0), "static") and
                    (self.peekKindNth(1) == .kw_mut or isIdentifierKind(self.peekKindNth(1))))
                {
                    return self.parseRetiredTopLevelStaticItem(item_cst);
                }
                if (self.peekKindNth(1) == .string_lit) {
                    const kw_lexeme = self.peekLexemeNth(0);
                    if (std.mem.eql(u8, kw_lexeme, "test")) {
                        return self.parseTestItem(item_cst, &has_error);
                    } else if (std.mem.eql(u8, kw_lexeme, "bench")) {
                        return self.parseBenchItem(item_cst, &has_error);
                    }
                }
            },
            else => {},
        }

        // Unexpected token at top-level item position; emit `E0201` and synchronize to next item:
        const err_tok = self.peekTokenIndexNth(0);
        try self.emitUnexpectedToken(
            err_tok,
            "unexpected token at top-level declaration",
            "expected an item declaration (`fn`, `struct`, `enum`, `type`, `const`, `use`, `trait`, or `impl`)",
        );
        try self.skipToRecoveryAnchor(ITEM_CONSUME_SET, ITEM_STOP_SET, true);
        self.cst.nodes.items(.kind)[item_cst.asInt()] = .invalid_parse_subtree;
        self.cst.finishNode(item_cst, .{ .has_error = true });
        return self.ast.appendNodeWithCst(.{
            .tag = .item_hole,
            .main_token = err_tok,
        }, item_cst);
    }

    /// Consumes a retired non-`extern` `static [mut]` declaration and emits `E0259` (`DR-31` `ADR-31D`).
    fn parseRetiredTopLevelStaticItem(self: *Parser, item_cst: CstNodeIndex) anyerror!NodeIndex {
        self.cst.nodes.items(.kind)[item_cst.asInt()] = .invalid_parse_subtree;
        if (self.peekKind() == .kw_unsafe) {
            _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
        }
        const static_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
        var end_tok = static_tok;
        var is_mut = false;
        if (self.peekKind() == .kw_mut) {
            is_mut = true;
            end_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
        }
        const kw_span = Span.init(
            self.file_id,
            self.getTokenSpan(static_tok).start_byte,
            self.getTokenSpan(end_tok).end_byte,
        );
        try self.emitDiagnosticWithFix(
            .e0259_retired_subscript_or_extern_static,
            kw_span,
            if (is_mut)
                "`static mut` global declarations have been retired (`DR-31` `ADR-31D`); " ++
                    "use `Context` / explicit state, or `extern { var NAME: Type; }` for foreign C globals"
            else
                "`static` declarations have been retired (`DR-31` `ADR-31D`); " ++
                    "use `const NAME: Type = …;` for constants or `extern { let NAME: Type; }` for foreign C globals",
            "retired `static` keyword",
            if (is_mut) null else kw_span,
            if (is_mut) null else "const",
            if (is_mut) null else "replace `static` with `const`",
        );
        try self.skipToRecoveryAnchor(ITEM_CONSUME_SET, ITEM_STOP_SET, false);
        self.cst.finishNode(item_cst, .{ .has_error = true });
        return self.ast.appendNodeWithCst(.{
            .tag = .item_hole,
            .main_token = static_tok,
        }, item_cst);
    }

    /// Consumes a retired `mod <name>;` or `mod <name> { … }` declaration losslessly and emits `E0250` (`DR-30`).
    fn parseRetiredModItem(self: *Parser, item_cst: CstNodeIndex) anyerror!NodeIndex {
        self.cst.nodes.items(.kind)[item_cst.asInt()] = .invalid_parse_subtree;
        const first_item_tok = self.cst.getNode(item_cst).token;
        const mod_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
        const name_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });

        if (self.peekKind() == .lbrace) {
            const open_brace = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            var brace_depth: u32 = 1;
            while (self.peekKind() != .eof and brace_depth > 0) {
                const cur_kind = self.peekKind();
                if (cur_kind == .lbrace) {
                    brace_depth += 1;
                } else if (cur_kind == .rbrace) {
                    brace_depth -= 1;
                }
                _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            }
            const end_byte = self.prevNonCarrierTokenEndByte(self.getTokenSpan(open_brace).end_byte);
            const start_byte = if (!first_item_tok.isNone())
                self.getTokenSpan(first_item_tok).start_byte
            else
                self.getTokenSpan(mod_tok).start_byte;
            try self.emitDiagnosticWithFix(
                .e0250_retired_mod_declaration,
                Span.init(self.file_id, start_byte, end_byte),
                "`mod` declarations have been retired (`DR-30`); every `.cx` file is automatically a module discovered via `use`",
                "retired inline `mod` block; move sub-namespace items to a sibling `.cx` file or keep helpers file-private",
                null,
                null,
                null,
            );
        } else {
            var end_tok = name_tok;
            if (self.peekKind() == .semi) {
                end_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            }
            const start_byte = if (!first_item_tok.isNone())
                self.getTokenSpan(first_item_tok).start_byte
            else
                self.getTokenSpan(mod_tok).start_byte;
            const end_byte = self.getTokenSpan(end_tok).end_byte;
            var del_end: usize = @intCast(end_byte);
            if (del_end < self.source.len and self.source[del_end] == '\r') {
                del_end += 1;
                if (del_end < self.source.len and self.source[del_end] == '\n') del_end += 1;
            } else if (del_end < self.source.len and self.source[del_end] == '\n') {
                del_end += 1;
            }
            const has_cmt = hasCommentMarkerInSlice(self.source, start_byte, @intCast(del_end));
            try self.emitDiagnosticWithFix(
                .e0250_retired_mod_declaration,
                Span.init(self.file_id, start_byte, end_byte),
                "`mod` declarations have been retired (`DR-30`); every `.cx` file is automatically a module discovered via `use`",
                "retired `mod` declaration",
                Span.init(self.file_id, start_byte, @intCast(del_end)),
                if (has_cmt) null else "",
                "remove retired `mod` declaration",
            );
        }

        self.cst.finishNode(item_cst, .{ .has_error = true });
        return self.ast.appendNodeWithCst(.{
            .tag = .item_hole,
            .main_token = mod_tok,
        }, item_cst);
    }

    /// Consumes a single `ModSegment` (`IDENT | PRIM_TYPE | Keyword`), emitting `E0252` on non-`snake_case` segments.
    fn parseUseModSegment(self: *Parser, has_error: *bool) anyerror!TokenIndex {
        const cur_kind = self.peekKind();
        if (cur_kind == .ident) {
            const seg_tok = try self.consumeLeaf(.token_leaf, .{});
            if (lexer.classifyIdentifierOrKeyword(self.getTokenLexeme(seg_tok)).has_case_violation) {
                has_error.* = true;
                try self.emitDiagnosticWithFix(
                    .e0252_invalid_use_placement_or_alias,
                    self.getTokenSpan(seg_tok),
                    "module path segments in `use` must be `snake_case` (`DR-30`)",
                    "non-`snake_case` module segment",
                    null,
                    null,
                    null,
                );
            }
            return seg_tok;
        }
        if (cur_kind == .prim_type or cur_kind == .kw_async) {
            return self.consumeLeaf(.token_leaf, .{});
        }
        if (isKeywordKind(cur_kind) and
            cur_kind != .kw_as and
            cur_kind != .kw_self_val and
            cur_kind != .kw_self_type)
        {
            has_error.* = true;
            const bad_kw = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            try self.emitDiagnosticWithFix(
                .e0252_invalid_use_placement_or_alias,
                self.getTokenSpan(bad_kw),
                "reserved keyword cannot be used as a module path segment in `use` (`DR-30`)",
                "invalid keyword module path segment",
                null,
                null,
                null,
            );
            return bad_kw;
        }
        if (cur_kind == .type_ident or cur_kind == .const_ident or cur_kind == .kw_self_type) {
            has_error.* = true;
            const bad_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            try self.emitDiagnosticWithFix(
                .e0252_invalid_use_placement_or_alias,
                self.getTokenSpan(bad_tok),
                "module path segments in `use` must be `snake_case` (`DR-30`); use `.` for `PascalCase` types or `SCREAMING_SNAKE_CASE` constants",
                "non-`snake_case` module path segment",
                null,
                null,
                null,
            );
            return bad_tok;
        }
        has_error.* = true;
        const err_tok = self.peekTokenIndexNth(0);
        try self.emitUnexpectedToken(
            err_tok,
            "expected `snake_case` module segment in `use` path",
            "expected module segment here",
        );
        return .none;
    }

    /// Parses `ModPath = ModSegment { "/" ModSegment }`, returning the final `ModSegment` token.
    fn parseUseModPath(self: *Parser, has_error: *bool, has_slash_out: *bool) anyerror!TokenIndex {
        var last_seg = try self.parseUseModSegment(has_error);
        while (self.peekKind() == .slash) {
            has_slash_out.* = true;
            const slash_tok = try self.consumeLeaf(.token_leaf, .{});
            const next_kind = self.peekKind();
            if (next_kind == .kw_use or next_kind == .kw_pub) {
                const slash_end = self.getTokenSpan(slash_tok).end_byte;
                const next_start = self.getTokenSpan(self.peekTokenIndexNth(0)).start_byte;
                if (next_start > slash_end and next_start <= self.source.len and
                    std.mem.indexOfScalar(u8, self.source[slash_end..next_start], '\n') != null)
                {
                    has_error.* = true;
                    try self.emitUnexpectedToken(
                        self.peekTokenIndexNth(0),
                        "expected `snake_case` module segment after `/` in `use` path",
                        "incomplete `use` module path",
                    );
                    break;
                }
            }
            last_seg = try self.parseUseModSegment(has_error);
        }
        return last_seg;
    }

    /// Consumes and validates `as <SameCaseAlias | "_">` on an imported symbol or variant (`E0252` on casing mismatch).
    fn parseUseSymbolAlias(self: *Parser, sym_tok: TokenIndex, allow_underscore: bool, has_error: *bool) anyerror!void {
        _ = try self.consumeLeaf(.token_leaf, .{});
        if (allow_underscore and self.peekKind() == .underscore) {
            _ = try self.consumeLeaf(.token_leaf, .{});
            return;
        }
        if (!isIdentifierKind(self.peekKind())) {
            has_error.* = true;
            const bad_tok = self.peekTokenIndexNth(0);
            if (isKeywordKind(self.peekKind()) or self.peekKind() == .prim_type or self.peekKind() == .underscore) {
                const kw_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                try self.emitDiagnosticWithFix(
                    .e0252_invalid_use_placement_or_alias,
                    self.getTokenSpan(kw_tok),
                    "invalid symbol alias after `as` in `use` declaration (`DR-30`)",
                    "expected valid identifier matching imported symbol casing",
                    null,
                    null,
                    null,
                );
            } else {
                try self.emitUnexpectedToken(
                    bad_tok,
                    "expected alias identifier after `as` in `use` declaration",
                    "missing alias identifier",
                );
            }
            return;
        }

        const alias_tok = try self.consumeLeaf(.token_leaf, .{});
        const sym_kind = self.token_buffer.getToken(sym_tok).kind;
        const alias_kind = self.token_buffer.getToken(alias_tok).kind;
        const alias_class = lexer.classifyIdentifierOrKeyword(self.getTokenLexeme(alias_tok));
        const is_matching_namespace = (sym_kind == alias_kind) and !alias_class.has_case_violation;
        if (!is_matching_namespace and (sym_kind == .ident or sym_kind == .type_ident or sym_kind == .const_ident)) {
            has_error.* = true;
            try self.emitDiagnosticWithFix(
                .e0252_invalid_use_placement_or_alias,
                self.getTokenSpan(alias_tok),
                "symbol alias after `as` must preserve the imported symbol's casing namespace " ++
                    "(`snake_case`, `PascalCase`, or `SCREAMING_SNAKE_CASE`, `DR-30`)",
                "alias casing does not match imported symbol namespace",
                null,
                null,
                null,
            );
        }
    }

    /// Consumes a retired dotted/braced subtree inside `use` losslessly during error recovery (`E0251`, `E0253`, `E0254`).
    fn consumeRetiredUseSubtreeRecovery(self: *Parser, has_error: *bool) anyerror!void {
        while (self.peekKind() == .dot or self.peekKind() == .slash) {
            const sep_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            if (self.peekKind() == .star) {
                const star_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                try self.emitDiagnosticWithFix(
                    .e0251_glob_import_forbidden,
                    Span.init(self.file_id, self.getTokenSpan(sep_tok).start_byte, self.getTokenSpan(star_tok).end_byte),
                    "wildcard `*` glob imports have been retired (`DR-30`); list imported symbols explicitly",
                    "retired `*` wildcard glob",
                    null,
                    null,
                    null,
                );
                break;
            }
            if (self.peekKind() == .lbrace) {
                _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                var brace_depth: u32 = 1;
                while (self.peekKind() != .eof and self.peekKind() != .semi and brace_depth > 0) {
                    const inner_kind = self.peekKind();
                    if (inner_kind == .lbrace) {
                        brace_depth += 1;
                        _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                    } else if (inner_kind == .rbrace) {
                        brace_depth -= 1;
                        _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                    } else if (inner_kind == .star) {
                        const star_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                        try self.emitDiagnosticWithFix(
                            .e0251_glob_import_forbidden,
                            self.getTokenSpan(star_tok),
                            "wildcard `*` glob imports have been retired (`DR-30`); list imported symbols explicitly",
                            "retired `*` wildcard glob",
                            null,
                            null,
                            null,
                        );
                    } else if (inner_kind == .kw_self_val) {
                        const self_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                        var self_end = self.getTokenSpan(self_tok).end_byte;
                        if (self.peekKind() == .kw_as) {
                            _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                            if (isIdentifierKind(self.peekKind()) or self.peekKind() == .underscore) {
                                const al_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                                self_end = self.getTokenSpan(al_tok).end_byte;
                            }
                        }
                        try self.emitDiagnosticWithFix(
                            .e0253_retired_use_tree_self_item,
                            Span.init(self.file_id, self.getTokenSpan(self_tok).start_byte, self_end),
                            "`self` inside `use` symbol braces has been retired (`DR-30`); write `use path as alias.{…};` instead",
                            "retired `{self}` item in `use` group",
                            null,
                            null,
                            null,
                        );
                    } else {
                        _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                    }
                }
                break;
            }
            if (isIdentifierKind(self.peekKind()) or self.peekKind() == .prim_type or isKeywordKind(self.peekKind())) {
                _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            } else {
                break;
            }
        }
        if (self.peekKind() == .kw_as) {
            _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            if (isIdentifierKind(self.peekKind()) or self.peekKind() == .underscore) {
                _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            }
        }
        has_error.* = true;
    }

    /// Parses a 1-level `VariantBinding` inside `TYPE_IDENT.{ … }` (`[ "." ] (TYPE_IDENT | CONST_IDENT | IDENT) [ "as" … ]`).
    fn parseUseNestedVariantItem(self: *Parser, has_error: *bool) anyerror!void {
        const item_cst = try self.startCstNode(.use_symbol_tree);
        var has_item_err = false;
        defer {
            self.cst.finishNode(item_cst, .{ .has_error = has_item_err });
            if (has_item_err) has_error.* = true;
        }
        if (self.peekKind() == .star) {
            has_item_err = true;
            const star_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            try self.emitDiagnosticWithFix(
                .e0251_glob_import_forbidden,
                self.getTokenSpan(star_tok),
                "wildcard `*` glob imports have been retired (`DR-30`); list variants explicitly",
                "retired `*` wildcard glob",
                null,
                null,
                null,
            );
            return;
        }
        if (self.peekKind() == .kw_self_val) {
            has_item_err = true;
            const self_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            var self_end = self.getTokenSpan(self_tok).end_byte;
            if (self.peekKind() == .kw_as) {
                _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                if (isIdentifierKind(self.peekKind()) or self.peekKind() == .underscore) {
                    const al_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                    self_end = self.getTokenSpan(al_tok).end_byte;
                }
            }
            try self.emitDiagnosticWithFix(
                .e0253_retired_use_tree_self_item,
                Span.init(self.file_id, self.getTokenSpan(self_tok).start_byte, self_end),
                "`self` inside `use` braces has been retired (`DR-30`)",
                "retired `{self}` item",
                null,
                null,
                null,
            );
            return;
        }
        if (self.peekKind() == .dot) {
            _ = try self.consumeLeaf(.token_leaf, .{});
        }
        if (!isIdentifierKind(self.peekKind())) {
            has_item_err = true;
            try self.emitUnexpectedToken(
                self.peekTokenIndexNth(0),
                "expected variant or associated member identifier inside `Type.{…}`",
                "expected variant or member identifier here",
            );
            if (self.peekKind() != .rbrace and self.peekKind() != .comma and
                self.peekKind() != .semi and self.peekKind() != .eof)
            {
                _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
            }
            return;
        }
        const var_tok = try self.consumeLeaf(.token_leaf, .{});
        if (self.peekKind() == .dot or self.peekKind() == .slash) {
            const dot_span = self.getTokenSpan(self.peekTokenIndexNth(0));
            try self.consumeRetiredUseSubtreeRecovery(&has_item_err);
            try self.emitDiagnosticWithFix(
                .e0254_retired_dot_or_super_module_path,
                dot_span,
                "nested module trees inside `use` braces have been retired (`DR-30`); at most 1 level of `Type.{Variant}` projection is permitted",
                "nested `use` tree beyond 1-level `Type.{Variant}`",
                null,
                null,
                null,
            );
            return;
        }
        if (self.peekKind() == .kw_as) {
            try self.parseUseSymbolAlias(var_tok, true, &has_item_err);
        }
    }

    /// Parses one `SymbolGroupItem` inside `use <ModuleSpec>.{ … };` (`DR-30` `ADR-30B`).
    fn parseUseSymbolGroupItem(self: *Parser, has_error: *bool) anyerror!void {
        const grp_item_cst = try self.startCstNode(.use_symbol_tree);
        var has_grp_err = false;
        defer {
            self.cst.finishNode(grp_item_cst, .{ .has_error = has_grp_err });
            if (has_grp_err) has_error.* = true;
        }
        if (self.peekKind() == .star) {
            has_grp_err = true;
            const star_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            try self.emitDiagnosticWithFix(
                .e0251_glob_import_forbidden,
                self.getTokenSpan(star_tok),
                "wildcard `*` glob imports have been retired (`DR-30`); list imported symbols explicitly",
                "retired `*` wildcard glob",
                null,
                null,
                null,
            );
            return;
        }
        if (self.peekKind() == .kw_self_val) {
            has_grp_err = true;
            const self_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            var self_end = self.getTokenSpan(self_tok).end_byte;
            if (self.peekKind() == .kw_as) {
                _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                if (isIdentifierKind(self.peekKind()) or self.peekKind() == .underscore) {
                    const al_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                    self_end = self.getTokenSpan(al_tok).end_byte;
                }
            }
            try self.emitDiagnosticWithFix(
                .e0253_retired_use_tree_self_item,
                Span.init(self.file_id, self.getTokenSpan(self_tok).start_byte, self_end),
                "`self` inside `use` symbol braces has been retired (`DR-30`); write `use path as alias.{…};` instead",
                "retired `{self}` item in `use` group",
                null,
                null,
                null,
            );
            return;
        }

        if (isIdentifierKind(self.peekKind())) {
            const sym_tok = try self.consumeLeaf(.token_leaf, .{});
            const sym_kind = self.token_buffer.getToken(sym_tok).kind;
            if (lexer.classifyIdentifierOrKeyword(self.getTokenLexeme(sym_tok)).has_case_violation and
                self.options.raw_lint_candidates_out != null)
            {
                const expected_case: IdentifierCase = switch (sym_kind) {
                    .type_ident => .pascal_case,
                    .const_ident => .screaming_snake_case,
                    else => .snake_case,
                };
                try self.emitOrUpdateCasingWarning(sym_tok, expected_case);
            }

            if (self.peekKind() == .dot) {
                if (sym_kind == .type_ident) {
                    const dot_tok = try self.consumeLeaf(.token_leaf, .{});
                    if (self.peekKind() == .lbrace) {
                        const open_brace = try self.consumeLeaf(.token_leaf, .{});
                        while (self.peekKind() != .rbrace and
                            self.peekKind() != .semi and
                            self.peekKind() != .eof)
                        {
                            const inner_start = self.cursor;
                            try self.parseUseNestedVariantItem(&has_grp_err);
                            if (self.peekKind() == .comma) {
                                _ = try self.consumeLeaf(.token_leaf, .{});
                            } else {
                                break;
                            }
                            if (self.cursor == inner_start) break;
                        }
                        try self.expectClosingDelimiter(
                            .rbrace,
                            open_brace,
                            &has_grp_err,
                            "expected `}` to close `Type.{…}` variant list",
                        );
                        return;
                    }
                    if (self.peekKind() == .star) {
                        has_grp_err = true;
                        const star_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                        try self.emitDiagnosticWithFix(
                            .e0251_glob_import_forbidden,
                            Span.init(
                                self.file_id,
                                self.getTokenSpan(dot_tok).start_byte,
                                self.getTokenSpan(star_tok).end_byte,
                            ),
                            "wildcard `*` glob imports have been retired (`DR-30`); list variants explicitly",
                            "retired `*` wildcard glob",
                            null,
                            null,
                            null,
                        );
                        return;
                    }
                    try self.parseUseNestedVariantItem(&has_grp_err);
                    return;
                }

                const sym_start = self.getTokenSpan(sym_tok).start_byte;
                try self.consumeRetiredUseSubtreeRecovery(&has_grp_err);
                const end_byte = self.prevNonCarrierTokenEndByte(sym_start);
                try self.emitDiagnosticWithFix(
                    .e0254_retired_dot_or_super_module_path,
                    Span.init(self.file_id, sym_start, end_byte),
                    "nested module paths inside `use` braces have been retired (`DR-30`); write one `/` module path per `use` statement",
                    "retired dotted module path inside `use` braces",
                    null,
                    null,
                    null,
                );
                return;
            }

            if (self.peekKind() == .slash) {
                const sym_start = self.getTokenSpan(sym_tok).start_byte;
                try self.consumeRetiredUseSubtreeRecovery(&has_grp_err);
                const end_byte = self.prevNonCarrierTokenEndByte(sym_start);
                try self.emitDiagnosticWithFix(
                    .e0254_retired_dot_or_super_module_path,
                    Span.init(self.file_id, sym_start, end_byte),
                    "multi-module `{ … }` trees have been retired (`DR-30`); write one module path per `use` statement",
                    "module `/` path cannot be nested inside symbol `{ … }` braces",
                    null,
                    null,
                    null,
                );
                return;
            }

            if (self.peekKind() == .kw_as) {
                try self.parseUseSymbolAlias(sym_tok, true, &has_grp_err);
            }
            return;
        }

        if (self.peekKind() == .prim_type or isKeywordKind(self.peekKind())) {
            const bad_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            if (self.peekKind() == .dot or self.peekKind() == .slash) {
                const start_b = self.getTokenSpan(bad_tok).start_byte;
                try self.consumeRetiredUseSubtreeRecovery(&has_grp_err);
                const end_b = self.prevNonCarrierTokenEndByte(start_b);
                try self.emitDiagnosticWithFix(
                    .e0254_retired_dot_or_super_module_path,
                    Span.init(self.file_id, start_b, end_b),
                    "nested module paths inside `use` braces have been retired (`DR-30`)",
                    "retired nested module path",
                    null,
                    null,
                    null,
                );
                return;
            }
            has_grp_err = true;
            try self.emitDiagnosticWithFix(
                .e0252_invalid_use_placement_or_alias,
                self.getTokenSpan(bad_tok),
                "primitive types and reserved keywords cannot be imported as standalone symbols in `use` braces (`DR-30`)",
                "invalid symbol in `use` braces",
                null,
                null,
                null,
            );
            return;
        }

        has_grp_err = true;
        try self.emitUnexpectedToken(
            self.peekTokenIndexNth(0),
            "expected symbol identifier inside `use` braces",
            "unexpected token in `use` group",
        );
        if (self.peekKind() != .rbrace and self.peekKind() != .comma and
            self.peekKind() != .semi and self.peekKind() != .eof)
        {
            _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
        }
    }

    /// Parses `UseItem = "use" ModuleSpec [ "as" ( IDENT | "_" ) ] [ "." SymbolTree ] ";" ;` (`DR-30` `ADR-30B`–`30C`).
    fn parseUseItem(
        self: *Parser,
        item_cst: CstNodeIndex,
        has_error: *bool,
    ) anyerror!NodeIndex {
        self.cst.nodes.items(.kind)[item_cst.asInt()] = .use_item;
        const first_item_tok = self.cst.getNode(item_cst).token;
        const use_tok = try self.consumeLeaf(.use_introducer, .{});

        if (self.item_depth > 0 or self.has_seen_non_use_item) {
            has_error.* = true;
            const start_b = if (!first_item_tok.isNone())
                self.getTokenSpan(first_item_tok).start_byte
            else
                self.getTokenSpan(use_tok).start_byte;
            try self.emitDiagnosticWithFix(
                .e0252_invalid_use_placement_or_alias,
                Span.init(self.file_id, start_b, self.getTokenSpan(use_tok).end_byte),
                "`use` declarations must appear in the file header above all other declarations (`DR-30`)",
                "misplaced `use` declaration outside file import header",
                null,
                null,
                null,
            );
        }

        // [1] Parse `.use_module_spec`:
        const spec_cst = try self.startCstNode(.use_module_spec);
        const spec_start_tok = self.peekTokenIndexNth(0);
        var is_inline_string_spec = false;
        var has_slash_in_spec = false;
        var last_mod_seg_tok: TokenIndex = .none;

        if (self.peekKind() == .lbrace) {
            has_error.* = true;
            const open_brace = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            var brace_depth: u32 = 1;
            while (self.peekKind() != .eof and self.peekKind() != .semi and brace_depth > 0) {
                if (self.peekKind() == .lbrace) {
                    brace_depth += 1;
                } else if (self.peekKind() == .rbrace) {
                    brace_depth -= 1;
                }
                _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            }
            const end_b = self.prevNonCarrierTokenEndByte(self.getTokenSpan(open_brace).end_byte);
            try self.emitDiagnosticWithFix(
                .e0254_retired_dot_or_super_module_path,
                Span.init(self.file_id, self.getTokenSpan(open_brace).start_byte, end_b),
                "root `use { … }` multi-module groups have been retired (`DR-30`); write one module path per `use` statement",
                "retired root `use { … }` group",
                null,
                null,
                null,
            );
        } else if (self.peekKind() == .string_lit or
            self.peekKind() == .byte_string_lit or
            self.peekKind() == .fmt_string_lit)
        {
            is_inline_string_spec = true;
            const str_kind = self.peekKind();
            const spec_tok = try self.consumeLeaf(.token_leaf, .{});
            const spec_span = self.getTokenSpan(spec_tok);
            const spec_lex = self.getTokenLexeme(spec_tok);
            const is_plain_double_quoted = str_kind == .string_lit and
                spec_lex.len >= 2 and
                spec_lex[0] == '"' and
                !std.mem.startsWith(u8, spec_lex, "\"\"\"");
            const opt_unquoted = if (is_plain_double_quoted)
                extractSingleLineUnquotedSpec(spec_lex)
            else
                null;

            if (opt_unquoted == null) {
                has_error.* = true;
                try self.emitDiagnosticWithFix(
                    .e0252_invalid_use_placement_or_alias,
                    spec_span,
                    "inline package `use` specifier must be a plain single-line `\"…\"` string literal (`DR-30`)",
                    "raw, multiline, byte, and interpolated `f\"…\"` string specifiers are forbidden",
                    null,
                    null,
                    null,
                );
            } else if (!isValidInlineUseSpec(opt_unquoted.?)) {
                has_error.* = true;
                try self.emitDiagnosticWithFix(
                    .e0013_invalid_manifest_or_pkg_name,
                    spec_span,
                    "malformed inline package import specifier",
                    "expected `<pkg>@<semver_req>[/<subpath>]`, `github.com/<org>/<repo>@<rev>[/<subpath>]`, `https://…`, or `./…`",
                    null,
                    null,
                    null,
                );
            }
        } else if (self.peekKind() == .dot) {
            const dot_tok = try self.consumeLeaf(.token_leaf, .{});
            if (self.peekKind() == .slash) {
                has_slash_in_spec = true;
                _ = try self.consumeLeaf(.token_leaf, .{});
            } else {
                has_error.* = true;
                const dot_span = self.getTokenSpan(dot_tok);
                try self.emitDiagnosticWithFix(
                    .e0254_retired_dot_or_super_module_path,
                    dot_span,
                    "relative module paths require `./` (`DR-30`); write `use ./<module>;`",
                    "missing `/` after leading `.`",
                    dot_span,
                    "./",
                    "replace `.` with `./`",
                );
            }
            last_mod_seg_tok = try self.parseUseModPath(has_error, &has_slash_in_spec);
        } else if (self.peekKind() == .dotdot) {
            const first_dd = try self.consumeLeaf(.token_leaf, .{});
            if (self.peekKind() == .slash) {
                has_slash_in_spec = true;
                _ = try self.consumeLeaf(.token_leaf, .{});
                while (self.peekKind() == .dotdot) {
                    const next_dd = try self.consumeLeaf(.token_leaf, .{});
                    if (self.peekKind() == .slash) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                    } else {
                        has_error.* = true;
                        const dd_span = self.getTokenSpan(next_dd);
                        try self.emitDiagnosticWithFix(
                            .e0254_retired_dot_or_super_module_path,
                            dd_span,
                            "parent module climb `..` must be followed by `/` (`../`, `DR-30`)",
                            "missing `/` after `..`",
                            dd_span,
                            "../",
                            "replace `..` with `../`",
                        );
                        break;
                    }
                }
            } else {
                has_error.* = true;
                const dd_span = self.getTokenSpan(first_dd);
                try self.emitDiagnosticWithFix(
                    .e0254_retired_dot_or_super_module_path,
                    dd_span,
                    "parent module paths require `../` (`DR-30`); write `use ../<module>;`",
                    "missing `/` after `..`",
                    dd_span,
                    "../",
                    "replace `..` with `../`",
                );
            }
            last_mod_seg_tok = try self.parseUseModPath(has_error, &has_slash_in_spec);
        } else if (self.peekKind() == .kw_self_val and
            (self.peekKindNth(1) == .dot or self.peekKindNth(1) == .slash))
        {
            has_error.* = true;
            const self_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            const sep_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            const prefix_span = Span.init(
                self.file_id,
                self.getTokenSpan(self_tok).start_byte,
                self.getTokenSpan(sep_tok).end_byte,
            );
            try self.emitDiagnosticWithFix(
                .e0254_retired_dot_or_super_module_path,
                prefix_span,
                "`self` module path prefix has been retired (`DR-30`); use `./` for sibling modules",
                "retired `self` module prefix; write `./`",
                prefix_span,
                "./",
                "replace `self.` with `./`",
            );
            has_slash_in_spec = true;
            last_mod_seg_tok = try self.parseUseModPath(has_error, &has_slash_in_spec);
        } else if (self.peekKind() == .ident and
            std.mem.eql(u8, self.peekLexemeNth(0), "super") and
            (self.peekKindNth(1) == .dot or self.peekKindNth(1) == .slash))
        {
            has_error.* = true;
            const first_super = self.peekTokenIndexNth(0);
            var super_end_byte = self.getTokenSpan(first_super).end_byte;
            var hop_count: usize = 0;
            while (self.peekKind() == .ident and
                std.mem.eql(u8, self.peekLexemeNth(0), "super") and
                (self.peekKindNth(1) == .dot or self.peekKindNth(1) == .slash))
            {
                _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                const sep_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                super_end_byte = self.getTokenSpan(sep_tok).end_byte;
                hop_count += 1;
            }
            const super_span = Span.init(
                self.file_id,
                self.getTokenSpan(first_super).start_byte,
                super_end_byte,
            );
            var climb_buf: [64]u8 = undefined;
            const opt_climb_fix: ?[]const u8 = if (hop_count * 3 <= climb_buf.len) blk_fix: {
                var idx: usize = 0;
                while (idx < hop_count) : (idx += 1) {
                    @memcpy(climb_buf[idx * 3 .. idx * 3 + 3], "../");
                }
                break :blk_fix climb_buf[0 .. hop_count * 3];
            } else null;
            try self.emitDiagnosticWithFix(
                .e0254_retired_dot_or_super_module_path,
                super_span,
                "`super` module path prefix has been retired (`DR-30`); use `../` for parent modules",
                "retired `super` module prefix; write `../`",
                super_span,
                opt_climb_fix,
                "replace `super.` with `../`",
            );
            has_slash_in_spec = true;
            last_mod_seg_tok = try self.parseUseModPath(has_error, &has_slash_in_spec);
        } else {
            last_mod_seg_tok = try self.parseUseModPath(has_error, &has_slash_in_spec);
        }
        self.cst.finishNode(spec_cst, .{ .has_error = has_error.* });

        // [2] Optional module binding alias `[ "as" ( IDENT | "_" ) ]`:
        var mod_alias_tok: TokenIndex = .none;
        var has_as_clause = false;
        if (self.peekKind() == .kw_as) {
            has_as_clause = true;
            _ = try self.consumeLeaf(.token_leaf, .{});
            if (self.peekKind() == .underscore) {
                const us_tok = try self.consumeLeaf(.token_leaf, .{});
                mod_alias_tok = us_tok;
                if (is_inline_string_spec) {
                    has_error.* = true;
                    try self.emitDiagnosticWithFix(
                        .e0013_invalid_manifest_or_pkg_name,
                        self.getTokenSpan(us_tok),
                        "inline package alias must be a non-reserved `snake_case` identifier",
                        "`_` cannot be used as an inline package alias",
                        null,
                        null,
                        null,
                    );
                }
            } else if (self.peekKind() == .ident) {
                const al_tok = try self.consumeLeaf(.token_leaf, .{});
                mod_alias_tok = al_tok;
                const al_lex = self.getTokenLexeme(al_tok);
                if (lexer.classifyIdentifierOrKeyword(al_lex).has_case_violation) {
                    has_error.* = true;
                    try self.emitDiagnosticWithFix(
                        .e0252_invalid_use_placement_or_alias,
                        self.getTokenSpan(al_tok),
                        "module alias after `as` must be `snake_case` (`DR-30`)",
                        "non-`snake_case` module alias",
                        null,
                        null,
                        null,
                    );
                } else if (is_inline_string_spec and RESERVED_INLINE_USE_ALIAS_MAP.has(al_lex)) {
                    has_error.* = true;
                    try self.emitDiagnosticWithFix(
                        .e0013_invalid_manifest_or_pkg_name,
                        self.getTokenSpan(al_tok),
                        "inline package alias must not shadow reserved root namespace identifiers",
                        "choose a non-reserved `snake_case` package alias",
                        null,
                        null,
                        null,
                    );
                }
            } else if (!is_inline_string_spec and !last_mod_seg_tok.isNone() and
                (self.peekKind() == .prim_type or isKeywordKind(self.peekKind())) and
                std.mem.eql(u8, self.peekLexemeNth(0), self.getTokenLexeme(last_mod_seg_tok)))
            {
                // Allow self-named module alias on built-in segment names (`pub use ./str as str.{String};`, `use cx/async as async.{…};`):
                mod_alias_tok = try self.consumeLeaf(.token_leaf, .{});
            } else if (isIdentifierKind(self.peekKind()) or
                isKeywordKind(self.peekKind()) or
                self.peekKind() == .prim_type)
            {
                has_error.* = true;
                const bad_al = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                try self.emitDiagnosticWithFix(
                    .e0252_invalid_use_placement_or_alias,
                    self.getTokenSpan(bad_al),
                    "module alias after `as` must be a `snake_case` identifier (`DR-30`)",
                    "invalid module alias",
                    null,
                    null,
                    null,
                );
            } else {
                has_error.* = true;
                try self.emitUnexpectedToken(
                    self.peekTokenIndexNth(0),
                    "expected `snake_case` module alias after `as`",
                    "missing module alias",
                );
            }
        }

        // [3] Optional symbol projection `[ "." SymbolTree ]`:
        var has_symbol_tree = false;
        if (self.peekKind() == .dot) {
            has_symbol_tree = true;
            const sym_cst = try self.startCstNode(.use_symbol_tree);
            var has_sym_err = false;
            const dot_tok = try self.consumeLeaf(.token_leaf, .{});

            if (self.peekKind() == .star) {
                has_sym_err = true;
                const star_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                try self.emitDiagnosticWithFix(
                    .e0251_glob_import_forbidden,
                    Span.init(
                        self.file_id,
                        self.getTokenSpan(dot_tok).start_byte,
                        self.getTokenSpan(star_tok).end_byte,
                    ),
                    "wildcard `*` glob imports have been retired (`DR-30`); list imported symbols explicitly",
                    "retired `*` wildcard glob",
                    null,
                    null,
                    null,
                );
            } else if (self.peekKind() == .lbrace) {
                const open_brace = try self.consumeLeaf(.token_leaf, .{});
                while (self.peekKind() != .rbrace and
                    self.peekKind() != .semi and
                    self.peekKind() != .eof)
                {
                    const grp_start = self.cursor;
                    try self.parseUseSymbolGroupItem(&has_sym_err);
                    if (self.peekKind() == .comma) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                    } else {
                        break;
                    }
                    if (self.cursor == grp_start) break;
                }
                try self.expectClosingDelimiter(
                    .rbrace,
                    open_brace,
                    &has_sym_err,
                    "expected `}` to close `use` symbol list",
                );
            } else if (isIdentifierKind(self.peekKind()) or
                self.peekKind() == .prim_type or
                isKeywordKind(self.peekKind()))
            {
                const first_sym = try self.consumeLeaf(.token_leaf, .{});
                const first_sym_kind = self.token_buffer.getToken(first_sym).kind;

                if (self.peekKind() == .dot or self.peekKind() == .slash) {
                    if (first_sym_kind == .type_ident and self.peekKind() == .dot) {
                        const inner_dot = try self.consumeLeaf(.token_leaf, .{});
                        if (self.peekKind() == .lbrace) {
                            const open_brace = try self.consumeLeaf(.token_leaf, .{});
                            while (self.peekKind() != .rbrace and
                                self.peekKind() != .semi and
                                self.peekKind() != .eof)
                            {
                                const inner_start = self.cursor;
                                try self.parseUseNestedVariantItem(&has_sym_err);
                                if (self.peekKind() == .comma) {
                                    _ = try self.consumeLeaf(.token_leaf, .{});
                                } else {
                                    break;
                                }
                                if (self.cursor == inner_start) break;
                            }
                            try self.expectClosingDelimiter(
                                .rbrace,
                                open_brace,
                                &has_sym_err,
                                "expected `}` to close `Type.{…}` variant list",
                            );
                        } else if (self.peekKind() == .star) {
                            has_sym_err = true;
                            const star_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                            try self.emitDiagnosticWithFix(
                                .e0251_glob_import_forbidden,
                                Span.init(
                                    self.file_id,
                                    self.getTokenSpan(inner_dot).start_byte,
                                    self.getTokenSpan(star_tok).end_byte,
                                ),
                                "wildcard `*` glob imports have been retired (`DR-30`); list variants explicitly",
                                "retired `*` wildcard glob",
                                null,
                                null,
                                null,
                            );
                        } else {
                            try self.parseUseNestedVariantItem(&has_sym_err);
                        }
                    } else {
                        const path_start = self.getTokenSpan(spec_start_tok).start_byte;
                        try self.consumeRetiredUseSubtreeRecovery(&has_sym_err);
                        const path_end = self.prevNonCarrierTokenEndByte(path_start);
                        try self.emitDiagnosticWithFix(
                            .e0254_retired_dot_or_super_module_path,
                            Span.init(self.file_id, path_start, path_end),
                            "dotted module paths in `use` have been retired (`DR-30`); use `/` for module paths and `.` only for symbol projection",
                            "retired dotted module path; separate modules with `/`",
                            null,
                            null,
                            null,
                        );
                    }
                } else {
                    if (!isIdentifierKind(first_sym_kind)) {
                        has_sym_err = true;
                        try self.emitDiagnosticWithFix(
                            .e0252_invalid_use_placement_or_alias,
                            self.getTokenSpan(first_sym),
                            "expected valid symbol identifier after `.` in `use` declaration (`DR-30`)",
                            "invalid symbol name after `.`",
                            null,
                            null,
                            null,
                        );
                    }
                    if (self.peekKind() == .kw_as) {
                        try self.parseUseSymbolAlias(first_sym, true, &has_sym_err);
                    }
                }
            } else {
                has_sym_err = true;
                try self.emitUnexpectedToken(
                    self.peekTokenIndexNth(0),
                    "expected symbol identifier or `{` after `.` in `use` declaration",
                    "incomplete `use` symbol projection",
                );
            }

            if (has_sym_err) has_error.* = true;
            self.cst.finishNode(sym_cst, .{ .has_error = has_sym_err });
        }

        // [4] Enforce non-bare inline `"url@ver"` package bindings (`E0252`):
        if (is_inline_string_spec and !has_as_clause and !has_symbol_tree) {
            has_error.* = true;
            try self.emitDiagnosticWithFix(
                .e0252_invalid_use_placement_or_alias,
                self.getTokenSpan(spec_start_tok),
                "inline package `use \"…\"` requires `as <snake_alias>` or `.<SymbolTree>` (`DR-30`)",
                "missing `as <snake_alias>` or `.{Symbol, …}` binding",
                null,
                null,
                null,
            );
        }

        _ = try self.expectToken(
            .semi,
            has_error,
            "expected `;` after `use` declaration",
            "expected `;` here",
        );

        self.cst.finishNode(item_cst, .{ .has_error = has_error.* });
        return self.ast.appendNodeWithCst(.{
            .tag = .use_decl,
            .main_token = use_tok,
            .lhs = if (!mod_alias_tok.isNone()) PackedOperand.initToken(mod_alias_tok) else .NONE,
        }, item_cst);
    }

    /// Returns `true` if `const <ident> = @c_import(…)` starts at the identifier cursor (`W0201` `snake_case` module binding).
    fn isConstCImportBindingAtIdent(self: *const Parser) bool {
        return self.peekKindNth(1) == .eq and
            self.peekKindNth(2) == .at and
            std.mem.eql(u8, self.peekLexemeNth(3), "c_import");
    }

    /// Parses `ConstItem = "const" CONST_IDENT [ ":" Type ] [ "=" Expr ] ";" ;`.
    fn parseConstItem(
        self: *Parser,
        item_cst: CstNodeIndex,
        has_error: *bool,
    ) anyerror!NodeIndex {
        self.cst.nodes.items(.kind)[item_cst.asInt()] = .const_item;
        const const_tok = try self.consumeLeaf(.const_introducer, .{});
        const is_c_import_alias = self.isConstCImportBindingAtIdent();
        const name_tok = try self.expectIdentifierWithCasing(
            if (is_c_import_alias) .ident else .const_ident,
            if (is_c_import_alias) .snake_case else .screaming_snake_case,
            has_error,
            "expected constant identifier after `const`",
        );

        var type_op: PackedOperand = .NONE;
        if (self.peekKind() == .colon) {
            _ = try self.consumeLeaf(.token_leaf, .{});
            type_op = PackedOperand.initNode(try self.parseType());
        } else if (self.isUnambiguousMissingColonTypeStart(false)) {
            has_error.* = true;
            try self.emitMissingColonBeforeType(name_tok);
            type_op = PackedOperand.initNode(try self.parseType());
        }

        var init_op: PackedOperand = .NONE;
        if (self.peekKind() == .eq) {
            _ = try self.consumeLeaf(.token_leaf, .{});
            init_op = PackedOperand.initNode(try self.parseExpr(true));
        }

        if (self.peekKind() == .semi) {
            _ = try self.consumeLeaf(.token_leaf, .{});
        } else {
            has_error.* = true;
            try self.emitUnexpectedToken(
                self.peekTokenIndexNth(0),
                "expected `;` after `const` declaration",
                "expected `;` here",
            );
            try self.skipToRecoveryAnchor(ITEM_CONSUME_SET, ITEM_STOP_SET, false);
        }

        self.cst.finishNode(item_cst, .{ .has_error = has_error.* });
        return self.ast.appendNodeWithCst(.{
            .tag = .const_decl,
            .main_token = const_tok,
            .lhs = type_op,
            .rhs = init_op,
        }, item_cst);
    }

    /// Parses `TypeAliasItem = "type" TYPE_IDENT [ TypeParams ] [ ":" ConstraintExpr ] [ "=" ( Type | ConstraintExpr ) ] ";" ;`.
    fn parseTypeAliasItem(
        self: *Parser,
        item_cst: CstNodeIndex,
        has_error: *bool,
    ) anyerror!NodeIndex {
        self.cst.nodes.items(.kind)[item_cst.asInt()] = .type_alias_item;
        const type_tok = try self.consumeLeaf(.type_alias_introducer, .{});
        _ = try self.expectIdentifierWithCasing(
            .type_ident,
            .pascal_case,
            has_error,
            "expected `PascalCase` type identifier after `type`",
        );

        if (self.peekKind() == .lbracket) {
            try self.parseTypeParams(has_error);
        }
        if (self.peekKind() == .colon) {
            _ = try self.consumeLeaf(.token_leaf, .{});
            _ = try self.parseConstraintExpr(has_error);
        }
        if (self.peekKind() == .kw_where) {
            try self.parseWhereClause(has_error);
        }

        var target_type_op: PackedOperand = .NONE;
        var refine_pat_op: PackedOperand = .NONE;

        if (self.peekKind() == .eq) {
            _ = try self.consumeLeaf(.token_leaf, .{});
            if (self.peekKind() == .kw_bit_field) {
                has_error.* = true;
                const bf_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                try self.emitUnexpectedToken(
                    bf_tok,
                    "`type Name = bit_field …` has been retired; declare `bit_field Name: BackingInt { … }` directly",
                    "retired `type … = bit_field`; use top-level `bit_field Name: Type { … }`",
                );
                if (self.peekKind() == .lparen) {
                    const open_paren = try self.consumeLeaf(.token_leaf, .{});
                    target_type_op = PackedOperand.initNode(try self.parseType());
                    try self.expectClosingDelimiter(
                        .rparen,
                        open_paren,
                        has_error,
                        "expected `)` after `bit_field` backing integer type",
                    );
                } else {
                    if (self.peekKind() == .colon) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                    }
                    target_type_op = PackedOperand.initNode(try self.parseType());
                }
                if (self.peekKind() == .lbrace) {
                    var dummy_members: std.ArrayList(u32) = .empty;
                    defer dummy_members.deinit(self.ast.allocator);
                    var dummy_count: u32 = 0;
                    try self.parseBitFieldBody(&dummy_members, &dummy_count, has_error);
                }
                if (self.peekKind() == .semi) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                }
                self.cst.finishNode(item_cst, .{ .has_error = true });
                return self.ast.appendNodeWithCst(.{
                    .tag = .type_alias_decl,
                    .main_token = type_tok,
                    .lhs = target_type_op,
                    .rhs = refine_pat_op,
                }, item_cst);
            }

            if (self.peekKind() == .ident and
                std.mem.eql(u8, self.peekLexemeNth(0), "distinct") and
                TYPE_STARTER_SET.contains(self.peekKindNth(1)))
            {
                has_error.* = true;
                const distinct_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                try self.emitDiagnosticWithFix(
                    .e0258_retired_distinct_or_tilde_syntax,
                    self.getTokenSpan(distinct_tok),
                    "`type Name = distinct T;` has been retired (`DR-31` `ADR-31C`); " ++
                        "declare a nominal tuple struct `struct Name(T);` (or `@repr(transparent) struct Name(pub T);`) instead",
                    "retired `distinct` type declaration; declare a tuple struct instead",
                    null,
                    null,
                    null,
                );
            }

            const first_target = try self.parseIntersectBound(.none, has_error);
            if (self.peekKind() == .pipe) {
                var union_members: std.ArrayList(u32) = .empty;
                defer union_members.deinit(self.ast.allocator);
                try union_members.append(self.ast.allocator, first_target.asInt());
                while (self.peekKind() == .pipe) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    try union_members.append(
                        self.ast.allocator,
                        (try self.parseIntersectBound(.none, has_error)).asInt(),
                    );
                }
                target_type_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(union_members.items));
                refine_pat_op = .{ .tag = .extra, .payload = @intCast(union_members.items.len) };
            } else {
                target_type_op = PackedOperand.initNode(first_target);
                if (self.peekKind() == .kw_is) {
                    has_error.* = true;
                    try self.consumeRetiredTypeRefinement(has_error);
                } else if (self.peekKind() == .kw_where) {
                    try self.parseWhereClause(has_error);
                }
            }
        }
        if (self.peekKind() == .kw_where) {
            try self.parseWhereClause(has_error);
        }

        if (self.peekKind() == .semi) {
            _ = try self.consumeLeaf(.token_leaf, .{});
        } else {
            has_error.* = true;
            try self.emitUnexpectedToken(
                self.peekTokenIndexNth(0),
                "expected `;` after `type` declaration",
                "expected `;` here",
            );
            try self.skipToRecoveryAnchor(ITEM_CONSUME_SET, ITEM_STOP_SET, false);
        }

        self.cst.finishNode(item_cst, .{ .has_error = has_error.* });
        return self.ast.appendNodeWithCst(.{
            .tag = .type_alias_decl,
            .main_token = type_tok,
            .lhs = target_type_op,
            .rhs = refine_pat_op,
        }, item_cst);
    }

    /// Parses `StructItem` or `UnionItem` (`"struct" | "union" TYPE_IDENT [TypeParams] [WhereClause] "{" { StructField } "}"`).
    fn parseStructOrUnionItem(
        self: *Parser,
        item_cst: CstNodeIndex,
        is_union: bool,
        has_error: *bool,
    ) anyerror!NodeIndex {
        self.cst.nodes.items(.kind)[item_cst.asInt()] = if (is_union) .union_item else .struct_item;
        const kw_tok = try self.consumeLeaf(
            if (is_union) .union_introducer else .struct_introducer,
            .{},
        );
        _ = try self.expectIdentifierWithCasing(
            .type_ident,
            .pascal_case,
            has_error,
            if (is_union) "expected `PascalCase` union name" else "expected `PascalCase` struct name",
        );

        if (self.peekKind() == .lbracket) {
            try self.parseTypeParams(has_error);
        }
        if (self.peekKind() == .kw_where) {
            try self.parseWhereClause(has_error);
        }

        var field_nodes: std.ArrayList(u32) = .empty;
        defer field_nodes.deinit(self.ast.allocator);
        var opt_tuple_lparen: ?TokenIndex = null;

        if (!is_union and self.peekKind() == .lparen) {
            const open_paren = try self.consumeLeaf(.token_leaf, .{});
            opt_tuple_lparen = open_paren;
            while (self.peekKind() != .rparen and
                self.peekKind() != .semi and
                self.peekKind() != .lbrace and
                self.peekKind() != .eof)
            {
                const loop_start = self.cursor;
                const field_cst = try self.startCstNode(.tuple_struct_field);
                var has_field_err = false;
                try self.parseAttributes(&has_field_err);
                try self.parseVisibility(&has_field_err);
                const field_ty = try self.parseType();
                try field_nodes.append(self.ast.allocator, field_ty.asInt());
                if (has_field_err) has_error.* = true;
                self.cst.finishNode(field_cst, .{ .has_error = has_field_err });
                if (self.peekKind() == .comma) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                } else {
                    break;
                }
                if (self.cursor == loop_start) break;
            }
            try self.expectClosingDelimiter(
                .rparen,
                open_paren,
                has_error,
                "expected `)` to close tuple `struct` fields",
            );
            if (field_nodes.items.len == 0 and !has_error.*) {
                has_error.* = true;
                const open_span = self.getTokenSpan(open_paren);
                const close_end_byte = self.prevNonCarrierTokenEndByte(open_span.end_byte);
                const parens_span = Span.init(self.file_id, open_span.start_byte, close_end_byte);
                try self.emitDiagnosticWithFix(
                    .e0201_unexpected_token,
                    parens_span,
                    "empty tuple `struct` `()` is not permitted (`DR-31` §2.1); declare canonical unit `struct` without `()`",
                    "remove empty `()` to declare unit `struct`",
                    parens_span,
                    "",
                    "remove empty `()`",
                );
            }
            if (self.peekKind() == .kw_where) {
                try self.parseWhereClause(has_error);
            }
            if (self.peekKind() == .semi) {
                _ = try self.consumeLeaf(.token_leaf, .{});
            } else {
                has_error.* = true;
                try self.emitUnexpectedToken(
                    self.peekTokenIndexNth(0),
                    "expected `;` after tuple `struct` declaration (`struct Name(…);`)",
                    "expected `;` here",
                );
            }
        } else if (self.peekKind() == .lbrace) {
            try self.parseStructFieldsBlock(&field_nodes, if (is_union) "union" else "struct", has_error);
        } else if (self.peekKind() == .semi) {
            _ = try self.consumeLeaf(.token_leaf, .{});
        } else {
            has_error.* = true;
            try self.emitUnexpectedToken(
                self.peekTokenIndexNth(0),
                "expected `{` to open field declaration block",
                "expected `{` here",
            );
            try self.skipToRecoveryAnchor(ITEM_CONSUME_SET, ITEM_STOP_SET, false);
        }

        self.cst.finishNode(item_cst, .{ .has_error = has_error.* });
        var lhs_op: PackedOperand = .NONE;
        var rhs_op: PackedOperand = .NONE;
        if (opt_tuple_lparen) |lparen_tok| {
            var tuple_words: std.ArrayList(u32) = .empty;
            defer tuple_words.deinit(self.ast.allocator);
            try tuple_words.ensureTotalCapacity(self.ast.allocator, 1 + field_nodes.items.len);
            tuple_words.appendAssumeCapacity(@intCast(field_nodes.items.len));
            tuple_words.appendSliceAssumeCapacity(field_nodes.items);
            lhs_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(tuple_words.items));
            rhs_op = PackedOperand.initToken(lparen_tok);
        } else if (field_nodes.items.len > 0) {
            lhs_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(field_nodes.items));
            rhs_op = .{ .tag = .extra, .payload = @intCast(field_nodes.items.len) };
        }
        return self.ast.appendNodeWithCst(.{
            .tag = if (is_union) .union_decl else .struct_decl,
            .main_token = kw_tok,
            .lhs = lhs_op,
            .rhs = rhs_op,
        }, item_cst);
    }

    /// Returns `true` if `peek(0)` starts an inline `[pub…] [async|unsafe|comptime|extern…] fn` or `[pub…] subscript`.
    fn isInlineMethodInTypeBody(self: *const Parser) bool {
        var off: usize = 0;
        if (self.peekKindNth(off) == .kw_pub) {
            off += 1;
            if (self.peekKindNth(off) == .lparen) {
                off += 1;
                if (self.peekKindNth(off) != .rparen and self.peekKindNth(off) != .eof) off += 1;
                if (self.peekKindNth(off) == .rparen) off += 1;
            }
        }
        if (self.peekKindNth(off) == .kw_subscript) return true;
        var steps: usize = 0;
        while (steps < 6) : (steps += 1) {
            switch (self.peekKindNth(off)) {
                .kw_async, .kw_unsafe, .kw_comptime => off += 1,
                .kw_extern => {
                    off += 1;
                    if (self.peekKindNth(off) == .string_lit) off += 1;
                },
                .kw_fn => return true,
                else => return false,
            }
        }
        return self.peekKindNth(off) == .kw_fn;
    }

    /// Consumes an illegal inline `fn` or `subscript` inside a nominal type body into `member_cst` and emits `E0232`.
    fn recoverInlineMethodInTypeDecl(
        self: *Parser,
        member_cst: CstNodeIndex,
        first_member_tok: TokenIndex,
        container_kind: []const u8,
        has_error: *bool,
    ) !void {
        has_error.* = true;
        self.cst.nodes.items(.kind)[member_cst.asInt()] = .invalid_parse_subtree;

        // Consume signature tokens up to body `{`, expression `=>` / `=`, `;`, or enclosing `}`:
        while (self.peekKind() != .eof and
            self.peekKind() != .lbrace and
            self.peekKind() != .fat_arrow and
            self.peekKind() != .eq and
            self.peekKind() != .semi and
            self.peekKind() != .rbrace)
        {
            const cur_kind = self.peekKind();
            if (cur_kind == .lparen or cur_kind == .lbracket) {
                const close_kind: TokenKind = if (cur_kind == .lparen) .rparen else .rbracket;
                var depth: u32 = 1;
                _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                while (self.peekKind() != .eof and depth > 0) {
                    const inner = self.peekKind();
                    if (inner == cur_kind) {
                        depth += 1;
                    } else if (inner == close_kind) {
                        depth -= 1;
                    } else if (inner == .rbrace and depth == 1) {
                        break;
                    }
                    _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                }
            } else {
                _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            }
        }

        // Consume `{ … }` block body, `= expr ;` body, or declaration `;`:
        if (self.peekKind() == .lbrace) {
            var brace_depth: u32 = 1;
            _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            while (self.peekKind() != .eof and brace_depth > 0) {
                const inner = self.peekKind();
                if (inner == .lbrace) {
                    brace_depth += 1;
                } else if (inner == .rbrace) {
                    brace_depth -= 1;
                }
                _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            }
        } else if (self.peekKind() == .eq) {
            _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            var nested_depth: u32 = 0;
            while (self.peekKind() != .eof) {
                const inner = self.peekKind();
                if (nested_depth == 0 and (inner == .semi or inner == .rbrace)) break;
                if (inner == .lparen or inner == .lbracket or inner == .lbrace) {
                    nested_depth += 1;
                } else if (inner == .rparen or inner == .rbracket or inner == .rbrace) {
                    if (nested_depth > 0) nested_depth -= 1;
                }
                _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            }
            if (self.peekKind() == .semi) {
                _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            }
        } else if (self.peekKind() == .semi) {
            _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
        }
        if (self.peekKind() == .comma) {
            _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
        }

        const last_tok = if (self.cursor > 0) TokenIndex.fromInt(self.cursor - 1) else first_member_tok;
        const member_span = Span.init(
            self.file_id,
            self.getTokenSpan(first_member_tok).start_byte,
            self.getTokenSpan(last_tok).end_byte,
        );
        if (self.diagnostic_sink) |sink| {
            const msg = try std.fmt.allocPrint(
                sink.arena.asAllocator(),
                "inline methods and `subscript` items are not allowed inside `{s}` bodies (`ADR-23B`); move them into an `impl` block",
                .{container_kind},
            );
            try self.emitDiagnosticWithFix(
                .e0232_inline_method_in_type_decl,
                member_span,
                msg,
                "move this method or `subscript` into a separate `impl` block",
                null,
                null,
                null,
            );
        }
        self.cst.finishNode(member_cst, .{ .has_error = true });
    }

    /// Parses `"{ " { StructField } "}"` into `field_nodes` and `self.cst`.
    fn parseStructFieldsBlock(
        self: *Parser,
        field_nodes: *std.ArrayList(u32),
        container_kind: []const u8,
        has_error: *bool,
    ) anyerror!void {
        const open_brace = try self.consumeLeaf(.token_leaf, .{});
        while (self.peekKind() != .rbrace and self.peekKind() != .eof) {
            const loop_start = self.cursor;
            const first_member_tok = self.peekTokenIndexNth(0);
            const field_cst = try self.startCstNode(.struct_field);
            var has_field_err = false;

            try self.parseAttributes(&has_field_err);
            const saved_allow_field = self.is_allowing_non_canonical_case;
            if (self.hasAllowNonCanonicalCaseAttr(field_cst)) {
                self.is_allowing_non_canonical_case = true;
            }
            defer self.is_allowing_non_canonical_case = saved_allow_field;
            try self.parseVisibility(&has_field_err);

            if (self.isInlineMethodInTypeBody()) {
                try self.recoverInlineMethodInTypeDecl(
                    field_cst,
                    first_member_tok,
                    container_kind,
                    has_error,
                );
                continue;
            }

            if (isIdentifierKind(self.peekKind())) {
                const field_tok = try self.expectIdentifierWithCasing(
                    .ident,
                    .snake_case,
                    &has_field_err,
                    "expected `snake_case` field name",
                );
                if (self.peekKind() == .colon) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                } else if (self.isUnambiguousMissingColonTypeStart(false)) {
                    has_field_err = true;
                    try self.emitMissingColonBeforeType(field_tok);
                } else {
                    _ = try self.expectToken(
                        .colon,
                        &has_field_err,
                        "expected `:` after struct field name",
                        "expected `:` before field type",
                    );
                }
                try field_nodes.append(self.ast.allocator, (try self.parseType()).asInt());

                if (self.peekKind() == .eq) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    _ = try self.parseExpr(true);
                }
                try self.consumeMemberSeparator(&has_field_err);
            } else {
                has_field_err = true;
                has_error.* = true;
                try self.emitUnexpectedToken(
                    self.peekTokenIndexNth(0),
                    "expected field declaration inside `{ … }`",
                    "unexpected token in field list",
                );
                try self.skipToRecoveryAnchor(
                    STRUCT_FIELD_CONSUME_SET,
                    STRUCT_FIELD_STOP_SET,
                    false,
                );
            }

            if (has_field_err) has_error.* = true;
            self.cst.finishNode(field_cst, .{ .has_error = has_field_err });
            if (self.cursor == loop_start) {
                _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
            }
        }
        try self.expectClosingDelimiter(
            .rbrace,
            open_brace,
            has_error,
            "expected `}` to close struct or union body",
        );
    }

    /// Parses `BitFieldItem = "bit_field" TYPE_IDENT ":" Type "{" { BitFieldMember } "}" ;` (`ADR-22D`).
    fn parseBitFieldItem(
        self: *Parser,
        item_cst: CstNodeIndex,
        has_error: *bool,
    ) anyerror!NodeIndex {
        self.cst.nodes.items(.kind)[item_cst.asInt()] = .struct_item;
        const bf_tok = try self.consumeLeaf(.struct_introducer, .{});
        _ = try self.expectIdentifierWithCasing(
            .type_ident,
            .pascal_case,
            has_error,
            "expected `PascalCase` identifier after `bit_field`",
        );
        const backing_ty = if (self.peekKind() == .lparen) blk: {
            has_error.* = true;
            const open_paren = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            const ty_start_tok = self.peekTokenIndexNth(0);
            const inner_ty = try self.parseType();
            const ty_end_tok = if (self.cursor > 0)
                TokenIndex.fromInt(self.cursor - 1)
            else
                ty_start_tok;
            try self.expectClosingDelimiter(
                .rparen,
                open_paren,
                has_error,
                "expected `)` after `bit_field` backing integer type",
            );
            const close_end_tok = if (self.cursor > 0)
                TokenIndex.fromInt(self.cursor - 1)
            else
                open_paren;
            const paren_span = Span.init(
                self.file_id,
                self.getTokenSpan(open_paren).start_byte,
                self.getTokenSpan(close_end_tok).end_byte,
            );
            if (self.diagnostic_sink) |sink| {
                const ty_start_span = self.getTokenSpan(ty_start_tok);
                const ty_end_span = self.getTokenSpan(ty_end_tok);
                var opt_rep: ?[]const u8 = null;
                if (ty_start_span.start_byte <= ty_end_span.end_byte and ty_end_span.end_byte <= self.source.len) {
                    const ty_slice = std.mem.trim(u8, self.source[ty_start_span.start_byte..ty_end_span.end_byte], " \t\r\n");
                    if (ty_slice.len > 0) {
                        opt_rep = try std.fmt.allocPrint(sink.arena.asAllocator(), ": {s}", .{ty_slice});
                    }
                }
                try self.emitDiagnosticWithFix(
                    .e0201_unexpected_token,
                    paren_span,
                    "parenthesized `bit_field Name(Type)` syntax has been retired; write `bit_field Name: Type` instead",
                    "retired `(Type)` backing syntax; use `: Type`",
                    paren_span,
                    opt_rep,
                    "replace `(Type)` with `: Type`",
                );
            }
            break :blk inner_ty;
        } else blk: {
            _ = try self.expectToken(
                .colon,
                has_error,
                "expected `:` and backing integer type after `bit_field` name",
                "expected `:` here",
            );
            break :blk try self.parseType();
        };

        var member_words: std.ArrayList(u32) = .empty;
        defer member_words.deinit(self.ast.allocator);
        try member_words.append(self.ast.allocator, 0);
        var member_count: u32 = 0;

        if (self.peekKind() == .lbrace) {
            try self.parseBitFieldBody(&member_words, &member_count, has_error);
        } else {
            has_error.* = true;
            try self.emitUnexpectedToken(
                self.peekTokenIndexNth(0),
                "expected `{` to open `bit_field` member block",
                "expected `{` here",
            );
        }
        member_words.items[0] = member_count;

        self.cst.finishNode(item_cst, .{ .has_error = has_error.* });
        const rhs_op: PackedOperand = if (member_count > 0)
            PackedOperand.initExtra(try self.ast.appendExtraSlice(member_words.items))
        else
            .NONE;
        return self.ast.appendNodeWithCst(.{
            .tag = .struct_decl,
            .main_token = bf_tok,
            .lhs = PackedOperand.initNode(backing_ty),
            .rhs = rhs_op,
        }, item_cst);
    }

    /// Parses a `BitFieldTypeSpec` (`uN[WidthExpr]`, `iN[WidthExpr]`, `bool`, `uN`/`iN`, or nominal `Type`, `ADR-31C`).
    fn parseBitFieldTypeSpec(self: *Parser, has_error: *bool) anyerror!NodeIndex {
        if (self.peekKind() == .prim_type and self.peekKindNth(1) == .lbracket) {
            const sub_cst = try self.startCstNode(.bit_field_subwidth_type);
            var has_sub_err = false;
            const prim_tok = try self.consumeLeaf(.prim_type_node, .{});
            const prim_leaf_cst = CstNodeIndex.fromInt(@intCast(self.cst.countNodes() - 1));
            const host_ty_node = try self.ast.appendNodeWithCst(.{
                .tag = .prim_type,
                .main_token = prim_tok,
            }, prim_leaf_cst);
            const open_bracket = try self.consumeLeaf(.token_leaf, .{});
            const width_expr = try self.parseExpr(false);
            try self.expectClosingDelimiter(
                .rbracket,
                open_bracket,
                &has_sub_err,
                "expected `]` to close `Int[Width]` sub-width specifier",
            );
            if (has_sub_err) has_error.* = true;
            self.cst.finishNode(sub_cst, .{ .has_error = has_sub_err });
            return self.ast.appendNodeWithCst(.{
                .tag = .bit_field_subwidth_type,
                .main_token = prim_tok,
                .lhs = PackedOperand.initNode(host_ty_node),
                .rhs = PackedOperand.initNode(width_expr),
            }, sub_cst);
        }
        return self.parseTypeWithMode(.none);
    }

    /// Returns the bit width of a primitive integer lexeme (`8..128`), or `null` if not a sized `uN`/`iN` primitive.
    fn primitiveFixedIntBitWidthText(ty_lex: []const u8) ?[]const u8 {
        if (ty_lex.len < 2 or (ty_lex[0] != 'u' and ty_lex[0] != 'i')) return null;
        const suffix = ty_lex[1..];
        if (std.mem.eql(u8, suffix, "8") or
            std.mem.eql(u8, suffix, "16") or
            std.mem.eql(u8, suffix, "32") or
            std.mem.eql(u8, suffix, "64") or
            std.mem.eql(u8, suffix, "128"))
        {
            return suffix;
        }
        return null;
    }

    /// Parses `"{" { BitFieldMember } "}"` (`[attrs] [vis] ident: BitFieldTypeSpec` or `_: WidthExpr [= ValExpr]`, `ADR-31C`).
    fn parseBitFieldBody(
        self: *Parser,
        member_words: *std.ArrayList(u32),
        member_count: *u32,
        has_error: *bool,
    ) anyerror!void {
        const open_brace = try self.consumeLeaf(.token_leaf, .{});
        while (self.peekKind() != .rbrace and self.peekKind() != .eof) {
            const loop_start = self.cursor;
            const first_member_tok = self.peekTokenIndexNth(0);
            const member_cst = try self.startCstNode(.bit_field_member);
            var has_mem_err = false;

            const attrs_slice = try self.parseAttributesWithSlice(&has_mem_err);
            const saved_allow_mem = self.is_allowing_non_canonical_case;
            if (self.hasAllowNonCanonicalCaseAttr(member_cst)) {
                self.is_allowing_non_canonical_case = true;
            }
            defer self.is_allowing_non_canonical_case = saved_allow_mem;
            const mem_vis = try self.parseVisibilityWithLevel(&has_mem_err);

            if (self.isInlineMethodInTypeBody()) {
                try self.recoverInlineMethodInTypeDecl(
                    member_cst,
                    first_member_tok,
                    "bit_field",
                    has_error,
                );
                continue;
            }

            if (self.peekKind() == .underscore) {
                const us_tok = try self.consumeLeaf(.token_leaf, .{});
                if (attrs_slice.attr_len > 0 or mem_vis != .private) {
                    has_mem_err = true;
                    try self.emitUnexpectedToken(
                        first_member_tok,
                        "anonymous `_` padding in `bit_field` cannot carry attributes or visibility modifiers",
                        "remove attributes/visibility on `_` padding",
                    );
                }
                _ = try self.expectToken(
                    .colon,
                    &has_mem_err,
                    "expected `:` and bit width after `_` padding in `bit_field`",
                    "expected `:` here",
                );
                const saved_stmt_lhs = self.is_in_stmt_lhs;
                self.is_in_stmt_lhs = true;
                const width_node = blk_pad_w: {
                    defer self.is_in_stmt_lhs = saved_stmt_lhs;
                    break :blk_pad_w try self.parseExpr(false);
                };
                var pad_val_node: NodeIndex = .none;
                if (self.peekKind() == .eq) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    pad_val_node = try self.parseExpr(false);
                }
                try self.consumeMemberSeparator(&has_mem_err);
                try member_words.append(self.ast.allocator, us_tok.asInt());
                try member_words.append(self.ast.allocator, width_node.asInt());
                try member_words.append(self.ast.allocator, pad_val_node.asInt());
                member_count.* += 1;
            } else if (isIdentifierKind(self.peekKind())) {
                const mem_tok = try self.expectIdentifierWithCasing(
                    .ident,
                    .snake_case,
                    &has_mem_err,
                    "expected `snake_case` bit_field member name",
                );
                if (self.peekKind() == .colon) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                } else if (self.isUnambiguousMissingColonTypeStart(false)) {
                    has_mem_err = true;
                    try self.emitMissingColonBeforeType(mem_tok);
                } else {
                    _ = try self.expectToken(
                        .colon,
                        &has_mem_err,
                        "expected `:` after `bit_field` member name",
                        "expected `:` here",
                    );
                }
                const ty_start_tok = self.peekTokenIndexNth(0);
                var field_ty_node = try self.parseBitFieldTypeSpec(&has_mem_err);
                const ty_end_tok = if (self.cursor > 0) TokenIndex.fromInt(self.cursor - 1) else ty_start_tok;

                if (self.peekKind() == .pipe) {
                    has_mem_err = true;
                    const pipe_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                    const width_start_tok = self.peekTokenIndexNth(0);
                    const width_expr = try self.parseExpr(false);
                    const width_end_tok = if (self.cursor > 0) TokenIndex.fromInt(self.cursor - 1) else pipe_tok;

                    const ty_start_span = self.getTokenSpan(ty_start_tok);
                    const ty_end_span = self.getTokenSpan(ty_end_tok);
                    const width_start_span = self.getTokenSpan(width_start_tok);
                    const width_end_span = self.getTokenSpan(width_end_tok);
                    const full_span = Span.init(self.file_id, ty_start_span.start_byte, width_end_span.end_byte);
                    var opt_rep: ?[]const u8 = null;
                    if (self.diagnostic_sink) |sink| {
                        if (ty_start_span.start_byte <= ty_end_span.end_byte and
                            width_start_span.start_byte <= width_end_span.end_byte and
                            width_end_span.end_byte <= self.source.len and
                            !hasCommentMarkerInSlice(self.source, ty_start_span.start_byte, width_end_span.end_byte))
                        {
                            const ty_lex = std.mem.trim(
                                u8,
                                self.source[ty_start_span.start_byte..ty_end_span.end_byte],
                                " \t\r\n",
                            );
                            const width_lex = std.mem.trim(
                                u8,
                                self.source[width_start_span.start_byte..width_end_span.end_byte],
                                " \t\r\n",
                            );
                            if (ty_lex.len > 0 and width_lex.len > 0) {
                                if (std.mem.eql(u8, ty_lex, "bool") and std.mem.eql(u8, width_lex, "1")) {
                                    opt_rep = "bool";
                                } else if (primitiveFixedIntBitWidthText(ty_lex)) |host_w| {
                                    opt_rep = if (std.mem.eql(u8, host_w, width_lex))
                                        ty_lex
                                    else
                                        try std.fmt.allocPrint(sink.arena.asAllocator(), "{s}[{s}]", .{ ty_lex, width_lex });
                                } else {
                                    opt_rep = ty_lex;
                                }
                            }
                        }
                    }
                    try self.emitDiagnosticWithFix(
                        .e0257_retired_soa_syntax,
                        Span.init(self.file_id, self.getTokenSpan(pipe_tok).start_byte, width_end_span.end_byte),
                        "`| width` bit-field member suffix has been retired (`DR-31` `ADR-31C`); " ++
                            "write `Int[W]` for sub-byte/sub-word widths or omit `| width` for full-width types",
                        "retired `| width` suffix; write `T[W]` or auto-derived `T`",
                        full_span,
                        opt_rep,
                        "replace `T | W` with `DR-31` `bit_field` type specifier",
                    );
                    if (self.ast.getNode(field_ty_node).tag == .prim_type and
                        !std.mem.eql(u8, self.getTokenLexeme(ty_start_tok), "bool"))
                    {
                        field_ty_node = try self.ast.appendNodeWithCst(.{
                            .tag = .bit_field_subwidth_type,
                            .main_token = ty_start_tok,
                            .lhs = PackedOperand.initNode(field_ty_node),
                            .rhs = PackedOperand.initNode(width_expr),
                        }, member_cst);
                    }
                }
                try self.consumeMemberSeparator(&has_mem_err);
                try member_words.append(self.ast.allocator, mem_tok.asInt());
                try member_words.append(self.ast.allocator, field_ty_node.asInt());
                try member_words.append(self.ast.allocator, NodeIndex.none.asInt());
                member_count.* += 1;
            } else {
                has_mem_err = true;
                has_error.* = true;
                try self.emitUnexpectedToken(
                    self.peekTokenIndexNth(0),
                    "expected `bit_field` member or `_ : Width` padding declaration",
                    "unexpected token in `bit_field` body",
                );
                try self.skipToRecoveryAnchor(
                    STRUCT_FIELD_CONSUME_SET,
                    STRUCT_FIELD_STOP_SET,
                    false,
                );
            }

            if (has_mem_err) has_error.* = true;
            self.cst.finishNode(member_cst, .{ .has_error = has_mem_err });
            if (self.cursor == loop_start) {
                _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
            }
        }
        try self.expectClosingDelimiter(
            .rbrace,
            open_brace,
            has_error,
            "expected `}` to close `bit_field` body",
        );
    }

    /// Parses `EnumItem = "enum" TYPE_IDENT [ TypeParams ] [ ":" BitFieldTypeSpec ] "{" { EnumVariant } "}" ;` (`ADR-31C`).
    fn parseEnumItem(
        self: *Parser,
        item_cst: CstNodeIndex,
        has_error: *bool,
    ) anyerror!NodeIndex {
        self.cst.nodes.items(.kind)[item_cst.asInt()] = .enum_item;
        const enum_tok = try self.consumeLeaf(.enum_introducer, .{});
        _ = try self.expectIdentifierWithCasing(
            .type_ident,
            .pascal_case,
            has_error,
            "expected `PascalCase` enum name after `enum`",
        );

        if (self.peekKind() == .lbracket) {
            try self.parseTypeParams(has_error);
        }
        var backing_type_op: PackedOperand = .NONE;
        if (self.peekKind() == .colon) {
            _ = try self.consumeLeaf(.token_leaf, .{});
            backing_type_op = PackedOperand.initNode(try self.parseBitFieldTypeSpec(has_error));
        }
        if (self.peekKind() == .kw_where) {
            try self.parseWhereClause(has_error);
        }

        if (self.peekKind() == .lbrace) {
            const open_brace = try self.consumeLeaf(.token_leaf, .{});
            while (self.peekKind() != .rbrace and self.peekKind() != .eof) {
                const loop_start = self.cursor;
                const first_member_tok = self.peekTokenIndexNth(0);
                const var_cst = try self.startCstNode(.enum_variant);
                var has_var_err = false;

                try self.parseAttributes(&has_var_err);
                const saved_allow_var = self.is_allowing_non_canonical_case;
                if (self.hasAllowNonCanonicalCaseAttr(var_cst)) {
                    self.is_allowing_non_canonical_case = true;
                }
                defer self.is_allowing_non_canonical_case = saved_allow_var;
                if (self.isInlineMethodInTypeBody()) {
                    try self.recoverInlineMethodInTypeDecl(
                        var_cst,
                        first_member_tok,
                        "enum",
                        has_error,
                    );
                    continue;
                }
                if (isIdentifierKind(self.peekKind())) {
                    _ = try self.expectIdentifierWithCasing(
                        .type_ident,
                        .pascal_case,
                        &has_var_err,
                        "expected `PascalCase` enum variant name",
                    );
                    if (self.peekKind() == .lparen) {
                        const open_paren = try self.consumeLeaf(.token_leaf, .{});
                        while (self.peekKind() != .rparen and
                            self.peekKind() != .rbrace and
                            self.peekKind() != .eof)
                        {
                            const inner_start = self.cursor;
                            _ = try self.parseType();
                            if (self.peekKind() == .comma) {
                                _ = try self.consumeLeaf(.token_leaf, .{});
                            } else {
                                break;
                            }
                            if (self.cursor == inner_start) break;
                        }
                        try self.expectClosingDelimiter(
                            .rparen,
                            open_paren,
                            &has_var_err,
                            "expected `)` to close tuple variant payload",
                        );
                    } else if (self.peekKind() == .lbrace) {
                        var dummy_fields: std.ArrayList(u32) = .empty;
                        defer dummy_fields.deinit(self.ast.allocator);
                        try self.parseStructFieldsBlock(&dummy_fields, "enum", &has_var_err);
                    }

                    if (self.peekKind() == .eq) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                        _ = try self.parseExpr(true);
                    }
                    try self.consumeMemberSeparator(&has_var_err);
                } else {
                    has_var_err = true;
                    has_error.* = true;
                    try self.emitUnexpectedToken(
                        self.peekTokenIndexNth(0),
                        "expected enum variant declaration",
                        "unexpected token in `enum` body",
                    );
                    try self.skipToRecoveryAnchor(
                        ENUM_VARIANT_CONSUME_SET,
                        ENUM_VARIANT_STOP_SET,
                        false,
                    );
                }

                if (has_var_err) has_error.* = true;
                self.cst.finishNode(var_cst, .{ .has_error = has_var_err });
                if (self.cursor == loop_start) {
                    _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                }
            }
            try self.expectClosingDelimiter(
                .rbrace,
                open_brace,
                has_error,
                "expected `}` to close `enum` body",
            );
        } else {
            has_error.* = true;
            try self.emitUnexpectedToken(
                self.peekTokenIndexNth(0),
                "expected `{` to open `enum` variant list",
                "expected `{` here",
            );
        }

        self.cst.finishNode(item_cst, .{ .has_error = has_error.* });
        return self.ast.appendNodeWithCst(.{
            .tag = .enum_decl,
            .main_token = enum_tok,
            .lhs = backing_type_op,
        }, item_cst);
    }

    /// Parses `TraitItem = "trait" TYPE_IDENT [ TypeParams ] [ ":" ConstraintExpr ] [ WhereClause ] "{" { TraitMember } "}" ;`.
    fn parseTraitItem(
        self: *Parser,
        item_cst: CstNodeIndex,
        has_error: *bool,
    ) anyerror!NodeIndex {
        self.cst.nodes.items(.kind)[item_cst.asInt()] = .trait_item;
        const trait_tok = try self.consumeLeaf(.trait_introducer, .{});
        _ = try self.expectIdentifierWithCasing(
            .type_ident,
            .pascal_case,
            has_error,
            "expected `PascalCase` trait name after `trait`",
        );

        if (self.peekKind() == .lbracket) {
            try self.parseTypeParams(has_error);
        }
        if (self.peekKind() == .colon) {
            _ = try self.consumeLeaf(.token_leaf, .{});
            _ = try self.parseConstraintExpr(has_error);
        }
        if (self.peekKind() == .kw_where) {
            try self.parseWhereClause(has_error);
        }

        var member_indices: std.ArrayList(u32) = .empty;
        defer member_indices.deinit(self.ast.allocator);

        if (self.peekKind() == .lbrace) {
            self.item_depth += 1;
            defer self.item_depth -= 1;
            const open_brace = try self.consumeLeaf(.token_leaf, .{});
            while (self.peekKind() != .rbrace and self.peekKind() != .eof) {
                const loop_start = self.cursor;
                const mem_cst = try self.startCstNode(.trait_member);
                var has_mem_err = false;

                try self.parseAttributes(&has_mem_err);
                const saved_allow_mem = self.is_allowing_non_canonical_case;
                const saved_link_mem = self.has_link_name_exemption;
                if (self.hasAllowNonCanonicalCaseAttr(mem_cst)) {
                    self.is_allowing_non_canonical_case = true;
                }
                if (self.hasLinkNameAttr(mem_cst)) {
                    self.has_link_name_exemption = true;
                }
                defer {
                    self.is_allowing_non_canonical_case = saved_allow_mem;
                    self.has_link_name_exemption = saved_link_mem;
                }
                try self.parseVisibility(&has_mem_err);

                const member_node = switch (self.peekKind()) {
                    .kw_type => try self.parseTypeAliasItem(mem_cst, &has_mem_err),
                    .kw_const => try self.parseConstItem(mem_cst, &has_mem_err),
                    .kw_subscript => try self.parseSubscriptItem(mem_cst, &has_mem_err),
                    .kw_async, .kw_unsafe, .kw_extern, .kw_comptime, .kw_fn => blk: {
                        const fn_node = try self.parseFunctionItem(mem_cst, &has_mem_err);
                        self.cst.nodes.items(.kind)[mem_cst.asInt()] = .trait_member;
                        break :blk fn_node;
                    },
                    else => blk: {
                        has_mem_err = true;
                        const err_tok = self.peekTokenIndexNth(0);
                        try self.emitUnexpectedToken(
                            err_tok,
                            "expected `fn`, `subscript`, `type`, or `const` member declaration in `trait`",
                            "unexpected token in `trait` body",
                        );
                        try self.skipToRecoveryAnchor(ITEM_CONSUME_SET, MEMBER_STOP_SET, false);
                        self.cst.finishNode(mem_cst, .{ .has_error = true });
                        break :blk try self.ast.appendNodeWithCst(.{
                            .tag = .item_hole,
                            .main_token = err_tok,
                        }, mem_cst);
                    },
                };
                if (has_mem_err) has_error.* = true;
                try member_indices.append(self.ast.allocator, member_node.asInt());
                if (self.cursor == loop_start) {
                    _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                }
            }
            try self.expectClosingDelimiter(
                .rbrace,
                open_brace,
                has_error,
                "expected `}` to close `trait` body",
            );
        } else {
            has_error.* = true;
            try self.emitUnexpectedToken(
                self.peekTokenIndexNth(0),
                "expected `{` to open `trait` body",
                "expected `{` here",
            );
        }

        self.cst.finishNode(item_cst, .{ .has_error = has_error.* });
        var lhs_op: PackedOperand = .NONE;
        var rhs_op: PackedOperand = .NONE;
        if (member_indices.items.len > 0) {
            lhs_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(member_indices.items));
            rhs_op = .{ .tag = .extra, .payload = @intCast(member_indices.items.len) };
        }
        return self.ast.appendNodeWithCst(.{
            .tag = .trait_decl,
            .main_token = trait_tok,
            .lhs = lhs_op,
            .rhs = rhs_op,
        }, item_cst);
    }

    /// Parses `ImplItem = "impl" [ TypeParams ] [ Type "for" ] ImplTargetList [ WhereClause ] "{" { ImplMember } "}" ;` (`ADR-26B`).
    fn parseImplItem(
        self: *Parser,
        item_cst: CstNodeIndex,
        has_error: *bool,
    ) anyerror!NodeIndex {
        self.cst.nodes.items(.kind)[item_cst.asInt()] = .impl_item;
        const impl_tok = try self.consumeLeaf(.impl_introducer, .{});

        if (self.peekKind() == .lbracket) {
            try self.parseTypeParams(has_error);
        }

        var trait_node: NodeIndex = .none;
        var targets: std.ArrayList(u32) = .empty;
        defer targets.deinit(self.ast.allocator);

        try self.flushCarrierTokens();
        const first_ty_cst = CstNodeIndex.fromInt(@intCast(self.cst.countNodes()));
        const first_ty_ast = self.ast.countNodes();
        const first_ty = try self.parseTypeWithMode(.is_only);

        if (self.peekKind() == .kw_for) {
            trait_node = first_ty;
            _ = try self.consumeLeaf(.token_leaf, .{});
            try self.flushCarrierTokens();
            const target_cst_start = CstNodeIndex.fromInt(@intCast(self.cst.countNodes()));
            const target_ast_start = self.ast.countNodes();
            const target_first = try self.parseTypeWithMode(.is_only);
            try targets.append(self.ast.allocator, target_first.asInt());
            if (self.peekKind() == .pipe) {
                const first_pipe_tok = self.peekTokenIndexNth(0);
                _ = try self.precedeNode(target_cst_start, target_ast_start, .impl_target_list, first_pipe_tok);
                while (self.peekKind() == .pipe) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    const next_target = try self.parseTypeWithMode(.is_only);
                    try targets.append(self.ast.allocator, next_target.asInt());
                }
                self.cst.finishNode(target_cst_start, .{ .has_error = has_error.* });
            }
        } else {
            try targets.append(self.ast.allocator, first_ty.asInt());
            if (self.peekKind() == .pipe) {
                const first_pipe_tok = self.peekTokenIndexNth(0);
                _ = try self.precedeNode(first_ty_cst, first_ty_ast, .impl_target_list, first_pipe_tok);
                while (self.peekKind() == .pipe) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    const next_target = try self.parseTypeWithMode(.is_only);
                    try targets.append(self.ast.allocator, next_target.asInt());
                }
                self.cst.finishNode(first_ty_cst, .{ .has_error = has_error.* });
            }
        }

        if (self.peekKind() == .kw_where) {
            try self.parseWhereClause(has_error);
        }

        var member_indices: std.ArrayList(u32) = .empty;
        defer member_indices.deinit(self.ast.allocator);

        if (self.peekKind() == .lbrace) {
            self.item_depth += 1;
            defer self.item_depth -= 1;
            const open_brace = try self.consumeLeaf(.token_leaf, .{});
            while (self.peekKind() != .rbrace and self.peekKind() != .eof) {
                const loop_start = self.cursor;
                const mem_cst = try self.startCstNode(.impl_member);
                var has_mem_err = false;

                try self.parseAttributes(&has_mem_err);
                const saved_allow_mem = self.is_allowing_non_canonical_case;
                const saved_link_mem = self.has_link_name_exemption;
                if (self.hasAllowNonCanonicalCaseAttr(mem_cst)) {
                    self.is_allowing_non_canonical_case = true;
                }
                if (self.hasLinkNameAttr(mem_cst)) {
                    self.has_link_name_exemption = true;
                }
                defer {
                    self.is_allowing_non_canonical_case = saved_allow_mem;
                    self.has_link_name_exemption = saved_link_mem;
                }
                try self.parseVisibility(&has_mem_err);

                const member_node = switch (self.peekKind()) {
                    .kw_type => try self.parseTypeAliasItem(mem_cst, &has_mem_err),
                    .kw_const => try self.parseConstItem(mem_cst, &has_mem_err),
                    .kw_subscript => try self.parseSubscriptItem(mem_cst, &has_mem_err),
                    .kw_async, .kw_unsafe, .kw_extern, .kw_comptime, .kw_fn => blk: {
                        const fn_node = try self.parseFunctionItem(mem_cst, &has_mem_err);
                        self.cst.nodes.items(.kind)[mem_cst.asInt()] = .impl_member;
                        break :blk fn_node;
                    },
                    else => blk: {
                        has_mem_err = true;
                        const err_tok = self.peekTokenIndexNth(0);
                        try self.emitUnexpectedToken(
                            err_tok,
                            "expected `fn`, `subscript`, `type`, or `const` member declaration in `impl`",
                            "unexpected token in `impl` body",
                        );
                        try self.skipToRecoveryAnchor(ITEM_CONSUME_SET, MEMBER_STOP_SET, false);
                        self.cst.finishNode(mem_cst, .{ .has_error = true });
                        break :blk try self.ast.appendNodeWithCst(.{
                            .tag = .item_hole,
                            .main_token = err_tok,
                        }, mem_cst);
                    },
                };
                if (has_mem_err) has_error.* = true;
                try member_indices.append(self.ast.allocator, member_node.asInt());
                if (self.cursor == loop_start) {
                    _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                }
            }
            try self.expectClosingDelimiter(
                .rbrace,
                open_brace,
                has_error,
                "expected `}` to close `impl` body",
            );
        } else {
            has_error.* = true;
            try self.emitUnexpectedToken(
                self.peekTokenIndexNth(0),
                "expected `{` to open `impl` body",
                "expected `{` here",
            );
        }

        self.cst.finishNode(item_cst, .{ .has_error = has_error.* });
        if (trait_node.isNone() and targets.items.len == 1) {
            var rhs_op: PackedOperand = .NONE;
            if (member_indices.items.len > 0) {
                rhs_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(member_indices.items));
            }
            return self.ast.appendNodeWithCst(.{
                .tag = .impl_decl,
                .main_token = impl_tok,
                .lhs = PackedOperand.initNode(NodeIndex.fromInt(targets.items[0])),
                .rhs = rhs_op,
            }, item_cst);
        }

        var extra_words: std.ArrayList(u32) = .empty;
        defer extra_words.deinit(self.ast.allocator);
        try extra_words.ensureTotalCapacity(
            self.ast.allocator,
            syntax_arenas.IMPL_EXTRA_HEADER_WORDS + targets.items.len + member_indices.items.len,
        );
        extra_words.appendAssumeCapacity(trait_node.asInt());
        extra_words.appendAssumeCapacity(@intCast(targets.items.len));
        extra_words.appendSliceAssumeCapacity(targets.items);
        extra_words.appendSliceAssumeCapacity(member_indices.items);

        const extra_start = try self.ast.appendExtraSlice(extra_words.items);
        return self.ast.appendNodeWithCst(.{
            .tag = .impl_decl,
            .main_token = impl_tok,
            .lhs = PackedOperand.initExtra(extra_start),
            .rhs = .{ .tag = .extra, .payload = @intCast(extra_words.items.len) },
        }, item_cst);
    }

    /// Parses `ExternBlockItem = [unsafe] "extern" [STRING_LIT] "{" { ExternMember } "}" ;`.
    fn parseExternBlockItem(
        self: *Parser,
        item_cst: CstNodeIndex,
        outer_vis: ExternVisibility,
        is_unsafe_block: bool,
        outer_attrs: ParsedAttrSlice,
        has_error: *bool,
    ) anyerror!NodeIndex {
        self.cst.nodes.items(.kind)[item_cst.asInt()] = .extern_block_item;
        self.item_depth += 1;
        defer self.item_depth -= 1;
        const saved_extern_ctx = self.is_in_extern_context;
        self.is_in_extern_context = true;
        defer self.is_in_extern_context = saved_extern_ctx;
        const extern_tok = try self.consumeLeaf(.token_leaf, .{});
        const block_abi_tok: TokenIndex = if (self.peekKind() == .string_lit)
            try self.consumeLeaf(.token_leaf, .{})
        else
            .none;
        const open_brace = try self.consumeLeaf(.token_leaf, .{});

        var member_indices: std.ArrayList(u32) = .empty;
        defer member_indices.deinit(self.ast.allocator);

        while (self.peekKind() != .rbrace and self.peekKind() != .eof) {
            const loop_start = self.cursor;
            const mem_cst = try self.startCstNode(.placeholder);
            const member_node = blk_mem: {
                self.pushState(.item_dispatch, mem_cst) catch |err| switch (err) {
                    error.ParseDepthExceeded => {
                        has_error.* = true;
                        break :blk_mem try self.recoverDepthOverflow(
                            mem_cst,
                            EXTERN_MEMBER_STOP_SET,
                            .item_hole,
                        );
                    },
                    else => return err,
                };
                defer self.popStates(1);

                var has_mem_err = false;
                const mem_attrs = try self.parseAttributesWithSlice(&has_mem_err);
                const saved_allow_mem = self.is_allowing_non_canonical_case;
                if (self.hasAllowNonCanonicalCaseAttr(mem_cst)) {
                    self.is_allowing_non_canonical_case = true;
                }
                defer self.is_allowing_non_canonical_case = saved_allow_mem;
                const mem_vis = try self.parseVisibilityWithLevel(&has_mem_err);

                const parsed_mem = switch (self.peekKind()) {
                    .kw_const => try self.parseConstItem(mem_cst, &has_mem_err),
                    .kw_let, .kw_var => try self.parseExternStaticItem(
                        mem_cst,
                        block_abi_tok,
                        mem_vis,
                        is_unsafe_block,
                        mem_attrs,
                        &has_mem_err,
                    ),
                    .kw_fn, .kw_unsafe, .kw_extern, .kw_async, .kw_comptime => blk_fn_or_static: {
                        if (self.peekKind() == .kw_unsafe and
                            (self.peekKindNth(1) == .kw_let or
                                self.peekKindNth(1) == .kw_var or
                                (self.peekKindNth(1) == .ident and
                                    std.mem.eql(u8, self.peekLexemeNth(1), "static"))))
                        {
                            _ = try self.consumeLeaf(.token_leaf, .{});
                            break :blk_fn_or_static try self.parseExternStaticItem(
                                mem_cst,
                                block_abi_tok,
                                mem_vis,
                                true,
                                mem_attrs,
                                &has_mem_err,
                            );
                        }
                        break :blk_fn_or_static try self.parseFunctionItemWithExtern(
                            mem_cst,
                            extern_tok,
                            block_abi_tok,
                            true,
                            &has_mem_err,
                        );
                    },
                    .ident => blk_ident: {
                        if (std.mem.eql(u8, self.peekLexemeNth(0), "static")) {
                            break :blk_ident try self.parseExternStaticItem(
                                mem_cst,
                                block_abi_tok,
                                mem_vis,
                                is_unsafe_block,
                                mem_attrs,
                                &has_mem_err,
                            );
                        }
                        break :blk_ident try self.recoverInvalidExternMember(mem_cst, &has_mem_err);
                    },
                    else => try self.recoverInvalidExternMember(mem_cst, &has_mem_err),
                };
                if (has_mem_err) has_error.* = true;
                break :blk_mem parsed_mem;
            };

            try member_indices.append(self.ast.allocator, member_node.asInt());
            if (self.cursor == loop_start and self.peekKind() != .rbrace and self.peekKind() != .eof) {
                _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
            }
        }

        try self.expectClosingDelimiter(
            .rbrace,
            open_brace,
            has_error,
            "expected `}` to close `extern` block",
        );
        self.cst.finishNode(item_cst, .{ .has_error = has_error.* });

        var payload_words: std.ArrayList(u32) = .empty;
        defer payload_words.deinit(self.ast.allocator);
        try payload_words.ensureTotalCapacity(
            self.ast.allocator,
            syntax_arenas.EXTERN_BLOCK_HEADER_WORDS + member_indices.items.len,
        );
        payload_words.appendAssumeCapacity(block_abi_tok.asInt());
        payload_words.appendAssumeCapacity(@bitCast(ExternBlockFlags{
            .visibility = outer_vis,
            .is_unsafe = is_unsafe_block,
        }));
        payload_words.appendAssumeCapacity(outer_attrs.attr_start);
        payload_words.appendAssumeCapacity(outer_attrs.attr_len);
        payload_words.appendSliceAssumeCapacity(member_indices.items);

        const extra_start = try self.ast.appendExtraSlice(payload_words.items);
        return self.ast.appendNodeWithCst(.{
            .tag = .extern_block_decl,
            .main_token = extern_tok,
            .lhs = PackedOperand.initExtra(extra_start),
            .rhs = .{ .tag = .extra, .payload = @intCast(payload_words.items.len) },
        }, item_cst);
    }

    /// Emits `E0201`, synchronizes to `;`, `}`, or the next `extern` member, and returns an `.item_hole`.
    fn recoverInvalidExternMember(
        self: *Parser,
        mem_cst: CstNodeIndex,
        has_mem_err: *bool,
    ) anyerror!NodeIndex {
        has_mem_err.* = true;
        const err_tok = self.peekTokenIndexNth(0);
        try self.emitUnexpectedToken(
            err_tok,
            "expected `fn`, `let`, `var`, or `const` declaration inside `extern` block",
            "unexpected token in `extern` block",
        );
        var has_consumed_any = false;
        var nested_depth: u32 = 0;
        while (self.peekKind() != .eof) {
            const cur_kind = self.peekKind();
            if (nested_depth == 0) {
                if (cur_kind == .semi) {
                    _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                    break;
                }
                if (cur_kind == .rbrace) break;
                const is_contextual_static = cur_kind == .ident and
                    std.mem.eql(u8, self.peekLexemeNth(0), "static");
                if (has_consumed_any and
                    (EXTERN_MEMBER_STOP_SET.contains(cur_kind) or is_contextual_static))
                {
                    break;
                }
            }
            if (cur_kind == .lbrace or cur_kind == .lparen or cur_kind == .lbracket) {
                nested_depth += 1;
            } else if (cur_kind == .rbrace or cur_kind == .rparen or cur_kind == .rbracket) {
                if (nested_depth > 0) nested_depth -= 1;
            }
            _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
            has_consumed_any = true;
        }
        self.cst.nodes.items(.kind)[mem_cst.asInt()] = .invalid_parse_subtree;
        self.cst.finishNode(mem_cst, .{ .has_error = true });
        return self.ast.appendNodeWithCst(.{
            .tag = .item_hole,
            .main_token = err_tok,
        }, mem_cst);
    }

    /// Parses `ExternGlobalItem = [extern [STRING_LIT]] ("let" | "var") IDENT ":" Type ";" ;` (recovering retired `static`, `ADR-31D`).
    fn parseExternStaticItem(
        self: *Parser,
        item_cst: CstNodeIndex,
        inherited_abi_tok: TokenIndex,
        item_vis: ExternVisibility,
        is_unsafe_item: bool,
        item_attrs: ParsedAttrSlice,
        has_error: *bool,
    ) anyerror!NodeIndex {
        self.cst.nodes.items(.kind)[item_cst.asInt()] = .extern_static_item;
        const saved_extern_ctx = self.is_in_extern_context;
        self.is_in_extern_context = true;
        defer self.is_in_extern_context = saved_extern_ctx;
        var effective_abi_tok = inherited_abi_tok;
        if (self.peekKind() == .kw_extern) {
            _ = try self.consumeLeaf(.token_leaf, .{});
            if (self.peekKind() == .string_lit) {
                effective_abi_tok = try self.consumeLeaf(.token_leaf, .{});
            }
        }

        var is_mut = false;
        var intro_tok: TokenIndex = .none;
        if (self.peekKind() == .kw_let) {
            intro_tok = try self.consumeLeaf(.token_leaf, .{});
        } else if (self.peekKind() == .kw_var) {
            is_mut = true;
            intro_tok = try self.consumeLeaf(.token_leaf, .{});
        } else {
            has_error.* = true;
            intro_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            var end_tok = intro_tok;
            if (self.peekKind() == .kw_mut) {
                is_mut = true;
                end_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            }
            const retired_span = Span.init(
                self.file_id,
                self.getTokenSpan(intro_tok).start_byte,
                self.getTokenSpan(end_tok).end_byte,
            );
            try self.emitDiagnosticWithFix(
                .e0259_retired_subscript_or_extern_static,
                retired_span,
                if (is_mut)
                    "`static mut` in `extern` declarations has been retired (`DR-31` `ADR-31D`); write `var` instead"
                else
                    "`static` in `extern` declarations has been retired (`DR-31` `ADR-31D`); write `let` instead",
                if (is_mut) "retired `static mut`; write `var`" else "retired `static`; write `let`",
                retired_span,
                if (is_mut) "var" else "let",
                if (is_mut) "replace `static mut` with `var`" else "replace `static` with `let`",
            );
        }

        const name_tok = try self.expectExternSymbolIdentifier(
            has_error,
            "expected foreign symbol identifier in `extern` global declaration",
        );

        var has_type_colon = false;
        const type_node: NodeIndex = if (self.peekKind() == .colon) blk_ty: {
            has_type_colon = true;
            _ = try self.consumeLeaf(.token_leaf, .{});
            break :blk_ty try self.parseType();
        } else blk_hole: {
            has_error.* = true;
            const err_tok = self.peekTokenIndexNth(0);
            try self.emitUnexpectedToken(
                err_tok,
                "expected `:` and type annotation in `extern` `let`/`var` declaration",
                "expected `: Type` here",
            );
            const hole_cst = try self.startCstNode(.invalid_parse_subtree);
            self.cst.finishNode(hole_cst, .{ .has_error = true });
            break :blk_hole try self.ast.appendNodeWithCst(.{
                .tag = .type_hole,
                .main_token = err_tok,
            }, hole_cst);
        };

        var has_illegal_init = false;
        if (self.peekKind() == .eq) {
            has_illegal_init = true;
            has_error.* = true;
            const eq_tok = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
            if (has_type_colon) {
                try self.emitUnexpectedToken(
                    eq_tok,
                    "foreign `extern` `let`/`var` declaration cannot have an `=` initializer",
                    "unexpected `=` initializer in `extern` declaration",
                );
            }
            _ = try self.parseExpr(true);
        }

        if (self.peekKind() == .semi) {
            _ = try self.consumeLeaf(.token_leaf, .{});
        } else {
            has_error.* = true;
            try self.emitUnexpectedToken(
                self.peekTokenIndexNth(0),
                "expected `;` after `extern` `let`/`var` declaration",
                "expected `;` here",
            );
            try self.skipToRecoveryAnchor(ITEM_CONSUME_SET, EXTERN_MEMBER_STOP_SET, false);
        }

        if (!has_type_colon and has_illegal_init) {
            self.cst.nodes.items(.kind)[item_cst.asInt()] = .invalid_parse_subtree;
            self.cst.finishNode(item_cst, .{ .has_error = true });
            return self.ast.appendNodeWithCst(.{
                .tag = .item_hole,
                .main_token = intro_tok,
            }, item_cst);
        }

        self.cst.finishNode(item_cst, .{ .has_error = has_error.* });
        const extra_words = [syntax_arenas.EXTERN_STATIC_EXTRA_WORDS]u32{
            intro_tok.asInt(),
            effective_abi_tok.asInt(),
            @bitCast(ExternStaticFlags{
                .visibility = item_vis,
                .is_mut = is_mut,
                .has_extern = true,
                .is_unsafe = is_unsafe_item,
            }),
            item_attrs.attr_start,
            item_attrs.attr_len,
        };
        const extra_idx = try self.ast.appendExtraSlice(&extra_words);
        return self.ast.appendNodeWithCst(.{
            .tag = .extern_static_decl,
            .main_token = name_tok,
            .lhs = PackedOperand.initNode(type_node),
            .rhs = PackedOperand.initExtra(extra_idx),
        }, item_cst);
    }

    /// Parses `FunctionItem = [comptime] [async] [unsafe] [extern [STRING_LIT]] "fn" FnSignature (Block | "=" Expr ";" | ";")`.
    fn parseFunctionItem(
        self: *Parser,
        item_cst: CstNodeIndex,
        has_error: *bool,
    ) anyerror!NodeIndex {
        return self.parseFunctionItemWithExtern(item_cst, .none, .none, false, has_error);
    }

    /// Parses a `FunctionItem`, propagating enclosing `extern` block linkage and `W0201` foreign symbol exemptions.
    fn parseFunctionItemWithExtern(
        self: *Parser,
        item_cst: CstNodeIndex,
        enclosing_extern_tok: TokenIndex,
        enclosing_abi_tok: TokenIndex,
        is_in_extern_block: bool,
        has_error: *bool,
    ) anyerror!NodeIndex {
        self.cst.nodes.items(.kind)[item_cst.asInt()] = .fn_item;
        var has_explicit_extern = false;
        while (self.peekKind() == .kw_async or
            self.peekKind() == .kw_unsafe or
            self.peekKind() == .kw_extern or
            self.peekKind() == .kw_comptime)
        {
            const qual_kind = self.peekKind();
            _ = try self.consumeLeaf(.token_leaf, .{});
            if (qual_kind == .kw_extern) {
                has_explicit_extern = true;
                if (self.peekKind() == .string_lit) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                }
            }
        }

        if (is_in_extern_block and !has_explicit_extern and !enclosing_extern_tok.isNone()) {
            _ = try self.cst.appendLeafNode(
                .token_leaf,
                enclosing_extern_tok,
                .{ .is_missing_or_injected = true },
            );
            if (!enclosing_abi_tok.isNone()) {
                _ = try self.cst.appendLeafNode(
                    .token_leaf,
                    enclosing_abi_tok,
                    .{ .is_missing_or_injected = true },
                );
            }
        }

        const fn_tok = if (self.peekKind() == .kw_fn)
            try self.consumeLeaf(.fn_introducer, .{})
        else
            try self.expectToken(
                .kw_fn,
                has_error,
                "expected `fn` keyword in function declaration",
                "expected `fn` here",
            );

        const is_extern_fn = has_explicit_extern or is_in_extern_block;
        const saved_extern_ctx = self.is_in_extern_context;
        if (is_extern_fn) self.is_in_extern_context = true;
        defer self.is_in_extern_context = saved_extern_ctx;

        const saved_fmt_wrapper = self.is_in_fmt_hole_wrapper;
        defer self.is_in_fmt_hole_wrapper = saved_fmt_wrapper;

        const sig_cst = try self.startCstNode(.fn_sig);
        if (is_extern_fn) {
            _ = try self.expectExternSymbolIdentifier(
                has_error,
                "expected foreign function name",
            );
        } else if (self.hasPascalExemptFnAttr(item_cst) and self.peekKind() == .type_ident) {
            _ = try self.consumeLeaf(.token_leaf, .{});
        } else {
            const preview_fn_name = self.peekLexemeNth(0);
            if (std.mem.eql(u8, preview_fn_name, "__cx_interp__") or
                std.mem.eql(u8, preview_fn_name, "cx_fmt_hole"))
            {
                self.is_in_fmt_hole_wrapper = true;
            }
            _ = try self.expectIdentifierWithCasing(
                .ident,
                .snake_case,
                has_error,
                "expected `snake_case` function name",
            );
        }

        if (self.peekKind() == .lbracket) {
            try self.parseTypeParams(has_error);
        }

        if (self.peekKind() == .lparen) {
            try self.parseParamList(has_error);
        } else {
            has_error.* = true;
            try self.emitUnexpectedToken(
                self.peekTokenIndexNth(0),
                "expected `(` to start function parameter list",
                "expected `(` here",
            );
        }

        var ret_has_err = false;
        const prev_end_byte = self.prevNonCarrierTokenEndByte(self.getTokenSpan(fn_tok).end_byte);
        const parsed_ret = try self.parseReturnTypeClause(
            prev_end_byte,
            true,
            .is_only,
            true,
            &ret_has_err,
        );
        if (ret_has_err) has_error.* = true;
        const ret_type_op = parsed_ret.ret_op;

        if (self.peekKind() == .kw_where) {
            try self.parseWhereClause(has_error);
        }
        self.cst.finishNode(sig_cst, .{ .has_error = has_error.* });

        var body_op: PackedOperand = .NONE;
        if (is_in_extern_block) {
            if (self.peekKind() == .semi) {
                _ = try self.consumeLeaf(.token_leaf, .{});
            } else if (self.peekKind() == .lbrace) {
                has_error.* = true;
                try self.emitUnexpectedToken(
                    self.peekTokenIndexNth(0),
                    "foreign function declaration inside `extern` block cannot have a body; expected `;`",
                    "unexpected `{ … }` body on `extern` prototype",
                );
                _ = try self.parseBlock();
                if (self.peekKind() == .semi) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                }
            } else {
                has_error.* = true;
                try self.emitUnexpectedToken(
                    self.peekTokenIndexNth(0),
                    "expected `;` after foreign function signature inside `extern` block",
                    "expected `;` here",
                );
                try self.skipToRecoveryAnchor(ITEM_CONSUME_SET, EXTERN_MEMBER_STOP_SET, false);
            }
        } else if (self.peekKind() == .lbrace) {
            body_op = PackedOperand.initNode(try self.parseBlock());
        } else if (self.peekKind() == .fat_arrow) {
            if (self.peekKindNth(1) == .lbrace) {
                has_error.* = true;
                const arrow_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                const arrow_span = self.getTokenSpan(arrow_tok);
                var del_end = arrow_span.end_byte;
                if (@as(usize, del_end) < self.source.len and self.source[del_end] == ' ') {
                    del_end += 1;
                }
                try self.emitDiagnosticWithFix(
                    .e0242_arrow_fn_with_block,
                    arrow_span,
                    "cannot combine `=>` with a `{ … }` block in function declaration (`DR-26`); " ++
                        "write `fn … { … }` for blocks or `fn … => expr;` for single expressions",
                    "redundant `=>` before `{` block",
                    Span.init(self.file_id, arrow_span.start_byte, del_end),
                    "",
                    "remove `=>` before `{` block",
                );
                body_op = PackedOperand.initNode(try self.parseBlock());
                if (self.peekKind() == .semi) {
                    _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                }
            } else {
                const body_cst = try self.startCstNode(.fn_expr_body);
                _ = try self.consumeLeaf(.token_leaf, .{});
                const saved_cond_header = self.is_in_cond_header;
                self.is_in_cond_header = false;
                const body_expr = try self.parseExpr(true);
                self.is_in_cond_header = saved_cond_header;
                if (self.peekKind() == .semi) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                } else {
                    has_error.* = true;
                    try self.emitUnexpectedToken(
                        self.peekTokenIndexNth(0),
                        "expected `;` after `=>` function body expression",
                        "expected `;` here",
                    );
                    try self.skipToRecoveryAnchor(ITEM_CONSUME_SET, ITEM_STOP_SET, false);
                }
                self.cst.finishNode(body_cst, .{ .has_error = has_error.* });
                body_op = PackedOperand.initNode(body_expr);
            }
        } else if (self.peekKind() == .eq) {
            has_error.* = true;
            const body_cst = try self.startCstNode(.fn_expr_body);
            const eq_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            const eq_span = self.getTokenSpan(eq_tok);
            try self.emitDiagnosticWithFix(
                .e0241_retired_eq_fn_body,
                eq_span,
                "`= expr;` function body syntax has been retired (`DR-26`); write `=> expr;` instead",
                "retired `=` function body introducer; write `=>`",
                eq_span,
                "=>",
                "replace `=` with `=>`",
            );
            const saved_cond_header = self.is_in_cond_header;
            self.is_in_cond_header = false;
            const body_expr = try self.parseExpr(true);
            self.is_in_cond_header = saved_cond_header;
            if (self.peekKind() == .semi) {
                _ = try self.consumeLeaf(.token_leaf, .{});
            } else {
                try self.emitUnexpectedToken(
                    self.peekTokenIndexNth(0),
                    "expected `;` after function body expression",
                    "expected `;` here",
                );
                try self.skipToRecoveryAnchor(ITEM_CONSUME_SET, ITEM_STOP_SET, false);
            }
            self.cst.finishNode(body_cst, .{ .has_error = true });
            body_op = PackedOperand.initNode(body_expr);
        } else if (self.peekKind() == .semi) {
            _ = try self.consumeLeaf(.token_leaf, .{});
        } else {
            has_error.* = true;
            try self.emitUnexpectedToken(
                self.peekTokenIndexNth(0),
                "expected `{` function body, `=> expr;`, or `;` after function signature",
                "expected `{`, `=>`, or `;` here",
            );
        }

        self.cst.finishNode(item_cst, .{ .has_error = has_error.* });
        return self.ast.appendNodeWithCst(.{
            .tag = .fn_decl,
            .main_token = fn_tok,
            .lhs = ret_type_op,
            .rhs = body_op,
        }, item_cst);
    }

    /// Parses `SubscriptItem = [Vis] "subscript" [TypeParams] "(" [ParamList] ")" ":" Type [WhereClause] ("{" SubscriptArm+ "}" | ";")` (`DR-29`).
    fn parseSubscriptItem(
        self: *Parser,
        item_cst: CstNodeIndex,
        has_error: *bool,
    ) anyerror!NodeIndex {
        self.cst.nodes.items(.kind)[item_cst.asInt()] = .subscript_item;
        const subscript_tok = try self.consumeLeaf(.subscript_introducer, .{});

        const sig_cst = try self.startCstNode(.fn_sig);
        if (self.peekKind() == .lbracket) {
            try self.parseTypeParams(has_error);
        }

        if (self.peekKind() == .lparen) {
            try self.parseParamList(has_error);
        } else {
            has_error.* = true;
            try self.emitUnexpectedToken(
                self.peekTokenIndexNth(0),
                "expected `(` to start `subscript` parameter list",
                "expected `(` here",
            );
        }

        var ret_has_err = false;
        const prev_end_byte = self.prevNonCarrierTokenEndByte(self.getTokenSpan(subscript_tok).end_byte);
        const parsed_ret = try self.parseReturnTypeClause(
            prev_end_byte,
            true,
            .is_only,
            false,
            &ret_has_err,
        );
        if (ret_has_err) has_error.* = true;
        var ret_type_op = parsed_ret.ret_op;
        if (!parsed_ret.is_present) {
            has_error.* = true;
            try self.emitUnexpectedToken(
                self.peekTokenIndexNth(0),
                "expected `:` and element type in `subscript` declaration",
                "expected `: Type` here",
            );
            ret_type_op = .NONE;
        }

        if (self.peekKind() == .kw_where) {
            try self.parseWhereClause(has_error);
        }
        self.cst.finishNode(sig_cst, .{ .has_error = has_error.* });

        var rhs_op: PackedOperand = .NONE;
        if (self.peekKind() == .semi) {
            _ = try self.consumeLeaf(.token_leaf, .{});
        } else if (self.peekKind() == .lbrace) {
            const body_cst = try self.startCstNode(.block);
            const open_brace = try self.consumeLeaf(.token_leaf, .{});
            var arm_words: std.ArrayList(u32) = .empty;
            defer arm_words.deinit(self.ast.allocator);
            try arm_words.append(self.ast.allocator, 0);
            var arm_count: u32 = 0;

            while (self.peekKind() != .rbrace and self.peekKind() != .eof) {
                const loop_start = self.cursor;
                const arm_cst = try self.startCstNode(.subscript_arm);
                var has_arm_err = false;
                var arm_mode: u32 = 0;

                if (self.peekKind() == .amp) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    if (self.peekKind() == .kw_mut) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                        arm_mode = 1;
                    } else {
                        arm_mode = 0;
                    }
                } else if (self.peekKind() == .kw_let) {
                    has_arm_err = true;
                    has_error.* = true;
                    const let_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                    const let_span = self.getTokenSpan(let_tok);
                    arm_mode = 0;
                    try self.emitDiagnosticWithFix(
                        .e0259_retired_subscript_or_extern_static,
                        let_span,
                        "`let` subscript accessor arm has been retired (`DR-31` `ADR-31D`); write `&` instead",
                        "retired `let` subscript arm; write `&`",
                        if (self.peekKind() == .lbrace or self.peekKind() == .fat_arrow) let_span else null,
                        if (self.peekKind() == .lbrace or self.peekKind() == .fat_arrow) "&" else null,
                        "replace `let` with `&`",
                    );
                } else if (self.peekKind() == .ident and std.mem.eql(u8, self.peekLexemeNth(0), "inout")) {
                    has_arm_err = true;
                    has_error.* = true;
                    const inout_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                    const inout_span = self.getTokenSpan(inout_tok);
                    arm_mode = 1;
                    try self.emitDiagnosticWithFix(
                        .e0259_retired_subscript_or_extern_static,
                        inout_span,
                        "`inout` subscript accessor arm has been retired (`DR-31` `ADR-31D`); write `&mut` instead",
                        "retired `inout` subscript arm; write `&mut`",
                        if (self.peekKind() == .lbrace or self.peekKind() == .fat_arrow) inout_span else null,
                        if (self.peekKind() == .lbrace or self.peekKind() == .fat_arrow) "&mut" else null,
                        "replace `inout` with `&mut`",
                    );
                } else {
                    has_arm_err = true;
                    has_error.* = true;
                    try self.emitUnexpectedToken(
                        self.peekTokenIndexNth(0),
                        "expected `&` or `&mut` accessor arm inside `subscript` body",
                        "expected `& => …`, `&mut => …`, `& { … }`, or `&mut { … }` here",
                    );
                    if (self.peekKind() != .lbrace and
                        self.peekKind() != .fat_arrow and
                        self.peekKind() != .rbrace and
                        self.peekKind() != .eof)
                    {
                        _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                    }
                }

                if (self.peekKind() == .fat_arrow) {
                    const arrow_tok = try self.consumeLeaf(.token_leaf, .{});
                    const arm_expr = try self.parseExpr(true);
                    if (self.peekKind() == .comma) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                    }
                    const yield_node = try self.ast.appendNodeWithCst(.{
                        .tag = .yield_stmt,
                        .main_token = arrow_tok,
                        .lhs = PackedOperand.initNode(arm_expr),
                    }, arm_cst);
                    const stmt_extra = try self.ast.appendExtraSlice(&.{yield_node.asInt()});
                    const arm_blk = try self.ast.appendNodeWithCst(.{
                        .tag = .block,
                        .main_token = arrow_tok,
                        .lhs = PackedOperand.initExtra(stmt_extra),
                    }, arm_cst);
                    try arm_words.append(self.ast.allocator, arm_mode);
                    try arm_words.append(self.ast.allocator, arm_blk.asInt());
                    arm_count += 1;
                } else if (self.peekKind() == .lbrace) {
                    const arm_blk = try self.parseBlock();
                    if (self.peekKind() == .comma) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                    }
                    try arm_words.append(self.ast.allocator, arm_mode);
                    try arm_words.append(self.ast.allocator, arm_blk.asInt());
                    arm_count += 1;
                } else {
                    has_arm_err = true;
                    has_error.* = true;
                    try self.emitUnexpectedToken(
                        self.peekTokenIndexNth(0),
                        "expected `=> expr` or `{ … }` block after `subscript` accessor arm introducer",
                        "expected `=>` or `{` here",
                    );
                    try self.skipToRecoveryAnchor(BLOCK_STMT_CONSUME_SET, BLOCK_STMT_STOP_SET, false);
                }

                self.cst.finishNode(arm_cst, .{ .has_error = has_arm_err });
                if (self.cursor == loop_start) {
                    _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                }
            }

            if (arm_count == 0) {
                has_error.* = true;
                try self.emitUnexpectedToken(
                    self.peekTokenIndexNth(0),
                    "`subscript` body must declare at least one `&` or `&mut` accessor arm",
                    "empty `subscript` body",
                );
            }
            arm_words.items[0] = arm_count;

            try self.expectClosingDelimiter(
                .rbrace,
                open_brace,
                has_error,
                "expected `}` to close `subscript` body",
            );
            self.cst.finishNode(body_cst, .{ .has_error = has_error.* });
            rhs_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(arm_words.items));
        } else {
            has_error.* = true;
            try self.emitUnexpectedToken(
                self.peekTokenIndexNth(0),
                "expected `{` accessor body or `;` after `subscript` signature",
                "expected `{` or `;` here",
            );
        }

        self.cst.finishNode(item_cst, .{ .has_error = has_error.* });
        return self.ast.appendNodeWithCst(.{
            .tag = .subscript_decl,
            .main_token = subscript_tok,
            .lhs = ret_type_op,
            .rhs = rhs_op,
        }, item_cst);
    }

    /// Parses `TestItem = [ "async" ] "test" STRING_LIT [ "(" FnParam { "," FnParam } [ "," ] ")" ] [ ":" Type ] Block` (`SE-16`, `DR-29`).
    fn parseTestItem(
        self: *Parser,
        item_cst: CstNodeIndex,
        has_error: *bool,
    ) anyerror!NodeIndex {
        self.cst.nodes.items(.kind)[item_cst.asInt()] = .test_item;
        if (self.peekKind() == .kw_async) {
            _ = try self.consumeLeaf(.token_leaf, .{});
        }
        _ = try self.consumeLeaf(.test_introducer, .{});
        const name_str_tok = try self.expectToken(
            .string_lit,
            has_error,
            "expected string literal test name after `test`",
            "expected test name string literal here",
        );

        if (self.peekKind() == .lparen) {
            try self.parseParamList(has_error);
        }

        var ret_has_err = false;
        const prev_end_byte = self.prevNonCarrierTokenEndByte(self.getTokenSpan(name_str_tok).end_byte);
        const parsed_ret = try self.parseReturnTypeClause(
            prev_end_byte,
            true,
            .is_only,
            true,
            &ret_has_err,
        );
        if (ret_has_err) has_error.* = true;
        const ret_type_op = parsed_ret.ret_op;

        const body_op: PackedOperand = if (self.options.is_including_tests)
            PackedOperand.initNode(try self.parseBlock())
        else blk_skip: {
            try self.skipTestOrBenchBlockCst(has_error);
            break :blk_skip .NONE;
        };
        self.cst.finishNode(item_cst, .{ .has_error = has_error.* });
        return self.ast.appendNodeWithCst(.{
            .tag = .test_decl,
            .main_token = name_str_tok,
            .lhs = ret_type_op,
            .rhs = body_op,
        }, item_cst);
    }

    /// Parses `BenchItem = "bench" STRING_LIT "(" FnParam ")" [ ":" Type ] Block` (`SE-16`, `DR-29`).
    fn parseBenchItem(
        self: *Parser,
        item_cst: CstNodeIndex,
        has_error: *bool,
    ) anyerror!NodeIndex {
        self.cst.nodes.items(.kind)[item_cst.asInt()] = .bench_item;
        if (self.peekKind() == .kw_async) {
            _ = try self.consumeLeaf(.token_leaf, .{});
        }
        _ = try self.consumeLeaf(.bench_introducer, .{});
        const name_str_tok = try self.expectToken(
            .string_lit,
            has_error,
            "expected string literal benchmark name after `bench`",
            "expected benchmark name string literal here",
        );

        if (self.peekKind() == .lparen) {
            try self.parseParamList(has_error);
        } else {
            has_error.* = true;
            try self.emitUnexpectedToken(
                self.peekTokenIndexNth(0),
                "expected `(` and `&mut Bencher` parameter after `bench` name",
                "expected `(b: &mut Bencher)` here",
            );
        }

        var bench_ret_err = false;
        const prev_end_byte = self.prevNonCarrierTokenEndByte(self.getTokenSpan(name_str_tok).end_byte);
        const parsed_ret = try self.parseReturnTypeClause(
            prev_end_byte,
            true,
            .is_only,
            true,
            &bench_ret_err,
        );
        if (bench_ret_err) has_error.* = true;
        const ret_type_op = parsed_ret.ret_op;

        const body_op: PackedOperand = if (self.options.is_including_tests)
            PackedOperand.initNode(try self.parseBlock())
        else blk_skip: {
            try self.skipTestOrBenchBlockCst(has_error);
            break :blk_skip .NONE;
        };
        self.cst.finishNode(item_cst, .{ .has_error = has_error.* });
        return self.ast.appendNodeWithCst(.{
            .tag = .bench_decl,
            .main_token = name_str_tok,
            .lhs = ret_type_op,
            .rhs = body_op,
        }, item_cst);
    }

    /// Releases scratch `@allow(non_canonical_case)` casing-exemption sets at the end of a parse pass.
    fn clearAllowedNonCanonicalNames(self: *Parser) void {
        self.is_in_full_parse = false;
        self.allowed_non_canonical_types.deinit(self.ast.allocator);
        self.allowed_non_canonical_types = .empty;
        self.allowed_non_canonical_members.deinit(self.ast.allocator);
        self.allowed_non_canonical_members = .empty;
    }

    /// Returns `true` if `tok` begins a `W0201`, `non-canonical-case`, or legacy `non_canonical_case` selector.
    fn isNonCanonicalCaseSelectorAt(self: *const Parser, tok: TokenIndex) bool {
        const lex = self.getTokenLexeme(tok);
        if (std.mem.eql(u8, lex, "W0201") or std.mem.eql(u8, lex, "non_canonical_case")) {
            return true;
        }
        if (std.mem.eql(u8, lex, "non")) {
            const start_off: usize = self.token_buffer.getToken(tok).byte_offset;
            const slug_text = "non-canonical-case";
            if (start_off + slug_text.len <= self.source.len and
                std.mem.eql(u8, self.source[start_off .. start_off + slug_text.len], slug_text))
            {
                if (start_off + slug_text.len == self.source.len) return true;
                const trailing_ch = self.source[start_off + slug_text.len];
                return !std.ascii.isAlphanumeric(trailing_ch) and trailing_ch != '_' and trailing_ch != '-';
            }
        }
        return false;
    }

    /// Pre-scans `@allow` / `@expect` `non-canonical-case` (`W0201`) declarations for forward-ref and incremental parity.
    fn precollectAllowedNonCanonicalNames(self: *Parser) !void {
        const kind_slice = self.token_buffer.tokens.items(.kind);
        const total = kind_slice.len;
        var scan_pos: usize = 0;
        while (std.mem.indexOfScalarPos(TokenKind, kind_slice, scan_pos, .at)) |at_idx| {
            scan_pos = at_idx + 1;
            const name_idx = self.skipCarrierRawIndex(at_idx + 1);
            if (name_idx >= total) break;
            const name_lex = self.getTokenLexeme(TokenIndex.fromInt(@intCast(name_idx)));
            if (!std.mem.eql(u8, name_lex, "allow") and !std.mem.eql(u8, name_lex, "expect")) continue;

            var cur_idx = self.skipCarrierRawIndex(name_idx + 1);
            if (cur_idx >= total or kind_slice[cur_idx] != .lparen) continue;
            cur_idx = self.skipCarrierRawIndex(cur_idx + 1);

            var paren_depth: u32 = 1;
            var has_non_canonical = false;
            while (cur_idx < total and paren_depth > 0) {
                const cur_kind = kind_slice[cur_idx];
                if (cur_kind == .eof) break;
                if (cur_kind == .lparen) {
                    paren_depth += 1;
                } else if (cur_kind == .rparen) {
                    paren_depth -= 1;
                } else if (isIdentifierKind(cur_kind) and
                    self.isNonCanonicalCaseSelectorAt(TokenIndex.fromInt(@intCast(cur_idx))))
                {
                    has_non_canonical = true;
                }
                cur_idx = self.skipCarrierRawIndex(cur_idx + 1);
            }
            if (!has_non_canonical or paren_depth != 0) continue;

            // Skip any stacked attributes, visibility `pub(…)`, and item/function qualifiers:
            while (cur_idx < total) {
                const cur_kind = kind_slice[cur_idx];
                if (cur_kind == .at) {
                    const next_attr = self.skipCarrierRawIndex(cur_idx + 1);
                    if (next_attr >= total) break;
                    cur_idx = self.skipCarrierRawIndex(next_attr + 1);
                    if (cur_idx < total and kind_slice[cur_idx] == .lparen) {
                        var sub_depth: u32 = 1;
                        cur_idx = self.skipCarrierRawIndex(cur_idx + 1);
                        while (cur_idx < total and sub_depth > 0) {
                            if (kind_slice[cur_idx] == .eof) break;
                            if (kind_slice[cur_idx] == .lparen) {
                                sub_depth += 1;
                            } else if (kind_slice[cur_idx] == .rparen) {
                                sub_depth -= 1;
                            }
                            cur_idx = self.skipCarrierRawIndex(cur_idx + 1);
                        }
                    }
                    continue;
                }
                if (cur_kind == .kw_pub) {
                    cur_idx = self.skipCarrierRawIndex(cur_idx + 1);
                    if (cur_idx < total and kind_slice[cur_idx] == .lparen) {
                        var vis_depth: u32 = 1;
                        cur_idx = self.skipCarrierRawIndex(cur_idx + 1);
                        while (cur_idx < total and vis_depth > 0) {
                            if (kind_slice[cur_idx] == .eof) break;
                            if (kind_slice[cur_idx] == .lparen) {
                                vis_depth += 1;
                            } else if (kind_slice[cur_idx] == .rparen) {
                                vis_depth -= 1;
                            }
                            cur_idx = self.skipCarrierRawIndex(cur_idx + 1);
                        }
                    }
                    continue;
                }
                if (cur_kind == .kw_async or
                    cur_kind == .kw_unsafe or
                    cur_kind == .kw_comptime or
                    cur_kind == .kw_var or
                    cur_kind == .kw_let)
                {
                    cur_idx = self.skipCarrierRawIndex(cur_idx + 1);
                    continue;
                }
                if (cur_kind == .kw_extern) {
                    cur_idx = self.skipCarrierRawIndex(cur_idx + 1);
                    if (cur_idx < total and kind_slice[cur_idx] == .string_lit) {
                        cur_idx = self.skipCarrierRawIndex(cur_idx + 1);
                    }
                    continue;
                }
                break;
            }
            if (cur_idx >= total) continue;

            const decl_kind = kind_slice[cur_idx];
            if (decl_kind == .kw_type or
                decl_kind == .kw_struct or
                decl_kind == .kw_union or
                decl_kind == .kw_bit_field or
                decl_kind == .kw_enum or
                decl_kind == .kw_trait)
            {
                const ident_idx = self.skipCarrierRawIndex(cur_idx + 1);
                if (ident_idx < total and isIdentifierKind(kind_slice[ident_idx])) {
                    const ty_lex = self.getTokenLexeme(TokenIndex.fromInt(@intCast(ident_idx)));
                    if (ty_lex.len > 0) {
                        try self.allowed_non_canonical_types.put(self.ast.allocator, ty_lex, {});
                    }
                    if (decl_kind == .kw_struct or decl_kind == .kw_union or decl_kind == .kw_bit_field) {
                        var body_scan = self.skipCarrierRawIndex(ident_idx + 1);
                        while (body_scan < total and
                            kind_slice[body_scan] != .lbrace and
                            kind_slice[body_scan] != .semi and
                            kind_slice[body_scan] != .eof)
                        {
                            body_scan = self.skipCarrierRawIndex(body_scan + 1);
                        }
                        if (body_scan < total and kind_slice[body_scan] == .lbrace) {
                            var brace_depth: u32 = 1;
                            body_scan = self.skipCarrierRawIndex(body_scan + 1);
                            while (body_scan < total and brace_depth > 0) {
                                const bk = kind_slice[body_scan];
                                if (bk == .eof) break;
                                if (bk == .lbrace) {
                                    brace_depth += 1;
                                } else if (bk == .rbrace) {
                                    brace_depth -= 1;
                                } else if (brace_depth == 1 and isIdentifierKind(bk)) {
                                    const after_fld = self.skipCarrierRawIndex(body_scan + 1);
                                    if (after_fld < total and kind_slice[after_fld] == .colon) {
                                        const fld_lex = self.getTokenLexeme(TokenIndex.fromInt(@intCast(body_scan)));
                                        if (fld_lex.len > 0) {
                                            try self.allowed_non_canonical_members.put(self.ast.allocator, fld_lex, {});
                                        }
                                    }
                                }
                                body_scan = self.skipCarrierRawIndex(body_scan + 1);
                            }
                        }
                    }
                }
            } else if (decl_kind == .kw_fn or decl_kind == .kw_const) {
                const ident_idx = self.skipCarrierRawIndex(cur_idx + 1);
                if (ident_idx < total and isIdentifierKind(kind_slice[ident_idx])) {
                    const mem_lex = self.getTokenLexeme(TokenIndex.fromInt(@intCast(ident_idx)));
                    if (mem_lex.len > 0) {
                        try self.allowed_non_canonical_members.put(self.ast.allocator, mem_lex, {});
                    }
                }
            } else if (isIdentifierKind(decl_kind)) {
                const mem_lex = self.getTokenLexeme(TokenIndex.fromInt(@intCast(cur_idx)));
                if (mem_lex.len > 0) {
                    try self.allowed_non_canonical_members.put(self.ast.allocator, mem_lex, {});
                }
            }
        }
    }

    /// Returns `true` if `item_cst` carries a leading `@allow(… non_canonical_case …)` attribute (`DR-10`).
    fn hasAllowNonCanonicalCaseAttr(self: *const Parser, item_cst: CstNodeIndex) bool {
        if (item_cst.isNone()) return false;
        const total = self.cst.countNodes();
        var cursor: usize = item_cst.asInt() + 1;
        while (cursor < total) {
            const child = self.cst.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
            if (child.kind == .attribute) {
                const attr_end = @min(cursor + @max(@as(usize, child.subtree_size), 1), total);
                var is_allow_attr = false;
                var has_seen_attr_name = false;
                var tok_cur = cursor + 1;
                while (tok_cur < attr_end) : (tok_cur += 1) {
                    const leaf = self.cst.getNode(CstNodeIndex.fromInt(@intCast(tok_cur)));
                    if (leaf.subtree_size <= 1 and !leaf.token.isNone() and
                        leaf.token.asInt() < self.token_buffer.countTokens())
                    {
                        const tok_rec = self.token_buffer.getToken(leaf.token);
                        if (tok_rec.kind == .at) continue;
                        const lex = self.getTokenLexeme(leaf.token);
                        if (!has_seen_attr_name) {
                            has_seen_attr_name = true;
                            if (!std.mem.eql(u8, lex, "allow") and !std.mem.eql(u8, lex, "expect")) break;
                            is_allow_attr = true;
                        } else if (is_allow_attr and isIdentifierKind(tok_rec.kind) and
                            self.isNonCanonicalCaseSelectorAt(leaf.token))
                        {
                            return true;
                        }
                    }
                }
                cursor = attr_end;
                continue;
            }
            cursor += @max(@as(usize, child.subtree_size), 1);
        }
        return false;
    }

    /// Returns `true` if `item_cst` carries a leading `@link_name(…)` or `@link(… name: …)` attribute (`W0201` exempt).
    fn hasLinkNameAttr(self: *const Parser, item_cst: CstNodeIndex) bool {
        if (item_cst.isNone()) return false;
        const total = self.cst.countNodes();
        var cursor: usize = item_cst.asInt() + 1;
        while (cursor < total) {
            const child = self.cst.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
            if (child.kind == .attribute) {
                const attr_end = @min(cursor + @max(@as(usize, child.subtree_size), 1), total);
                var has_seen_attr_name = false;
                var is_link_attr = false;
                var tok_cur = cursor + 1;
                while (tok_cur < attr_end) : (tok_cur += 1) {
                    const leaf = self.cst.getNode(CstNodeIndex.fromInt(@intCast(tok_cur)));
                    if (leaf.subtree_size <= 1 and !leaf.token.isNone() and
                        leaf.token.asInt() < self.token_buffer.countTokens())
                    {
                        const tok_rec = self.token_buffer.getToken(leaf.token);
                        if (tok_rec.kind == .at) continue;
                        const lex = self.getTokenLexeme(leaf.token);
                        if (!has_seen_attr_name) {
                            has_seen_attr_name = true;
                            if (std.mem.eql(u8, lex, "link_name")) return true;
                            if (std.mem.eql(u8, lex, "link")) {
                                is_link_attr = true;
                                continue;
                            }
                            break;
                        }
                        if (is_link_attr and isIdentifierKind(tok_rec.kind) and std.mem.eql(u8, lex, "name")) {
                            return true;
                        }
                    }
                }
                cursor = attr_end;
                continue;
            }
            cursor += @max(@as(usize, child.subtree_size), 1);
        }
        return false;
    }

    /// Returns `true` if `item_cst` carries a leading `@constructor` or `@builder_item` attribute (`SE-22`).
    fn hasPascalExemptFnAttr(self: *const Parser, item_cst: CstNodeIndex) bool {
        if (item_cst.isNone()) return false;
        const total = self.cst.countNodes();
        var cursor: usize = item_cst.asInt() + 1;
        while (cursor < total) {
            const child = self.cst.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
            if (child.kind == .attribute) {
                const attr_end = @min(cursor + @max(@as(usize, child.subtree_size), 1), total);
                var tok_cur = cursor + 1;
                while (tok_cur < attr_end) : (tok_cur += 1) {
                    const leaf = self.cst.getNode(CstNodeIndex.fromInt(@intCast(tok_cur)));
                    if (leaf.subtree_size <= 1 and !leaf.token.isNone() and
                        leaf.token.asInt() < self.token_buffer.countTokens())
                    {
                        const tok_rec = self.token_buffer.getToken(leaf.token);
                        if (tok_rec.kind == .at) continue;
                        const start_b: usize = tok_rec.byte_offset;
                        const end_b: usize = @min(start_b + @as(usize, tok_rec.byte_len), self.source.len);
                        const lex = self.source[start_b..end_b];
                        if (std.mem.eql(u8, lex, "constructor") or std.mem.eql(u8, lex, "builder_item")) {
                            return true;
                        }
                        break;
                    }
                }
                cursor = attr_end;
                continue;
            }
            cursor += @max(@as(usize, child.subtree_size), 1);
        }
        return false;
    }

    /// Consumes a balanced `{ … }` block strictly into `LosslessCstArena` with zero body `AstNode` work (`SE-16`).
    fn skipTestOrBenchBlockCst(self: *Parser, has_error: *bool) anyerror!void {
        const blk_cst = try self.startCstNode(.block);
        if (self.peekKind() != .lbrace) {
            has_error.* = true;
            try self.emitUnexpectedToken(
                self.peekTokenIndexNth(0),
                "expected `{` to start block body",
                "expected `{` here",
            );
            self.cst.finishNode(blk_cst, .{ .has_error = true });
            return;
        }
        const open_brace = try self.consumeLeaf(.token_leaf, .{});
        var brace_depth: u32 = 1;
        while (brace_depth > 0 and self.peekKind() != .eof) {
            const cur_kind = self.peekKind();
            if (cur_kind == .lbrace) {
                brace_depth += 1;
                _ = try self.consumeLeaf(.token_leaf, .{});
            } else if (cur_kind == .rbrace) {
                brace_depth -= 1;
                if (brace_depth == 0) {
                    try self.expectClosingDelimiter(.rbrace, open_brace, has_error, "expected `}` to close block");
                    break;
                }
                _ = try self.consumeLeaf(.token_leaf, .{});
            } else {
                _ = try self.consumeLeaf(.token_leaf, .{});
            }
        }
        if (brace_depth > 0) {
            try self.expectClosingDelimiter(.rbrace, open_brace, has_error, "expected `}` to close block");
        }
        self.cst.finishNode(blk_cst, .{ .has_error = has_error.* });
    }

    /// Parses `ParamList` with `/` positional-only and `*` keyword-only zone separators and `...` variadics (`ADR-22B`, `SE-11`).
    fn parseParamList(self: *Parser, has_error: *bool) anyerror!void {
        const list_cst = try self.startCstNode(.param_list);
        self.pushState(.fn_sig_after_params, list_cst) catch |err| switch (err) {
            error.ParseDepthExceeded => {
                _ = try self.recoverDepthOverflow(list_cst, PARAM_STOP_SET, .type_hole);
                has_error.* = true;
                return;
            },
            else => return err,
        };
        defer self.popStates(1);

        const open_paren = try self.consumeLeaf(.token_leaf, .{});
        var has_seen_slash = false;
        var has_seen_star = false;
        var has_seen_variadic = false;
        var non_self_before_slash: u32 = 0;
        var params_after_star: u32 = 0;
        var last_star_span: Span = self.getTokenSpan(open_paren);

        while (self.peekKind() != .rparen and
            self.peekKind() != .lbrace and
            self.peekKind() != .rbrace and
            self.peekKind() != .semi and
            self.peekKind() != .eof)
        {
            const loop_start = self.cursor;

            // [1] Parameter zone separators `/` (positional-only) and `*` (keyword-only) (`SE-11`):
            if (self.peekKind() == .slash or
                (self.peekKind() == .star and
                    (self.peekKindNth(1) == .comma or
                        self.peekKindNth(1) == .rparen or
                        self.peekKindNth(1) == .slash or
                        self.peekKindNth(1) == .star)))
            {
                const sep_cst = try self.startCstNode(.param_zone_sep);
                const is_slash = self.peekKind() == .slash;
                const sep_tok = try self.consumeLeaf(.token_leaf, .{});
                const sep_span = self.getTokenSpan(sep_tok);
                var has_sep_err = false;

                if (is_slash) {
                    if (has_seen_slash) {
                        has_sep_err = true;
                        try self.emitDiagnosticWithFix(
                            .e0228_invalid_param_zone_separator,
                            sep_span,
                            "duplicate `/` positional-only parameter zone separator",
                            "duplicate `/` separator here",
                            null,
                            null,
                            null,
                        );
                    } else if (has_seen_star) {
                        has_sep_err = true;
                        try self.emitDiagnosticWithFix(
                            .e0228_invalid_param_zone_separator,
                            sep_span,
                            "`/` positional-only parameter separator must appear before `*` keyword-only separator",
                            "`/` cannot appear after `*`",
                            null,
                            null,
                            null,
                        );
                    } else if (non_self_before_slash == 0) {
                        has_sep_err = true;
                        try self.emitDiagnosticWithFix(
                            .e0228_invalid_param_zone_separator,
                            sep_span,
                            "`/` positional-only separator requires at least one preceding non-receiver parameter",
                            "empty positional-only parameter zone before `/`",
                            null,
                            null,
                            null,
                        );
                    }
                    has_seen_slash = true;
                } else {
                    if (has_seen_star) {
                        has_sep_err = true;
                        try self.emitDiagnosticWithFix(
                            .e0228_invalid_param_zone_separator,
                            sep_span,
                            "duplicate `*` keyword-only parameter zone separator",
                            "duplicate `*` separator here",
                            null,
                            null,
                            null,
                        );
                    }
                    has_seen_star = true;
                    last_star_span = sep_span;
                }

                if (has_sep_err) has_error.* = true;
                self.cst.finishNode(sep_cst, .{ .has_error = has_sep_err });
                if (self.peekKind() == .comma) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                } else if (self.peekKind() != .rparen and !has_sep_err) {
                    break;
                }
                continue;
            }

            // [2] Trailing C variadic parameter `...` (`ADR-22F`):
            if (self.peekKind() == .dotdotdot) {
                const var_cst = try self.startCstNode(.variadic_param);
                const dots_tok = try self.consumeLeaf(.token_leaf, .{});
                var has_var_err = false;
                if (has_seen_variadic) {
                    has_var_err = true;
                    try self.emitUnexpectedToken(
                        dots_tok,
                        "duplicate `...` variadic parameter in parameter list",
                        "duplicate `...` here",
                    );
                }
                has_seen_variadic = true;
                if (self.peekKind() == .comma and self.peekKindNth(1) != .rparen) {
                    has_var_err = true;
                    try self.emitUnexpectedToken(
                        dots_tok,
                        "`...` variadic parameter must be the final parameter in the parameter list",
                        "`...` must appear last",
                    );
                }
                if (has_var_err) has_error.* = true;
                self.cst.finishNode(var_cst, .{ .has_error = has_var_err });
                if (self.peekKind() == .comma) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                } else if (self.peekKind() != .rparen and !has_var_err) {
                    break;
                }
                continue;
            }

            // [3] Receiver `SelfParam` or regular `FnParam`:
            const param_cst = try self.startCstNode(.fn_param);
            var has_param_err = false;

            try self.parseAttributes(&has_param_err);
            const saved_allow_param = self.is_allowing_non_canonical_case;
            if (self.hasAllowNonCanonicalCaseAttr(param_cst)) {
                self.is_allowing_non_canonical_case = true;
            }
            defer self.is_allowing_non_canonical_case = saved_allow_param;

            var has_leading_var = false;
            if (self.peekKind() == .kw_var) {
                has_leading_var = true;
                _ = try self.consumeLeaf(.token_leaf, .{});
            }

            if (self.peekKind() == .kw_comptime) {
                _ = try self.consumeLeaf(.token_leaf, .{});
                if (!has_leading_var and self.peekKind() == .kw_var) {
                    has_leading_var = true;
                    _ = try self.consumeLeaf(.token_leaf, .{});
                }
            }

            // Check for `SelfParam` (`&self`, `&mut self`, `[var] [own] self`, `self: Type`, or retired `mut`/`ref`/`inout`/`sink`/`&inout self`):
            const peek0_retired_mode = if (self.peekKind() == .ident)
                RETIRED_PARAM_MODE_MAP.get(self.peekLexemeNth(0))
            else
                null;
            const is_amp_self = self.peekKind() == .amp;
            const is_own_self = self.peekKind() == .kw_own and self.peekKindNth(1) == .kw_self_val;
            const is_mut_self = self.peekKind() == .kw_mut and self.peekKindNth(1) == .kw_self_val;
            const is_ref_self = peek0_retired_mode == .ref and
                (self.peekKindNth(1) == .kw_self_val or
                    (self.peekKindNth(1) == .kw_mut and self.peekKindNth(2) == .kw_self_val));
            const is_inout_or_sink_self = (peek0_retired_mode == .inout or peek0_retired_mode == .sink) and
                self.peekKindNth(1) == .kw_self_val;

            if (is_amp_self or is_own_self or is_mut_self or is_ref_self or
                is_inout_or_sink_self or self.peekKind() == .kw_self_val)
            {
                if (is_amp_self) {
                    const amp_tok = try self.consumeLeaf(.token_leaf, .{});
                    if (self.peekKind() == .kw_mut) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                    } else if (self.peekKind() == .ident and
                        std.mem.eql(u8, self.peekLexemeNth(0), "inout") and
                        self.peekKindNth(1) == .kw_self_val)
                    {
                        has_param_err = true;
                        const inout_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                        const fix_span = Span.init(
                            self.file_id,
                            self.getTokenSpan(amp_tok).start_byte,
                            self.getTokenSpan(inout_tok).end_byte,
                        );
                        try self.emitDiagnosticWithFix(
                            .e0221_retired_mutability_or_param_mode,
                            fix_span,
                            "`&inout self` receiver syntax has been retired; use `&mut self` instead",
                            "retired `&inout`; write `&mut`",
                            fix_span,
                            "&mut",
                            "replace `&inout` with `&mut`",
                        );
                    }
                } else if (is_own_self) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                } else if (is_mut_self) {
                    has_param_err = true;
                    const mut_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                    const self_tok = try self.consumeLeaf(.token_leaf, .{});
                    const fix_span = Span.init(
                        self.file_id,
                        self.getTokenSpan(mut_tok).start_byte,
                        self.getTokenSpan(self_tok).end_byte,
                    );
                    try self.emitDiagnosticWithFix(
                        .e0221_retired_mutability_or_param_mode,
                        fix_span,
                        "`mut self` receiver syntax has been retired; use `&mut self` for mutable borrow or `var self` for mutable value copy",
                        "retired `mut self`; write `&mut self`",
                        fix_span,
                        "&mut self",
                        "replace `mut self` with `&mut self`",
                    );
                    if (self.peekKind() == .colon) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                        try self.consumeRetiredPostColonParamMode(&has_param_err);
                        _ = try self.parseType();
                    }
                    self.cst.finishNode(param_cst, .{ .has_error = true });
                    has_error.* = true;
                    if (self.peekKind() == .comma) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                    } else if (self.peekKind() != .rparen) {
                        break;
                    }
                    continue;
                } else if (is_ref_self) {
                    has_param_err = true;
                    const ref_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                    var is_ref_mut = false;
                    if (self.peekKind() == .kw_mut) {
                        is_ref_mut = true;
                        _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                    }
                    const self_tok = try self.consumeLeaf(.token_leaf, .{});
                    const fix_span = Span.init(
                        self.file_id,
                        self.getTokenSpan(ref_tok).start_byte,
                        self.getTokenSpan(self_tok).end_byte,
                    );
                    try self.emitDiagnosticWithFix(
                        .e0221_retired_mutability_or_param_mode,
                        fix_span,
                        "`ref self` receiver syntax has been retired; use `&self` or `&mut self` instead",
                        "retired `ref` receiver; use `&`",
                        fix_span,
                        if (is_ref_mut) "&mut self" else "&self",
                        if (is_ref_mut) "replace `ref mut self` with `&mut self`" else "replace `ref self` with `&self`",
                    );
                    if (self.peekKind() == .colon) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                        try self.consumeRetiredPostColonParamMode(&has_param_err);
                        _ = try self.parseType();
                    }
                    self.cst.finishNode(param_cst, .{ .has_error = true });
                    has_error.* = true;
                    if (self.peekKind() == .comma) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                    } else if (self.peekKind() != .rparen) {
                        break;
                    }
                    continue;
                } else if (is_inout_or_sink_self) {
                    has_param_err = true;
                    const is_inout_kw = peek0_retired_mode == .inout;
                    const mode_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                    const self_tok = try self.consumeLeaf(.token_leaf, .{});
                    const fix_span = Span.init(
                        self.file_id,
                        self.getTokenSpan(mode_tok).start_byte,
                        self.getTokenSpan(self_tok).end_byte,
                    );
                    try self.emitDiagnosticWithFix(
                        .e0221_retired_mutability_or_param_mode,
                        fix_span,
                        if (is_inout_kw)
                            "`inout self` receiver syntax has been retired; use `&mut self` instead"
                        else
                            "`sink self` receiver syntax has been retired; use `own self` instead",
                        if (is_inout_kw) "retired `inout` receiver; use `&mut`" else "retired `sink` receiver; use `own`",
                        fix_span,
                        if (is_inout_kw) "&mut self" else "own self",
                        if (is_inout_kw) "replace `inout self` with `&mut self`" else "replace `sink self` with `own self`",
                    );
                    if (self.peekKind() == .colon) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                        try self.consumeRetiredPostColonParamMode(&has_param_err);
                        _ = try self.parseType();
                    }
                    self.cst.finishNode(param_cst, .{ .has_error = true });
                    has_error.* = true;
                    if (self.peekKind() == .comma) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                    } else if (self.peekKind() != .rparen) {
                        break;
                    }
                    continue;
                }

                _ = try self.expectToken(
                    .kw_self_val,
                    &has_param_err,
                    "expected `self` in receiver parameter",
                    "expected `self` here",
                );
                if (self.peekKind() == .colon) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    try self.consumeRetiredPostColonParamMode(&has_param_err);
                    _ = try self.parseType();
                }
            } else {
                // Handle retired leading parameter modifiers (`mut`/`own`/`ref`/`inout`/`set`/`out`/`sink x: T`) -> `E0221`:
                var opt_retired_own_tok: ?TokenIndex = null;
                var opt_retired_ref_tok: ?TokenIndex = null;
                var opt_retired_mode_kind: ?RetiredParamModeKind = null;
                var is_retired_ref_mut = false;

                if (self.peekKind() == .kw_mut) {
                    has_param_err = true;
                    const mut_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                    const mut_span = self.getTokenSpan(mut_tok);
                    try self.emitDiagnosticWithFix(
                        .e0221_retired_mutability_or_param_mode,
                        mut_span,
                        "`mut` parameter binding modifier has been retired; use `var` for local rebinding or `&mut T` for mutable reference",
                        "retired `mut` before parameter name; write `var`",
                        mut_span,
                        "var",
                        "replace `mut` with `var`",
                    );
                } else if (self.peekKind() == .kw_own) {
                    has_param_err = true;
                    opt_retired_own_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                    if (self.peekKind() == .kw_mut) {
                        has_leading_var = true;
                        _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                    }
                } else if (peek0_retired_mode) |retired_kind| {
                    const is_leading_retired_mode = switch (retired_kind) {
                        .ref => self.peekKindNth(1) == .kw_mut or
                            isIdentifierKind(self.peekKindNth(1)) or
                            self.peekKindNth(1) == .underscore,
                        .inout, .out, .set, .sink => (isIdentifierKind(self.peekKindNth(1)) or
                            self.peekKindNth(1) == .underscore) and
                            self.peekKindNth(2) == .colon,
                        .yielded => false,
                    };
                    if (is_leading_retired_mode) {
                        has_param_err = true;
                        opt_retired_mode_kind = retired_kind;
                        opt_retired_ref_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                        if (retired_kind == .ref and self.peekKind() == .kw_mut) {
                            is_retired_ref_mut = true;
                            _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                        }
                    }
                }

                if (isIdentifierKind(self.peekKind()) or self.peekKind() == .underscore) {
                    const is_wildcard_param = (self.peekKind() == .underscore);
                    const name_tok = if (is_wildcard_param)
                        try self.consumeLeaf(.token_leaf, .{})
                    else
                        try self.expectIdentifierWithCasing(
                            .ident,
                            .snake_case,
                            &has_param_err,
                            "expected `snake_case` parameter name",
                        );
                    if (!is_wildcard_param and !has_param_err) {
                        try self.checkSingleCharBinding(name_tok, 1);
                    }
                    if (self.peekKind() == .colon) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                    } else if (self.isUnambiguousMissingColonTypeStart(false)) {
                        has_param_err = true;
                        try self.emitMissingColonBeforeType(name_tok);
                    } else {
                        _ = try self.expectToken(
                            .colon,
                            &has_param_err,
                            "expected `:` and parameter type after parameter name",
                            "expected `:` here",
                        );
                    }
                    try self.consumeRetiredPostColonParamMode(&has_param_err);
                    const ty_start_tok = self.peekTokenIndexNth(0);
                    _ = try self.parseType();
                    const ty_end_tok = if (self.cursor > 0)
                        TokenIndex.fromInt(self.cursor - 1)
                    else
                        ty_start_tok;

                    if (opt_retired_own_tok) |own_tok| {
                        const own_span = self.getTokenSpan(own_tok);
                        const ty_end_span = self.getTokenSpan(ty_end_tok);
                        const full_span = Span.init(self.file_id, own_span.start_byte, ty_end_span.end_byte);
                        var opt_rep: ?[]const u8 = null;
                        if (self.diagnostic_sink) |sink| {
                            const name_lex = self.getTokenLexeme(name_tok);
                            const ty_start_span = self.getTokenSpan(ty_start_tok);
                            if (ty_start_span.start_byte <= ty_end_span.end_byte and ty_end_span.end_byte <= self.source.len) {
                                const ty_lex = std.mem.trim(
                                    u8,
                                    self.source[ty_start_span.start_byte..ty_end_span.end_byte],
                                    " \t\r\n",
                                );
                                if (name_lex.len > 0 and ty_lex.len > 0) {
                                    opt_rep = if (has_leading_var)
                                        try std.fmt.allocPrint(sink.arena.asAllocator(), "var {s}: own {s}", .{ name_lex, ty_lex })
                                    else
                                        try std.fmt.allocPrint(sink.arena.asAllocator(), "{s}: own {s}", .{ name_lex, ty_lex });
                                }
                            }
                        }
                        try self.emitDiagnosticWithFix(
                            .e0221_retired_mutability_or_param_mode,
                            full_span,
                            "`own x: T` parameter syntax has been retired; place `own` on the type as `x: own T` (`[var] x: own T` if rebound)",
                            "retired leading `own`; write `x: own T`",
                            full_span,
                            opt_rep,
                            "move `own` to the parameter type",
                        );
                    } else if (opt_retired_ref_tok) |ref_tok| {
                        const ref_span = self.getTokenSpan(ref_tok);
                        const ty_end_span = self.getTokenSpan(ty_end_tok);
                        const full_span = Span.init(self.file_id, ref_span.start_byte, ty_end_span.end_byte);
                        var opt_rep: ?[]const u8 = null;
                        if (self.diagnostic_sink) |sink| {
                            const name_lex = self.getTokenLexeme(name_tok);
                            const ty_start_span = self.getTokenSpan(ty_start_tok);
                            if (ty_start_span.start_byte <= ty_end_span.end_byte and ty_end_span.end_byte <= self.source.len) {
                                const ty_lex = std.mem.trim(
                                    u8,
                                    self.source[ty_start_span.start_byte..ty_end_span.end_byte],
                                    " \t\r\n",
                                );
                                if (name_lex.len > 0 and ty_lex.len > 0) {
                                    const sink_alloc = sink.arena.asAllocator();
                                    opt_rep = switch (opt_retired_mode_kind orelse .ref) {
                                        .inout, .yielded => try std.fmt.allocPrint(
                                            sink_alloc,
                                            "{s}: &mut {s}",
                                            .{ name_lex, ty_lex },
                                        ),
                                        .out, .set => try std.fmt.allocPrint(
                                            sink_alloc,
                                            "{s}: &out {s}",
                                            .{ name_lex, ty_lex },
                                        ),
                                        .sink => if (has_leading_var)
                                            try std.fmt.allocPrint(
                                                sink_alloc,
                                                "var {s}: own {s}",
                                                .{ name_lex, ty_lex },
                                            )
                                        else
                                            try std.fmt.allocPrint(
                                                sink_alloc,
                                                "{s}: own {s}",
                                                .{ name_lex, ty_lex },
                                            ),
                                        .ref => if (is_retired_ref_mut)
                                            try std.fmt.allocPrint(
                                                sink_alloc,
                                                "{s}: &mut {s}",
                                                .{ name_lex, ty_lex },
                                            )
                                        else
                                            try std.fmt.allocPrint(
                                                sink_alloc,
                                                "{s}: &{s}",
                                                .{ name_lex, ty_lex },
                                            ),
                                    };
                                }
                            }
                        }
                        try self.emitDiagnosticWithFix(
                            .e0221_retired_mutability_or_param_mode,
                            full_span,
                            "leading parameter mode modifier has been retired; place `&`, `&mut`, `&out`, or `own` on the parameter type",
                            "retired leading parameter mode modifier",
                            full_span,
                            opt_rep,
                            "move parameter mode onto the parameter type",
                        );
                    }

                    if (!has_seen_slash) non_self_before_slash += 1;
                    if (has_seen_star) params_after_star += 1;

                    if (self.peekKind() == .eq) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                        const saved_cond_header = self.is_in_cond_header;
                        self.is_in_cond_header = false;
                        _ = try self.parseExpr(true);
                        self.is_in_cond_header = saved_cond_header;
                    }
                } else {
                    has_param_err = true;
                    has_error.* = true;
                    try self.emitUnexpectedToken(
                        self.peekTokenIndexNth(0),
                        "expected parameter declaration in parameter list",
                        "unexpected token in parameter list",
                    );
                    try self.skipToRecoveryAnchor(PARAM_CONSUME_SET, PARAM_STOP_SET, false);
                }
            }

            if (has_param_err) has_error.* = true;
            self.cst.finishNode(param_cst, .{ .has_error = has_param_err });

            if (self.peekKind() == .comma) {
                _ = try self.consumeLeaf(.token_leaf, .{});
            } else if (self.peekKind() != .rparen and !has_param_err) {
                break;
            }
            if (self.cursor == loop_start) {
                _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
            }
        }

        if (has_seen_star and params_after_star == 0) {
            has_error.* = true;
            try self.emitDiagnosticWithFix(
                .e0228_invalid_param_zone_separator,
                last_star_span,
                "`*` keyword-only parameter separator must be followed by at least one keyword-only parameter",
                "empty keyword-only parameter zone after `*`",
                null,
                null,
                null,
            );
        }

        try self.expectClosingDelimiter(
            .rparen,
            open_paren,
            has_error,
            "expected `)` to close parameter list",
        );
        self.cst.finishNode(list_cst, .{ .has_error = has_error.* });
    }

    /// Diagnoses and recovers from retired post-`:` parameter modes (`inout`, `sink`, `set`, `let`, `yielded`).
    fn consumeRetiredPostColonParamMode(self: *Parser, has_param_err: *bool) !void {
        if (self.peekKind() == .kw_let) {
            has_param_err.* = true;
            const let_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            const next_span = self.getTokenSpan(self.peekTokenIndexNth(0));
            const let_span = self.getTokenSpan(let_tok);
            const fix_span = Span.init(self.file_id, let_span.start_byte, @max(let_span.end_byte, next_span.start_byte));
            try self.emitDiagnosticWithFix(
                .e0221_retired_mutability_or_param_mode,
                let_span,
                "explicit `let` parameter convention keyword has been retired; bare `x: T` is immutable by default",
                "retired `let` parameter mode",
                fix_span,
                "",
                "remove retired `let` mode keyword",
            );
            return;
        }
        if (self.peekKind() != .ident) return;
        const next_kind = self.peekKindNth(1);
        if (next_kind == .dot or next_kind == .comma or next_kind == .rparen or next_kind == .eq) return;
        if (!TYPE_STARTER_SET.contains(next_kind)) return;

        var opt_replacement: ?[]const u8 = null;
        var opt_msg: ?[]const u8 = null;
        if (RETIRED_PARAM_MODE_MAP.get(self.peekLexemeNth(0))) |retired_kind| {
            switch (retired_kind) {
                .inout => {
                    opt_replacement = "&mut ";
                    opt_msg = "`inout` parameter mode has been retired; write `&mut T` instead";
                },
                .sink => {
                    opt_replacement = "own ";
                    opt_msg = "`sink` parameter mode has been retired; write `own T` instead";
                },
                .set => {
                    opt_replacement = "&out ";
                    opt_msg = "`set` parameter mode has been retired; write `&out T` instead";
                },
                .yielded => {
                    opt_replacement = "&mut ";
                    opt_msg = "`yielded` parameter mode has been retired; write `&mut T` instead";
                },
                .out, .ref => {},
            }
        }

        if (opt_replacement) |rep_text| {
            has_param_err.* = true;
            const mode_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            const mode_span = self.getTokenSpan(mode_tok);
            const next_span = self.getTokenSpan(self.peekTokenIndexNth(0));
            const fix_span = Span.init(
                self.file_id,
                mode_span.start_byte,
                @max(mode_span.end_byte, next_span.start_byte),
            );
            try self.emitDiagnosticWithFix(
                .e0221_retired_mutability_or_param_mode,
                mode_span,
                opt_msg.?,
                "retired parameter convention keyword",
                fix_span,
                rep_text,
                "replace retired parameter mode with canonical `DR-22` type",
            );
        }
    }

    /// Parses `TypeParams = "[" TypeParam { "," TypeParam } [ "," ] "]" ;`.
    fn parseTypeParams(self: *Parser, has_error: *bool) anyerror!void {
        const params_cst = try self.startCstNode(.type_params);
        self.pushState(.type_parse, params_cst) catch |err| switch (err) {
            error.ParseDepthExceeded => {
                _ = try self.recoverDepthOverflow(params_cst, TYPE_ARG_STOP_SET, .type_hole);
                has_error.* = true;
                return;
            },
            else => return err,
        };
        defer self.popStates(1);

        const open_bracket = try self.consumeLeaf(.token_leaf, .{});
        while (self.peekKind() != .rbracket and
            self.peekKind() != .lbrace and
            self.peekKind() != .semi and
            self.peekKind() != .eof)
        {
            const loop_start = self.cursor;
            const param_cst = try self.startCstNode(.type_param);
            var has_param_err = false;

            if (self.peekKind() == .kw_const) {
                _ = try self.consumeLeaf(.token_leaf, .{});
                if (self.peekKind() == .const_ident or self.peekKind() == .type_ident) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                } else {
                    _ = try self.expectIdentifierWithCasing(
                        .const_ident,
                        .screaming_snake_case,
                        &has_param_err,
                        "expected `SCREAMING_SNAKE_CASE` const generic identifier",
                    );
                }
                _ = try self.expectToken(
                    .colon,
                    &has_param_err,
                    "expected `:` and type after `const` generic parameter",
                    "expected `:` here",
                );
                _ = try self.parseType();
                if (self.peekKind() == .eq) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    _ = try self.parseExpr(false);
                }
            } else if (self.peekKind() == .kw_self_type or
                (isIdentifierKind(self.peekKind()) and self.peekKindNth(1) == .dot))
            {
                const subj_cst = try self.startCstNode(.named_type);
                const base_tok = if (self.peekKind() == .kw_self_type)
                    try self.consumeLeaf(.token_leaf, .{})
                else
                    try self.expectIdentifierRefWithCasing(
                        .type_ident,
                        .pascal_case,
                        &has_param_err,
                        "expected `PascalCase` type parameter name before `.`",
                    );
                var assoc_tok: TokenIndex = .none;
                while (self.peekKind() == .dot) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    assoc_tok = try self.expectIdentifierRefWithCasing(
                        .type_ident,
                        .pascal_case,
                        &has_param_err,
                        "expected `PascalCase` associated type name after `.`",
                    );
                }
                self.cst.finishNode(subj_cst, .{ .has_error = has_param_err });
                const subj_node = try self.ast.appendNodeWithCst(.{
                    .tag = .named_type,
                    .main_token = base_tok,
                    .lhs = if (!assoc_tok.isNone()) PackedOperand.initToken(assoc_tok) else .NONE,
                }, subj_cst);
                const colon_tok = try self.expectToken(
                    .colon,
                    &has_param_err,
                    "expected `:` and constraint bound after inline receiver or associated-type predicate",
                    "expected `:` here",
                );
                const bound_node = try self.parseConstraintExpr(&has_param_err);
                if (has_param_err) has_error.* = true;
                self.cst.finishNode(param_cst, .{ .has_error = has_param_err });
                _ = try self.ast.appendNodeWithCst(.{
                    .tag = .assoc_type_arg,
                    .main_token = colon_tok,
                    .lhs = PackedOperand.initNode(subj_node),
                    .rhs = PackedOperand.initNode(bound_node),
                }, param_cst);
                if (self.peekKind() == .comma) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                } else {
                    break;
                }
                if (self.cursor == loop_start) break;
                continue;
            } else if (isIdentifierKind(self.peekKind())) {
                _ = try self.expectIdentifierWithCasing(
                    .type_ident,
                    .pascal_case,
                    &has_param_err,
                    "expected `PascalCase` type parameter name",
                );
                if (self.peekKind() == .colon) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    _ = try self.parseConstraintExpr(&has_param_err);
                }
                if (self.peekKind() == .eq) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    _ = try self.parseType();
                }
            } else {
                has_param_err = true;
                has_error.* = true;
                try self.emitUnexpectedToken(
                    self.peekTokenIndexNth(0),
                    "expected generic type or `const` parameter inside `[ … ]`",
                    "unexpected token in generic parameters",
                );
                try self.skipToRecoveryAnchor(PARAM_CONSUME_SET, TYPE_ARG_STOP_SET, false);
            }

            if (has_param_err) has_error.* = true;
            self.cst.finishNode(param_cst, .{ .has_error = has_param_err });

            if (self.peekKind() == .comma) {
                _ = try self.consumeLeaf(.token_leaf, .{});
            } else {
                break;
            }
            if (self.cursor == loop_start) break;
        }
        try self.expectClosingDelimiter(
            .rbracket,
            open_bracket,
            has_error,
            "expected `]` to close generic parameter list",
        );
        self.cst.finishNode(params_cst, .{ .has_error = has_error.* });
    }

    /// Parses `IntersectBound = Type { "&" Type }` (recovering retired `+` bounds with `E0256`, `DR-31` `ADR-31B`).
    fn parseIntersectBound(
        self: *Parser,
        mode: TypeRefinementMode,
        has_error: *bool,
    ) anyerror!NodeIndex {
        try self.flushCarrierTokens();
        const cst_start = CstNodeIndex.fromInt(@intCast(self.cst.countNodes()));
        const ast_start = self.ast.countNodes();

        const first_ty = try self.parseTypeWithMode(mode);
        if (self.peekKind() != .amp and self.peekKind() != .plus) return first_ty;

        const first_sep_tok = self.peekTokenIndexNth(0);
        _ = try self.precedeNode(cst_start, ast_start, .intersect_bound_type, first_sep_tok);

        var members: std.ArrayList(u32) = .empty;
        defer members.deinit(self.ast.allocator);
        try members.append(self.ast.allocator, first_ty.asInt());
        var has_bound_err = false;

        while (self.peekKind() == .amp or self.peekKind() == .plus) {
            if (self.peekKind() == .plus) {
                has_bound_err = true;
                has_error.* = true;
                const plus_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                const plus_span = self.getTokenSpan(plus_tok);
                try self.emitDiagnosticWithFix(
                    .e0256_retired_bound_or_where_syntax,
                    plus_span,
                    "`+` trait intersection bound syntax has been retired (`DR-31` `ADR-31B`); write `&` instead",
                    "retired `+` bound separator; write `&`",
                    plus_span,
                    "&",
                    "replace `+` with `&`",
                );
            } else {
                _ = try self.consumeLeaf(.token_leaf, .{});
            }
            try members.append(self.ast.allocator, (try self.parseTypeWithMode(mode)).asInt());
        }
        self.cst.finishNode(cst_start, .{ .has_error = has_bound_err });

        const extra_start = try self.ast.appendExtraSlice(members.items);
        return self.ast.appendNodeWithCst(.{
            .tag = .intersect_bound_type,
            .main_token = first_sep_tok,
            .lhs = PackedOperand.initExtra(extra_start),
            .rhs = .{ .tag = .extra, .payload = @intCast(members.items.len) },
        }, cst_start);
    }

    /// Parses `ConstraintExpr = IntersectBound { "|" IntersectBound }` (`DR-31` `ADR-31B`).
    fn parseConstraintExpr(self: *Parser, has_error: *bool) anyerror!NodeIndex {
        try self.flushCarrierTokens();
        const cst_start = CstNodeIndex.fromInt(@intCast(self.cst.countNodes()));
        const ast_start = self.ast.countNodes();

        const first_bound = try self.parseIntersectBound(.is_only, has_error);
        if (self.peekKind() != .pipe) return first_bound;

        const first_pipe_tok = self.peekTokenIndexNth(0);
        _ = try self.precedeNode(cst_start, ast_start, .union_bound_type, first_pipe_tok);

        var members: std.ArrayList(u32) = .empty;
        defer members.deinit(self.ast.allocator);
        try members.append(self.ast.allocator, first_bound.asInt());

        while (self.peekKind() == .pipe) {
            _ = try self.consumeLeaf(.token_leaf, .{});
            try members.append(self.ast.allocator, (try self.parseIntersectBound(.is_only, has_error)).asInt());
        }
        self.cst.finishNode(cst_start, .{ .has_error = has_error.* });

        const extra_start = try self.ast.appendExtraSlice(members.items);
        return self.ast.appendNodeWithCst(.{
            .tag = .union_bound_type,
            .main_token = first_pipe_tok,
            .lhs = PackedOperand.initExtra(extra_start),
            .rhs = .{ .tag = .extra, .payload = @intCast(members.items.len) },
        }, cst_start);
    }

    /// Consumes a retired declaration-header `where` clause and emits `E0256` (`DR-31` `ADR-31B`).
    fn parseWhereClause(self: *Parser, has_error: *bool) anyerror!void {
        has_error.* = true;
        const where_cst = try self.startCstNode(.where_clause);
        const where_tok = try self.consumeLeaf(.where_clause_start, .{ .has_error = true });

        while (self.peekKind() != .lbrace and
            self.peekKind() != .fat_arrow and
            self.peekKind() != .eq and
            self.peekKind() != .semi and
            self.peekKind() != .eof)
        {
            const loop_start = self.cursor;
            const pred_cst = try self.startCstNode(.where_pred);
            _ = try self.parseTypeWithMode(.none);
            if (self.peekKind() == .colon) {
                _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                _ = try self.parseConstraintExpr(has_error);
            } else {
                break;
            }
            self.cst.finishNode(pred_cst, .{ .has_error = true });

            if (self.peekKind() == .comma) {
                _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            } else {
                break;
            }
            if (self.cursor == loop_start) break;
        }
        self.cst.finishNode(where_cst, .{ .has_error = true });
        const where_start = self.getTokenSpan(where_tok).start_byte;
        const where_end = self.prevNonCarrierTokenEndByte(self.getTokenSpan(where_tok).end_byte);
        try self.emitDiagnosticWithFix(
            .e0256_retired_bound_or_where_syntax,
            Span.init(self.file_id, where_start, where_end),
            "declaration-header `where` clauses have been retired (`DR-31` `ADR-31B`); " ++
                "move bounds inline into `[T: Bound]`, `[Self: Bound]`, or `[I: Trait[Assoc = T]]` (`where` is reserved for `match` guards)",
            "retired declaration `where` clause; move bounds into `[…]`",
            null,
            null,
            null,
        );
    }

    /// Consumes a retired `is Pattern` or `where Expr` refinement suffix on a `Type` and emits `E0256` (`DR-31` `ADR-31B`).
    fn consumeRetiredTypeRefinement(self: *Parser, opt_has_error: ?*bool) anyerror!void {
        if (opt_has_error) |err_ptr| err_ptr.* = true;
        const ref_cst = try self.startCstNode(.invalid_parse_subtree);
        const ref_kind = self.peekKind();
        const ref_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
        if (ref_kind == .kw_is) {
            _ = try self.parsePatternWithOptions(false, false);
        } else {
            _ = try self.parseExpr(false);
        }
        self.cst.finishNode(ref_cst, .{ .has_error = true });
        const ref_start = self.getTokenSpan(ref_tok).start_byte;
        const ref_end = self.prevNonCarrierTokenEndByte(self.getTokenSpan(ref_tok).end_byte);
        try self.emitDiagnosticWithFix(
            .e0256_retired_bound_or_where_syntax,
            Span.init(self.file_id, ref_start, ref_end),
            if (ref_kind == .kw_is)
                "`Type is Pattern` refinement types have been retired (`DR-31` `ADR-31B`); " ++
                    "wrap validated values in a nominal tuple struct (`struct Valid(T);`) with a checked constructor"
            else
                "`Type where Expr` refinement types have been retired (`DR-31` `ADR-31B`)",
            if (ref_kind == .kw_is)
                "retired `is Pattern` type refinement"
            else
                "retired `where` type refinement",
            null,
            null,
            null,
        );
    }

    /// Returns `true` if `peek(lookahead)` starts `@Type(…)` (`DR-26` `ADR-26C`).
    fn isAtReifiedTypeAt(self: *const Parser, lookahead: usize) bool {
        return self.peekKindNth(lookahead) == .at and
            self.peekKindNth(lookahead + 1) == .type_ident and
            std.mem.eql(u8, self.peekLexemeNth(lookahead + 1), "Type") and
            self.peekKindNth(lookahead + 2) == .lparen;
    }

    /// Parses `@Type(Expr)` into `CstNodeKind.reified_type` / `AstTag.reified_type` (`DR-26` `ADR-26C`).
    fn parseReifiedType(self: *Parser) anyerror!NodeIndex {
        const reif_cst = try self.startCstNode(.reified_type);
        self.pushState(.type_parse, reif_cst) catch |err| switch (err) {
            error.ParseDepthExceeded => {
                return self.recoverDepthOverflow(reif_cst, TYPE_ARG_STOP_SET, .type_hole);
            },
            else => return err,
        };
        defer self.popStates(1);

        var has_reif_err = false;
        const at_tok = try self.consumeLeaf(.token_leaf, .{});
        _ = try self.consumeLeaf(.token_leaf, .{});
        const open_paren = try self.consumeLeaf(.token_leaf, .{});
        const id_expr = if (self.peekKind() != .rparen and
            self.peekKind() != .rbrace and
            self.peekKind() != .semi and
            self.peekKind() != .eof)
            try self.parseExpr(true)
        else blk_missing: {
            has_reif_err = true;
            try self.emitUnexpectedToken(
                self.peekTokenIndexNth(0),
                "expected `MetaTypeId` expression inside `@Type(…)`",
                "expected expression here",
            );
            const hole_cst = try self.startCstNode(.invalid_parse_subtree);
            self.cst.finishNode(hole_cst, .{ .has_error = true });
            break :blk_missing try self.ast.appendNodeWithCst(.{
                .tag = .expr_hole,
                .main_token = open_paren,
            }, hole_cst);
        };
        try self.expectClosingDelimiter(
            .rparen,
            open_paren,
            &has_reif_err,
            "expected `)` to close `@Type(…)`",
        );
        self.cst.finishNode(reif_cst, .{ .has_error = has_reif_err });
        return self.ast.appendNodeWithCst(.{
            .tag = .reified_type,
            .main_token = at_tok,
            .lhs = PackedOperand.initNode(id_expr),
        }, reif_cst);
    }

    /// Returns `true` if `peek(lookahead)` starts `@soa` (`TokenKind.at` + `ident("soa")`, `DR-31` `ADR-31C.1`).
    fn isAtSoaAt(self: *const Parser, lookahead: usize) bool {
        return self.peekKindNth(lookahead) == .at and
            self.peekKindNth(lookahead + 1) == .ident and
            std.mem.eql(u8, self.peekLexemeNth(lookahead + 1), "soa");
    }

    /// Returns `true` if `peek(lookahead)` is a recovered `#soa` `.invalid_token` emitted by `Lexer` (`E0257`).
    fn isRecoveredHashSoaAt(self: *const Parser, lookahead: usize) bool {
        return self.peekKindNth(lookahead) == .invalid_token and
            std.mem.eql(u8, self.peekLexemeNth(lookahead), "#soa");
    }

    /// Returns `true` if `cst_idx` is an unparenthesized `.fn_type` or `.closure_type` CST node (`DR-29`, `E0246`).
    fn isUnparenthesizedCallableTypeCst(self: *const Parser, cst_idx: CstNodeIndex) bool {
        if (cst_idx.isNone() or cst_idx.asInt() >= self.cst.countNodes()) return false;
        const kind = self.cst.getNode(cst_idx).kind;
        return kind == .fn_type or kind == .closure_type;
    }

    /// Parses `@soa <PrimaryType>` (or recovers `#soa` / misordered `@soa &[mut] [T]` with `E0257`, `DR-31` `ADR-31C.1`).
    fn parseSoaModeType(self: *Parser) anyerror!NodeIndex {
        // Recover misordered `@soa &[T]`, `@soa &mut [T]`, `@soa *[T]`, `@soa *mut [T]` (`E0257` -> `&mut @soa [T]`):
        if (self.isAtSoaAt(0) and (self.peekKindNth(2) == .amp or self.peekKindNth(2) == .star)) {
            const is_ref = self.peekKindNth(2) == .amp;
            const outer_cst = try self.startCstNode(if (is_ref) .ref_type else .ptr_type);
            self.pushState(.type_parse, outer_cst) catch |err| switch (err) {
                error.ParseDepthExceeded => {
                    return self.recoverDepthOverflow(outer_cst, TYPE_ARG_STOP_SET, .type_hole);
                },
                else => return err,
            };
            defer self.popStates(1);

            const at_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            const soa_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            const sigil_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            var main_outer_tok = sigil_tok;
            var fix_text: []const u8 = if (is_ref) "&@soa" else "*@soa";
            if (self.peekKind() == .kw_mut) {
                main_outer_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                fix_text = if (is_ref) "&mut @soa" else "*mut @soa";
            } else if (is_ref and self.peekKind() == .ident and std.mem.eql(u8, self.peekLexemeNth(0), "out")) {
                main_outer_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                fix_text = "&out @soa";
            }

            const misordered_span = Span.init(
                self.file_id,
                self.getTokenSpan(at_tok).start_byte,
                self.getTokenSpan(main_outer_tok).end_byte,
            );
            try self.emitDiagnosticWithFix(
                .e0257_retired_soa_syntax,
                misordered_span,
                "place `@soa` directly before `[T]` (`DR-31`); write `&@soa [T]` or `&mut @soa [T]`",
                "misordered `@soa` before borrow or pointer modifier",
                misordered_span,
                fix_text,
                "move `@soa` after `&` / `&mut` / `*`",
            );

            const inner_ty = try self.parsePrimaryType(.all);
            self.cst.finishNode(outer_cst, .{ .has_error = true });
            const soa_node = try self.ast.appendNodeWithCst(.{
                .tag = .mode_type,
                .main_token = soa_tok,
                .lhs = PackedOperand.initNode(inner_ty),
            }, outer_cst);
            return self.ast.appendNodeWithCst(.{
                .tag = if (is_ref) .ref_type else .ptr_type,
                .main_token = main_outer_tok,
                .lhs = PackedOperand.initNode(soa_node),
            }, outer_cst);
        }

        const mode_cst = try self.startCstNode(.mode_type);
        self.pushState(.type_parse, mode_cst) catch |err| switch (err) {
            error.ParseDepthExceeded => {
                return self.recoverDepthOverflow(mode_cst, TYPE_ARG_STOP_SET, .type_hole);
            },
            else => return err,
        };
        defer self.popStates(1);

        var has_soa_err = false;
        const soa_tok = if (self.isAtSoaAt(0)) blk_at: {
            _ = try self.consumeLeaf(.token_leaf, .{});
            break :blk_at try self.consumeLeaf(.token_leaf, .{});
        } else blk_hash: {
            has_soa_err = true;
            break :blk_hash try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
        };

        const inner_ty = try self.parsePrimaryType(.all);
        self.cst.finishNode(mode_cst, .{ .has_error = has_soa_err });
        return self.ast.appendNodeWithCst(.{
            .tag = .mode_type,
            .main_token = soa_tok,
            .lhs = PackedOperand.initNode(inner_ty),
        }, mode_cst);
    }

    /// Returns `true` if `peek(start_lookahead)` starts a `SliceRefType` (`&[mut|out] [@soa] [T]`, excluding `[T; N]`).
    fn isSliceRefTypeAt(self: *const Parser, start_lookahead: usize) bool {
        if (self.peekKindNth(start_lookahead) != .amp) return false;
        var bracket_off: usize = start_lookahead + 1;
        if (self.peekKindNth(bracket_off) == .kw_mut) {
            bracket_off += 1;
        } else if (self.peekKindNth(bracket_off) == .ident and
            std.mem.eql(u8, self.peekLexemeNth(bracket_off), "out"))
        {
            bracket_off += 1;
        }
        if (self.isAtSoaAt(bracket_off)) {
            bracket_off += 2;
        } else if (self.isRecoveredHashSoaAt(bracket_off)) {
            bracket_off += 1;
        }
        if (self.peekKindNth(bracket_off) != .lbracket) return false;

        var scan_off: usize = bracket_off + 1;
        var steps: usize = 0;
        var bracket_depth: u32 = 1;
        var paren_depth: u32 = 0;
        while (steps < MAX_TYPE_LOOKAHEAD) : (steps += 1) {
            const cur_kind = self.peekKindNth(scan_off);
            if (cur_kind == .eof) return false;
            if (bracket_depth == 1 and paren_depth == 0) {
                if (cur_kind == .semi) return false;
                if (cur_kind == .rbracket) return true;
            }
            if (cur_kind == .lbracket) {
                bracket_depth += 1;
            } else if (cur_kind == .rbracket) {
                if (bracket_depth == 0) return false;
                bracket_depth -= 1;
            } else if (cur_kind == .lparen) {
                paren_depth += 1;
            } else if (cur_kind == .rparen) {
                if (paren_depth > 0) paren_depth -= 1;
            }
            scan_off += 1;
        }
        return true;
    }

    /// Returns `true` if `peek(start_lookahead)` starts an `own` closure type (`own [async] |…|`).
    fn isOwnClosureTypeAt(self: *const Parser, start_lookahead: usize) bool {
        if (self.peekKindNth(start_lookahead) != .kw_own) return false;
        const next_kind = self.peekKindNth(start_lookahead + 1);
        if (next_kind == .pipe or next_kind == .pipepipe) return true;
        if (next_kind == .kw_async) {
            const after_async = self.peekKindNth(start_lookahead + 2);
            return after_async == .pipe or after_async == .pipepipe;
        }
        return false;
    }

    /// Parses a unified 4-tier `Type` expression (`DR-22` Sections 1.3 & 3.3).
    pub fn parseType(self: *Parser) anyerror!NodeIndex {
        return self.parseTypeWithMode(.all);
    }

    /// Parses Tier 1 (`T ! E` + optional `is`/`where` refinement) over Tier 2–4 types (`ADR-22C`).
    fn parseTypeWithMode(self: *Parser, refinement_mode: TypeRefinementMode) anyerror!NodeIndex {
        const saved_cond_header = self.is_in_cond_header;
        self.is_in_cond_header = false;
        defer self.is_in_cond_header = saved_cond_header;

        try self.flushCarrierTokens();
        const type_cst_start = CstNodeIndex.fromInt(@intCast(self.cst.countNodes()));
        const type_ast_start = self.ast.countNodes();

        self.pushState(.type_parse, type_cst_start) catch |err| switch (err) {
            error.ParseDepthExceeded => {
                const hole_cst = try self.startCstNode(.invalid_parse_subtree);
                return self.recoverDepthOverflow(hole_cst, TYPE_ARG_STOP_SET, .type_hole);
            },
            else => return err,
        };
        defer self.popStates(1);

        var type_node = try self.parsePrefixOrPostfixType(refinement_mode);

        // Tier 1 non-associative result type sugar (`Ok ! Err`, emitting `E0222` on `A ! B ! C` and `E0246` on `fn()!E`):
        if (!self.is_recovering_depth_overflow and self.peekKind() == .bang) {
            const is_bare_callable = self.isUnparenthesizedCallableTypeCst(type_cst_start);
            const callable_first_tok = if (is_bare_callable) self.cst.getNode(type_cst_start).token else TokenIndex.none;
            const callable_start_byte = if (is_bare_callable and !callable_first_tok.isNone())
                self.getTokenSpan(callable_first_tok).start_byte
            else
                0;
            const callable_end_byte = if (is_bare_callable)
                self.prevNonCarrierTokenEndByte(callable_start_byte)
            else
                0;

            const bang_tok = self.peekTokenIndexNth(0);
            _ = try self.precedeNode(type_cst_start, type_ast_start, .result_type, bang_tok);
            _ = try self.consumeLeaf(.token_leaf, .{});
            const err_ty = try self.parsePrefixOrPostfixType(refinement_mode);

            var has_chain_err = is_bare_callable;
            if (is_bare_callable and callable_start_byte < callable_end_byte and
                @as(usize, callable_end_byte) <= self.source.len)
            {
                const callable_span = Span.init(self.file_id, callable_start_byte, callable_end_byte);
                const opt_fix = if (self.diagnostic_sink) |sink|
                    (if (!hasCommentMarkerInSlice(self.source, callable_start_byte, callable_end_byte))
                        try std.fmt.allocPrint(
                            sink.arena.asAllocator(),
                            "({s})",
                            .{self.source[callable_start_byte..callable_end_byte]},
                        )
                    else
                        null)
                else
                    null;
                try self.emitDiagnosticWithFix(
                    .e0246_unparenthesized_postfix_callable_type,
                    Span.init(self.file_id, callable_start_byte, self.getTokenSpan(bang_tok).end_byte),
                    "result `!` on a callable type requires explicit parentheses (`(fn(…): R)!E`, `DR-29`)",
                    "wrap callable type in parentheses before `!`",
                    callable_span,
                    opt_fix,
                    "parenthesize callable type before `!`",
                );
            }

            while (!self.is_recovering_depth_overflow and self.peekKind() == .bang) {
                has_chain_err = true;
                const extra_bang = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                const extra_span = self.getTokenSpan(extra_bang);
                try self.emitDiagnosticWithFix(
                    .e0222_chained_result_type,
                    extra_span,
                    "result type operator `!` is non-associative; parenthesize nested result types explicitly as `(A ! B) ! C` or `A ! (B ! C)`",
                    "chained `!` in result type requires explicit parentheses",
                    null,
                    null,
                    null,
                );
                _ = try self.parsePrefixOrPostfixType(refinement_mode);
            }

            self.cst.finishNode(type_cst_start, .{ .has_error = has_chain_err });
            type_node = try self.ast.appendNodeWithCst(.{
                .tag = .result_type,
                .main_token = bang_tok,
                .lhs = PackedOperand.initNode(type_node),
                .rhs = PackedOperand.initNode(err_ty),
            }, type_cst_start);
        }

        // Retired refinement clause (`Type is Pattern` / `Type where Expr` -> `E0256`, zero `refined_type` nodes):
        const has_consumable_is = refinement_mode != .none and self.peekKind() == .kw_is;
        const has_consumable_where = refinement_mode == .all and self.peekKind() == .kw_where;
        if (!self.is_recovering_depth_overflow and (has_consumable_is or has_consumable_where)) {
            try self.consumeRetiredTypeRefinement(null);
        }
        return type_node;
    }

    /// Parses a `NonCallablePrimaryType` after modal `as` / `as%` / `as|` / `as?`, stopping before postfix `?`, `!`, `|`, `&`, or `is` (`ADR-31A`).
    fn parseNonCallablePrimaryType(self: *Parser) anyerror!NodeIndex {
        const saved_cond_header = self.is_in_cond_header;
        self.is_in_cond_header = false;
        defer self.is_in_cond_header = saved_cond_header;

        if (self.isAtSoaAt(0)) return self.parseSoaModeType();
        if (self.isAtReifiedTypeAt(0)) return self.parseReifiedType();
        if (self.peekKind() == .amp) {
            const ref_cst = try self.startCstNode(.ref_type);
            self.pushState(.type_parse, ref_cst) catch |err| switch (err) {
                error.ParseDepthExceeded => {
                    return self.recoverDepthOverflow(ref_cst, TYPE_ARG_STOP_SET, .type_hole);
                },
                else => return err,
            };
            defer self.popStates(1);
            const amp_tok = try self.consumeLeaf(.token_leaf, .{});
            const main_tok = if (self.peekKind() == .kw_mut)
                try self.consumeLeaf(.token_leaf, .{})
            else if (self.peekKind() == .ident and
                std.mem.eql(u8, self.peekLexemeNth(0), "out") and
                self.peekKindNth(1) != .dot and
                TYPE_STARTER_SET.contains(self.peekKindNth(1)))
                try self.consumeLeaf(.token_leaf, .{})
            else
                amp_tok;
            const inner_ty = try self.parseNonCallablePrimaryType();
            self.cst.finishNode(ref_cst, .{});
            return self.ast.appendNodeWithCst(.{
                .tag = .ref_type,
                .main_token = main_tok,
                .lhs = PackedOperand.initNode(inner_ty),
            }, ref_cst);
        }
        if (self.peekKind() == .kw_own and !self.isOwnClosureTypeAt(0)) {
            const mode_cst = try self.startCstNode(.mode_type);
            self.pushState(.type_parse, mode_cst) catch |err| switch (err) {
                error.ParseDepthExceeded => {
                    return self.recoverDepthOverflow(mode_cst, TYPE_ARG_STOP_SET, .type_hole);
                },
                else => return err,
            };
            defer self.popStates(1);
            const own_tok = try self.consumeLeaf(.token_leaf, .{});
            const inner_ty = try self.parseNonCallablePrimaryType();
            self.cst.finishNode(mode_cst, .{});
            return self.ast.appendNodeWithCst(.{
                .tag = .mode_type,
                .main_token = own_tok,
                .lhs = PackedOperand.initNode(inner_ty),
            }, mode_cst);
        }
        return self.parsePrimaryType(.none);
    }

    /// Parses Tier 2 (`&PostfixType`, `&mut PostfixType`, `&out PostfixType`, `own PostfixType`) or Tier 3.
    fn parsePrefixOrPostfixType(self: *Parser, refinement_mode: TypeRefinementMode) anyerror!NodeIndex {
        if (self.isAtSoaAt(0) and (self.peekKindNth(2) == .amp or self.peekKindNth(2) == .star)) {
            return self.parseSoaModeType();
        }
        if (self.peekKind() == .amp and !self.isSliceRefTypeAt(0)) {
            const ref_cst = try self.startCstNode(.ref_type);
            self.pushState(.type_parse, ref_cst) catch |err| switch (err) {
                error.ParseDepthExceeded => {
                    return self.recoverDepthOverflow(ref_cst, TYPE_ARG_STOP_SET, .type_hole);
                },
                else => return err,
            };
            defer self.popStates(1);

            var has_ref_err = false;
            const amp_tok = try self.consumeLeaf(.token_leaf, .{});
            var main_tok = amp_tok;

            if (self.peekKind() == .kw_mut) {
                main_tok = try self.consumeLeaf(.token_leaf, .{});
            } else if (self.peekKind() == .ident and
                std.mem.eql(u8, self.peekLexemeNth(0), "out") and
                self.peekKindNth(1) != .dot and
                TYPE_STARTER_SET.contains(self.peekKindNth(1)))
            {
                main_tok = try self.consumeLeaf(.token_leaf, .{});
            } else if (self.peekKind() == .ident and
                std.mem.eql(u8, self.peekLexemeNth(0), "inout") and
                self.peekKindNth(1) != .dot and
                TYPE_STARTER_SET.contains(self.peekKindNth(1)))
            {
                has_ref_err = true;
                const inout_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                main_tok = inout_tok;
                const fix_span = Span.init(
                    self.file_id,
                    self.getTokenSpan(amp_tok).start_byte,
                    self.getTokenSpan(inout_tok).end_byte,
                );
                try self.emitDiagnosticWithFix(
                    .e0221_retired_mutability_or_param_mode,
                    fix_span,
                    "`&inout T` type syntax has been retired; write `&mut T` instead",
                    "retired `&inout`; write `&mut`",
                    fix_span,
                    "&mut",
                    "replace `&inout` with `&mut`",
                );
            } else if (self.peekKind() == .kw_let) {
                has_ref_err = true;
                const let_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                const next_span = self.getTokenSpan(self.peekTokenIndexNth(0));
                const fix_span = Span.init(
                    self.file_id,
                    self.getTokenSpan(amp_tok).start_byte,
                    @max(self.getTokenSpan(let_tok).end_byte, next_span.start_byte),
                );
                try self.emitDiagnosticWithFix(
                    .e0221_retired_mutability_or_param_mode,
                    fix_span,
                    "`&let T` type syntax has been retired; write `&T` instead",
                    "retired `&let`; write `&`",
                    fix_span,
                    "&",
                    "replace `&let ` with `&`",
                );
            }

            const inner_ty = try self.parsePrefixOrPostfixType(refinement_mode);
            self.cst.finishNode(ref_cst, .{ .has_error = has_ref_err });
            return self.ast.appendNodeWithCst(.{
                .tag = .ref_type,
                .main_token = main_tok,
                .lhs = PackedOperand.initNode(inner_ty),
            }, ref_cst);
        }

        if (self.peekKind() == .kw_own and !self.isOwnClosureTypeAt(0)) {
            const mode_cst = try self.startCstNode(.mode_type);
            self.pushState(.type_parse, mode_cst) catch |err| switch (err) {
                error.ParseDepthExceeded => {
                    return self.recoverDepthOverflow(mode_cst, TYPE_ARG_STOP_SET, .type_hole);
                },
                else => return err,
            };
            defer self.popStates(1);

            const own_tok = try self.consumeLeaf(.token_leaf, .{});
            const inner_ty = try self.parsePrefixOrPostfixType(refinement_mode);
            self.cst.finishNode(mode_cst, .{});
            return self.ast.appendNodeWithCst(.{
                .tag = .mode_type,
                .main_token = own_tok,
                .lhs = PackedOperand.initNode(inner_ty),
            }, mode_cst);
        }

        // Recover retired `ref T` / `ref mut T` in type position with `E0221`:
        if (self.peekKind() == .ident and
            std.mem.eql(u8, self.peekLexemeNth(0), "ref") and
            (self.peekKindNth(1) == .kw_mut or
                (self.peekKindNth(1) != .dot and TYPE_STARTER_SET.contains(self.peekKindNth(1)))))
        {
            const ref_cst = try self.startCstNode(.ref_type);
            self.pushState(.type_parse, ref_cst) catch |err| switch (err) {
                error.ParseDepthExceeded => {
                    return self.recoverDepthOverflow(ref_cst, TYPE_ARG_STOP_SET, .type_hole);
                },
                else => return err,
            };
            defer self.popStates(1);
            const ref_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            var main_tok = ref_tok;
            var is_mut = false;
            if (self.peekKind() == .kw_mut) {
                is_mut = true;
                main_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            }
            const next_span = self.getTokenSpan(self.peekTokenIndexNth(0));
            const ref_span = self.getTokenSpan(ref_tok);
            const end_span = self.getTokenSpan(main_tok);
            const fix_span = Span.init(
                self.file_id,
                ref_span.start_byte,
                @max(end_span.end_byte, next_span.start_byte),
            );
            try self.emitDiagnosticWithFix(
                .e0221_retired_mutability_or_param_mode,
                Span.init(self.file_id, ref_span.start_byte, end_span.end_byte),
                "`ref` reference type keyword has been retired; write `&T` or `&mut T` instead",
                "retired `ref` type syntax",
                fix_span,
                if (is_mut) "&mut " else "&",
                if (is_mut) "replace `ref mut ` with `&mut `" else "replace `ref ` with `&`",
            );
            const inner_ty = try self.parsePrefixOrPostfixType(refinement_mode);
            self.cst.finishNode(ref_cst, .{ .has_error = true });
            return self.ast.appendNodeWithCst(.{
                .tag = .ref_type,
                .main_token = main_tok,
                .lhs = PackedOperand.initNode(inner_ty),
            }, ref_cst);
        }

        return self.parsePostfixType(refinement_mode);
    }

    /// Parses Tier 3 (`PostfixType = PrimaryType { "?" } ;`, binding tighter than `&`, `own`, and `!`).
    fn parsePostfixType(self: *Parser, refinement_mode: TypeRefinementMode) anyerror!NodeIndex {
        try self.flushCarrierTokens();
        const type_cst_start = CstNodeIndex.fromInt(@intCast(self.cst.countNodes()));
        const type_ast_start = self.ast.countNodes();

        var chain_pushes: usize = 0;
        defer self.popStates(chain_pushes);

        var type_node = try self.parsePrimaryType(refinement_mode);
        const is_bare_callable = self.isUnparenthesizedCallableTypeCst(type_cst_start);
        const callable_first_tok = if (is_bare_callable) self.cst.getNode(type_cst_start).token else TokenIndex.none;
        const callable_start_byte = if (is_bare_callable and !callable_first_tok.isNone())
            self.getTokenSpan(callable_first_tok).start_byte
        else
            0;
        const callable_end_byte = if (is_bare_callable)
            self.prevNonCarrierTokenEndByte(callable_start_byte)
        else
            0;
        var has_emitted_callable_q_err = false;

        while (!self.is_recovering_depth_overflow and self.peekKind() == .question) {
            self.pushState(.type_parse, type_cst_start) catch |err| switch (err) {
                error.ParseDepthExceeded => {
                    _ = try self.precedeNode(
                        type_cst_start,
                        type_ast_start,
                        .invalid_parse_subtree,
                        self.peekTokenIndexNth(0),
                    );
                    return self.recoverDepthOverflow(type_cst_start, TYPE_ARG_STOP_SET, .type_hole);
                },
                else => return err,
            };
            chain_pushes += 1;

            const q_tok = self.peekTokenIndexNth(0);
            _ = try self.precedeNode(type_cst_start, type_ast_start, .optional_type, q_tok);
            _ = try self.consumeLeaf(.token_leaf, .{});
            var has_opt_err = false;
            if (is_bare_callable and !has_emitted_callable_q_err) {
                has_emitted_callable_q_err = true;
                has_opt_err = true;
                const callable_span = Span.init(self.file_id, callable_start_byte, callable_end_byte);
                const opt_fix = if (self.diagnostic_sink) |sink|
                    (if (callable_start_byte < callable_end_byte and
                        @as(usize, callable_end_byte) <= self.source.len and
                        !hasCommentMarkerInSlice(self.source, callable_start_byte, callable_end_byte))
                        try std.fmt.allocPrint(
                            sink.arena.asAllocator(),
                            "({s})",
                            .{self.source[callable_start_byte..callable_end_byte]},
                        )
                    else
                        null)
                else
                    null;
                try self.emitDiagnosticWithFix(
                    .e0246_unparenthesized_postfix_callable_type,
                    Span.init(self.file_id, callable_start_byte, self.getTokenSpan(q_tok).end_byte),
                    "postfix `?` on a callable type requires explicit parentheses (`(fn(…): R)?`, `DR-29`)",
                    "wrap callable type in parentheses before `?`",
                    callable_span,
                    opt_fix,
                    "parenthesize callable type before `?`",
                );
            }
            self.cst.finishNode(type_cst_start, .{ .has_error = has_opt_err });
            type_node = try self.ast.appendNodeWithCst(.{
                .tag = .optional_type,
                .main_token = q_tok,
                .lhs = PackedOperand.initNode(type_node),
            }, type_cst_start);
        }
        return type_node;
    }

    /// Parses Tier 4 `PrimaryType` (`DR-22` Section 3.3, including `&[T]`, `*T`, `*mut T`, `FnType`, `ClosureType`).
    fn parsePrimaryType(self: *Parser, refinement_mode: TypeRefinementMode) anyerror!NodeIndex {
        switch (self.peekKind()) {
            .prim_type => {
                if (self.peekKindNth(1) == .dot) {
                    return self.parseNamedOrGenericType();
                }
                const tok = try self.consumeLeaf(.prim_type_node, .{});
                const leaf_cst = CstNodeIndex.fromInt(@intCast(self.cst.countNodes() - 1));
                return self.ast.appendNodeWithCst(.{
                    .tag = .prim_type,
                    .main_token = tok,
                }, leaf_cst);
            },
            .amp => {
                const ref_cst = try self.startCstNode(.ref_type);
                self.pushState(.type_parse, ref_cst) catch |err| switch (err) {
                    error.ParseDepthExceeded => {
                        return self.recoverDepthOverflow(ref_cst, TYPE_ARG_STOP_SET, .type_hole);
                    },
                    else => return err,
                };
                defer self.popStates(1);
                const amp_tok = try self.consumeLeaf(.token_leaf, .{});
                const main_tok = if (self.peekKind() == .kw_mut)
                    try self.consumeLeaf(.token_leaf, .{})
                else if (self.peekKind() == .ident and std.mem.eql(u8, self.peekLexemeNth(0), "out"))
                    try self.consumeLeaf(.token_leaf, .{})
                else
                    amp_tok;
                const inner_ty = if (self.peekKind() == .lbracket or
                    self.isAtSoaAt(0) or
                    self.isRecoveredHashSoaAt(0))
                    try self.parsePrimaryType(refinement_mode)
                else
                    try self.parsePrefixOrPostfixType(refinement_mode);
                self.cst.finishNode(ref_cst, .{});
                return self.ast.appendNodeWithCst(.{
                    .tag = .ref_type,
                    .main_token = main_tok,
                    .lhs = PackedOperand.initNode(inner_ty),
                }, ref_cst);
            },
            .star => {
                const ptr_cst = try self.startCstNode(.ptr_type);
                self.pushState(.type_parse, ptr_cst) catch |err| switch (err) {
                    error.ParseDepthExceeded => {
                        return self.recoverDepthOverflow(ptr_cst, TYPE_ARG_STOP_SET, .type_hole);
                    },
                    else => return err,
                };
                defer self.popStates(1);

                var has_ptr_err = false;
                const star_tok = try self.consumeLeaf(.token_leaf, .{});
                var main_tok = star_tok;
                if (self.peekKind() == .kw_mut) {
                    main_tok = try self.consumeLeaf(.token_leaf, .{});
                } else if (self.peekKind() == .kw_const) {
                    has_ptr_err = true;
                    const const_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                    const star_span = self.getTokenSpan(star_tok);
                    const const_span = self.getTokenSpan(const_tok);
                    const next_span = self.getTokenSpan(self.peekTokenIndexNth(0));
                    const diag_span = Span.init(self.file_id, star_span.start_byte, const_span.end_byte);
                    const fix_span = Span.init(
                        self.file_id,
                        star_span.start_byte,
                        @max(const_span.end_byte, next_span.start_byte),
                    );
                    try self.emitDiagnosticWithFix(
                        .e0226_retired_const_raw_ptr,
                        diag_span,
                        "`*const T` raw pointer spelling has been retired; bare `*T` is const by default (`*mut T` for mutable)",
                        "retired `*const T`; write `*T`",
                        fix_span,
                        "*",
                        "replace `*const ` with `*`",
                    );
                }
                const inner_ty = try self.parsePrimaryType(refinement_mode);
                self.cst.finishNode(ptr_cst, .{ .has_error = has_ptr_err });
                return self.ast.appendNodeWithCst(.{
                    .tag = .ptr_type,
                    .main_token = main_tok,
                    .lhs = PackedOperand.initNode(inner_ty),
                }, ptr_cst);
            },
            .tilde => {
                const mode_cst = try self.startCstNode(.mode_type);
                self.pushState(.type_parse, mode_cst) catch |err| switch (err) {
                    error.ParseDepthExceeded => {
                        return self.recoverDepthOverflow(mode_cst, TYPE_ARG_STOP_SET, .type_hole);
                    },
                    else => return err,
                };
                defer self.popStates(1);
                const tilde_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                const tilde_span = self.getTokenSpan(tilde_tok);
                try self.emitDiagnosticWithFix(
                    .e0258_retired_distinct_or_tilde_syntax,
                    tilde_span,
                    "`~T` underlying-type operator and bound syntax have been retired (`DR-31` `ADR-31C`); " ++
                        "tuple structs wrap fields directly (`struct Id(T);`) and project via `.0`",
                    "retired `~T` syntax",
                    tilde_span,
                    "",
                    "remove retired `~` type prefix",
                );
                const inner_ty = try self.parsePrefixOrPostfixType(refinement_mode);
                self.cst.finishNode(mode_cst, .{ .has_error = true });
                return inner_ty;
            },
            .invalid_token => {
                if (self.isRecoveredHashSoaAt(0)) {
                    return self.parseSoaModeType();
                }
                const err_tok = self.peekTokenIndexNth(0);
                try self.emitUnexpectedToken(
                    err_tok,
                    "expected type expression",
                    "unexpected token in type annotation",
                );
                const hole_cst = try self.startCstNode(.invalid_parse_subtree);
                _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                self.cst.finishNode(hole_cst, .{ .has_error = true });
                return self.ast.appendNodeWithCst(.{
                    .tag = .type_hole,
                    .main_token = err_tok,
                }, hole_cst);
            },
            .lbracket => {
                const arr_cst = try self.startCstNode(.slice_or_array_type);
                var has_err = false;
                const open_bracket = try self.consumeLeaf(.token_leaf, .{});
                const elem_ty = try self.parseType();
                var len_expr_op: PackedOperand = .NONE;
                var is_array = false;
                if (self.peekKind() == .semi) {
                    is_array = true;
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    len_expr_op = PackedOperand.initNode(try self.parseExpr(false));
                }
                try self.expectClosingDelimiter(
                    .rbracket,
                    open_bracket,
                    &has_err,
                    "expected `]` to close slice or array type",
                );
                self.cst.finishNode(arr_cst, .{ .has_error = has_err });
                return self.ast.appendNodeWithCst(.{
                    .tag = if (is_array) .array_type else .slice_type,
                    .main_token = open_bracket,
                    .lhs = PackedOperand.initNode(elem_ty),
                    .rhs = len_expr_op,
                }, arr_cst);
            },
            .lparen => {
                const tup_cst = try self.startCstNode(.tuple_type);
                var has_err = false;
                const open_paren = try self.consumeLeaf(.token_leaf, .{});
                var elem_types: std.ArrayList(u32) = .empty;
                defer elem_types.deinit(self.ast.allocator);
                var has_comma = false;

                while (self.peekKind() != .rparen and
                    self.peekKind() != .rbrace and
                    self.peekKind() != .semi and
                    self.peekKind() != .eof)
                {
                    const loop_start = self.cursor;
                    try elem_types.append(self.ast.allocator, (try self.parseType()).asInt());
                    if (self.peekKind() == .comma) {
                        has_comma = true;
                        _ = try self.consumeLeaf(.token_leaf, .{});
                    } else {
                        break;
                    }
                    if (self.cursor == loop_start) break;
                }
                try self.expectClosingDelimiter(
                    .rparen,
                    open_paren,
                    &has_err,
                    "expected `)` to close tuple type",
                );
                self.cst.finishNode(tup_cst, .{ .has_error = has_err });
                if (elem_types.items.len == 1 and !has_comma) {
                    return NodeIndex.fromInt(elem_types.items[0]);
                }

                var lhs_op: PackedOperand = .NONE;
                var rhs_op: PackedOperand = .NONE;
                if (elem_types.items.len > 0) {
                    lhs_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(elem_types.items));
                    rhs_op = .{ .tag = .extra, .payload = @intCast(elem_types.items.len) };
                }
                return self.ast.appendNodeWithCst(.{
                    .tag = .tuple_type,
                    .main_token = open_paren,
                    .lhs = lhs_op,
                    .rhs = rhs_op,
                }, tup_cst);
            },
            .at, .pipe, .pipepipe, .kw_own, .kw_async, .kw_unsafe, .kw_extern, .kw_fn => {
                if (self.isAtSoaAt(0)) {
                    return self.parseSoaModeType();
                }
                if (self.isAtReifiedTypeAt(0)) {
                    return self.parseReifiedType();
                }
                if (self.peekKind() == .kw_async and self.peekKindNth(1) == .dot) {
                    return self.parseNamedOrGenericType();
                }
                if (self.peekKind() == .kw_own and !self.isOwnClosureTypeAt(0)) {
                    const mode_cst = try self.startCstNode(.mode_type);
                    self.pushState(.type_parse, mode_cst) catch |err| switch (err) {
                        error.ParseDepthExceeded => {
                            return self.recoverDepthOverflow(mode_cst, TYPE_ARG_STOP_SET, .type_hole);
                        },
                        else => return err,
                    };
                    defer self.popStates(1);
                    const own_tok = try self.consumeLeaf(.token_leaf, .{});
                    const inner_ty = try self.parsePrefixOrPostfixType(refinement_mode);
                    self.cst.finishNode(mode_cst, .{});
                    return self.ast.appendNodeWithCst(.{
                        .tag = .mode_type,
                        .main_token = own_tok,
                        .lhs = PackedOperand.initNode(inner_ty),
                    }, mode_cst);
                }

                const callable_cst = try self.startCstNode(.fn_type);
                var has_err = false;
                if (self.peekKind() == .at) {
                    try self.parseAttributes(&has_err);
                }

                // Check for `ClosureType = { Attribute } [ "own" ] [ "async" ] ( "||" | "|" … "|" ) [ ":" Type ]`:
                const is_closure_after_attrs = self.peekKind() == .pipe or
                    self.peekKind() == .pipepipe or
                    self.isOwnClosureTypeAt(0) or
                    (self.peekKind() == .kw_async and
                        (self.peekKindNth(1) == .pipe or self.peekKindNth(1) == .pipepipe));

                if (is_closure_after_attrs) {
                    self.cst.nodes.items(.kind)[callable_cst.asInt()] = .closure_type;
                    if (self.peekKind() == .kw_own) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                    }
                    if (self.peekKind() == .kw_async) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                    }
                    const open_tok = try self.consumeLeaf(.token_leaf, .{});
                    var param_types: std.ArrayList(u32) = .empty;
                    defer param_types.deinit(self.ast.allocator);

                    if (self.token_buffer.getToken(open_tok).kind == .pipe) {
                        while (self.peekKind() != .pipe and
                            self.peekKind() != .rbrace and
                            self.peekKind() != .semi and
                            self.peekKind() != .eof)
                        {
                            const loop_start = self.cursor;
                            if (isIdentifierKind(self.peekKind()) and self.peekKindNth(1) == .colon) {
                                _ = try self.consumeLeaf(.token_leaf, .{});
                                _ = try self.consumeLeaf(.token_leaf, .{});
                            }
                            try param_types.append(self.ast.allocator, (try self.parseType()).asInt());
                            if (self.peekKind() == .comma) {
                                _ = try self.consumeLeaf(.token_leaf, .{});
                            } else {
                                break;
                            }
                            if (self.cursor == loop_start) break;
                        }
                        try self.expectClosingDelimiter(
                            .pipe,
                            open_tok,
                            &has_err,
                            "expected `|` to close closure type parameters",
                        );
                    }

                    const clos_prev_end = self.prevNonCarrierTokenEndByte(self.getTokenSpan(open_tok).end_byte);
                    const can_strip_clos_unit = self.peekKind() != .question and self.peekKind() != .bang;
                    const parsed_clos_ret = try self.parseReturnTypeClause(
                        clos_prev_end,
                        false,
                        refinement_mode,
                        can_strip_clos_unit,
                        &has_err,
                    );
                    const ret_op = parsed_clos_ret.ret_op;
                    self.cst.finishNode(callable_cst, .{ .has_error = has_err });
                    var rhs_op: PackedOperand = .NONE;
                    if (param_types.items.len > 0) {
                        rhs_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(param_types.items));
                    }
                    return self.ast.appendNodeWithCst(.{
                        .tag = .closure_type,
                        .main_token = open_tok,
                        .lhs = ret_op,
                        .rhs = rhs_op,
                    }, callable_cst);
                }

                // Otherwise `FnType = { Attribute } [ "async" ] [ "unsafe" ] [ "extern" [ STRING_LIT ] ] "fn" "(" … ")" [ ":" Type ]`:
                while (self.peekKind() == .kw_async or
                    self.peekKind() == .kw_unsafe or
                    self.peekKind() == .kw_extern)
                {
                    const qual_kind = self.peekKind();
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    if (qual_kind == .kw_extern and self.peekKind() == .string_lit) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                    }
                }
                const fn_tok = try self.expectToken(
                    .kw_fn,
                    &has_err,
                    "expected `fn` or `|…|` in callable type",
                    "expected `fn` here",
                );
                var param_types: std.ArrayList(u32) = .empty;
                defer param_types.deinit(self.ast.allocator);

                if (self.peekKind() == .lparen) {
                    const open_paren = try self.consumeLeaf(.token_leaf, .{});
                    while (self.peekKind() != .rparen and
                        self.peekKind() != .rbrace and
                        self.peekKind() != .semi and
                        self.peekKind() != .eof)
                    {
                        const loop_start = self.cursor;
                        if (self.peekKind() == .dotdotdot) {
                            const var_cst = try self.startCstNode(.variadic_param);
                            _ = try self.consumeLeaf(.token_leaf, .{});
                            self.cst.finishNode(var_cst, .{});
                            if (self.peekKind() == .comma) {
                                _ = try self.consumeLeaf(.token_leaf, .{});
                            }
                            break;
                        }
                        if (isIdentifierKind(self.peekKind()) and self.peekKindNth(1) == .colon) {
                            _ = try self.consumeLeaf(.token_leaf, .{});
                            _ = try self.consumeLeaf(.token_leaf, .{});
                        }
                        try param_types.append(self.ast.allocator, (try self.parseType()).asInt());
                        if (self.peekKind() == .comma) {
                            _ = try self.consumeLeaf(.token_leaf, .{});
                        } else {
                            break;
                        }
                        if (self.cursor == loop_start) break;
                    }
                    try self.expectClosingDelimiter(
                        .rparen,
                        open_paren,
                        &has_err,
                        "expected `)` to close function type parameters",
                    );
                }
                const fn_prev_end = self.prevNonCarrierTokenEndByte(self.getTokenSpan(fn_tok).end_byte);
                const can_strip_fn_unit = self.peekKind() != .question and self.peekKind() != .bang;
                const parsed_fn_ret = try self.parseReturnTypeClause(
                    fn_prev_end,
                    false,
                    refinement_mode,
                    can_strip_fn_unit,
                    &has_err,
                );
                const ret_op = parsed_fn_ret.ret_op;
                self.cst.finishNode(callable_cst, .{ .has_error = has_err });
                var lhs_op: PackedOperand = .NONE;
                if (param_types.items.len > 0) {
                    lhs_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(param_types.items));
                }
                return self.ast.appendNodeWithCst(.{
                    .tag = .fn_type,
                    .main_token = fn_tok,
                    .lhs = lhs_op,
                    .rhs = ret_op,
                }, callable_cst);
            },
            .kw_self_type, .ident, .type_ident, .const_ident => {
                if (self.peekKind() == .kw_self_type and
                    self.peekKindNth(1) != .dot and
                    self.peekKindNth(1) != .lbracket)
                {
                    const tok = try self.consumeLeaf(.named_type, .{});
                    const leaf_cst = CstNodeIndex.fromInt(@intCast(self.cst.countNodes() - 1));
                    return self.ast.appendNodeWithCst(.{
                        .tag = .named_type,
                        .main_token = tok,
                    }, leaf_cst);
                }

                // Handle `dyn Trait` / `dyn (A & B)`, or recover retired `any` (`E0454`) and `distinct` (`E0258`):
                if (self.peekKind() == .ident and
                    self.peekKindNth(1) != .dot and
                    (self.peekKindNth(1) == .lparen or TYPE_STARTER_SET.contains(self.peekKindNth(1))))
                {
                    const prefix_lex = self.peekLexemeNth(0);
                    const is_dyn = std.mem.eql(u8, prefix_lex, "dyn");
                    const is_any = !is_dyn and std.mem.eql(u8, prefix_lex, "any");
                    const is_distinct = !is_dyn and !is_any and std.mem.eql(u8, prefix_lex, "distinct");
                    if (is_dyn or is_any or is_distinct) {
                        const mode_cst = try self.startCstNode(.mode_type);
                        self.pushState(.type_parse, mode_cst) catch |err| switch (err) {
                            error.ParseDepthExceeded => {
                                return self.recoverDepthOverflow(mode_cst, TYPE_ARG_STOP_SET, .type_hole);
                            },
                            else => return err,
                        };
                        defer self.popStates(1);

                        var has_mode_err = is_any or is_distinct;
                        const mode_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = has_mode_err });
                        const mode_span = self.getTokenSpan(mode_tok);
                        if (is_any) {
                            try self.emitDiagnosticWithFix(
                                .e0454_invalid_dyn_existential,
                                mode_span,
                                "`any` existential type keyword has been retired (`DR-31` `ADR-31B`); " ++
                                    "write `dyn Trait` behind `&`, `&mut`, or `OwnPtr`",
                                "retired `any` existential keyword; write `dyn`",
                                mode_span,
                                "dyn",
                                "replace `any` with `dyn`",
                            );
                        } else if (is_distinct) {
                            try self.emitDiagnosticWithFix(
                                .e0258_retired_distinct_or_tilde_syntax,
                                mode_span,
                                "`distinct` type syntax has been retired (`DR-31` `ADR-31C`); " ++
                                    "declare a nominal tuple struct `struct Name(T);` instead",
                                "retired `distinct` type prefix",
                                null,
                                null,
                                null,
                            );
                            const inner_ty = try self.parseTypeWithMode(refinement_mode);
                            self.cst.finishNode(mode_cst, .{ .has_error = true });
                            return inner_ty;
                        }

                        var inner_ty: NodeIndex = .none;
                        if (self.peekKind() == .lparen) {
                            const open_paren = try self.consumeLeaf(.token_leaf, .{});
                            inner_ty = try self.parseConstraintExpr(&has_mode_err);
                            try self.expectClosingDelimiter(
                                .rparen,
                                open_paren,
                                &has_mode_err,
                                "expected `)` to close `dyn (…)` trait bound",
                            );
                        } else {
                            try self.flushCarrierTokens();
                            const trait_cst_start = CstNodeIndex.fromInt(@intCast(self.cst.countNodes()));
                            const trait_ast_start = self.ast.countNodes();
                            const first_trait = try self.parsePrimaryType(refinement_mode);
                            if (self.peekKind() == .plus) {
                                has_mode_err = true;
                                const first_plus_tok = self.peekTokenIndexNth(0);
                                _ = try self.precedeNode(
                                    trait_cst_start,
                                    trait_ast_start,
                                    .intersect_bound_type,
                                    first_plus_tok,
                                );
                                var dyn_members: std.ArrayList(u32) = .empty;
                                defer dyn_members.deinit(self.ast.allocator);
                                try dyn_members.append(self.ast.allocator, first_trait.asInt());
                                while (self.peekKind() == .plus) {
                                    const plus_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                                    const plus_span = self.getTokenSpan(plus_tok);
                                    try self.emitDiagnosticWithFix(
                                        .e0256_retired_bound_or_where_syntax,
                                        plus_span,
                                        "`+` trait intersection bound syntax has been retired (`DR-31` `ADR-31B`); " ++
                                            "write `dyn (TraitA & TraitB)` instead",
                                        "retired `+` bound separator; write `dyn (A & B)`",
                                        null,
                                        null,
                                        null,
                                    );
                                    try dyn_members.append(
                                        self.ast.allocator,
                                        (try self.parsePrimaryType(refinement_mode)).asInt(),
                                    );
                                }
                                self.cst.finishNode(trait_cst_start, .{ .has_error = true });
                                const dyn_extra = try self.ast.appendExtraSlice(dyn_members.items);
                                inner_ty = try self.ast.appendNodeWithCst(.{
                                    .tag = .intersect_bound_type,
                                    .main_token = first_plus_tok,
                                    .lhs = PackedOperand.initExtra(dyn_extra),
                                    .rhs = .{ .tag = .extra, .payload = @intCast(dyn_members.items.len) },
                                }, trait_cst_start);
                            } else {
                                inner_ty = first_trait;
                            }
                        }

                        self.cst.finishNode(mode_cst, .{ .has_error = has_mode_err });
                        return self.ast.appendNodeWithCst(.{
                            .tag = .mode_type,
                            .main_token = mode_tok,
                            .lhs = PackedOperand.initNode(inner_ty),
                        }, mode_cst);
                    }
                }

                return self.parseNamedOrGenericType();
            },
            else => {
                if (self.isRecoveredHashSoaAt(0)) {
                    return self.parseSoaModeType();
                }
                if (isIdentOrModuleSegment(self.peekKind()) and self.peekKindNth(1) == .dot) {
                    return self.parseNamedOrGenericType();
                }
                const err_tok = self.peekTokenIndexNth(0);
                try self.emitUnexpectedToken(
                    err_tok,
                    "expected type expression",
                    "unexpected token in type position",
                );
                const hole_cst = try self.startCstNode(.invalid_parse_subtree);
                if (!TYPE_ARG_STOP_SET.contains(self.peekKind()) and !isClosingDelimiter(self.peekKind())) {
                    _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                }
                self.cst.finishNode(hole_cst, .{ .has_error = true });
                return self.ast.appendNodeWithCst(.{
                    .tag = .type_hole,
                    .main_token = err_tok,
                }, hole_cst);
            },
        }
    }

    /// Parses a qualified/generic nominal `Type` (`{ (IDENT | "async") "." } TYPE_IDENT [TypeArgs] {"." TYPE_IDENT}`).
    fn parseNamedOrGenericType(self: *Parser) anyerror!NodeIndex {
        const named_cst = try self.startCstNode(.named_type);
        var has_err = false;
        var first_tok = self.peekTokenIndexNth(0);

        if (self.peekKind() == .kw_self_type) {
            first_tok = try self.consumeLeaf(.token_leaf, .{});
        } else {
            // Consume optional leading `(ident | keyword | prim_type) .` module path segments:
            while (isIdentOrModuleSegment(self.peekKind()) and self.peekKindNth(1) == .dot) {
                _ = try self.consumeLeaf(.token_leaf, .{});
                _ = try self.consumeLeaf(.token_leaf, .{});
            }

            // Consume the type identifier segment (requiring `.type_ident` `PascalCase`):
            first_tok = try self.expectIdentifierRefWithCasing(
                .type_ident,
                .pascal_case,
                &has_err,
                "expected `PascalCase` type name",
            );
        }

        var arg_nodes: std.ArrayList(u32) = .empty;
        defer arg_nodes.deinit(self.ast.allocator);
        var has_generic_args = false;

        while (true) {
            if (self.peekKind() == .lbracket) {
                has_generic_args = true;
                try self.parseTypeArgs(&arg_nodes, &has_err);
            }
            if (self.peekKind() == .dot and isIdentifierKind(self.peekKindNth(1)) and
                self.peekKindNth(2) != .lparen)
            {
                _ = try self.consumeLeaf(.token_leaf, .{});
                _ = try self.expectIdentifierRefWithCasing(
                    .type_ident,
                    .pascal_case,
                    &has_err,
                    "expected `PascalCase` associated type name after `.`",
                );
                continue;
            }
            break;
        }
        self.cst.finishNode(named_cst, .{ .has_error = has_err });

        if (has_generic_args) {
            var lhs_op: PackedOperand = .NONE;
            var rhs_op: PackedOperand = .NONE;
            if (arg_nodes.items.len > 0) {
                lhs_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(arg_nodes.items));
                rhs_op = .{ .tag = .extra, .payload = @intCast(arg_nodes.items.len) };
            }
            return self.ast.appendNodeWithCst(.{
                .tag = .generic_type,
                .main_token = first_tok,
                .lhs = lhs_op,
                .rhs = rhs_op,
            }, named_cst);
        }
        return self.ast.appendNodeWithCst(.{
            .tag = .named_type,
            .main_token = first_tok,
        }, named_cst);
    }

    /// Parses `TypeArgs = "[" TypeOrConstArg { "," TypeOrConstArg } [ "," ] "]" ;`.
    fn parseTypeArgs(
        self: *Parser,
        arg_nodes: *std.ArrayList(u32),
        has_error: *bool,
    ) anyerror!void {
        const args_cst = try self.startCstNode(.type_args);
        self.pushState(.type_parse, args_cst) catch |err| switch (err) {
            error.ParseDepthExceeded => {
                _ = try self.recoverDepthOverflow(args_cst, TYPE_ARG_STOP_SET, .type_hole);
                has_error.* = true;
                return;
            },
            else => return err,
        };
        defer self.popStates(1);

        const saved_cond_header = self.is_in_cond_header;
        const saved_lhs_place = self.is_in_lhs_place;
        self.is_in_cond_header = false;
        self.is_in_lhs_place = false;
        defer {
            self.is_in_cond_header = saved_cond_header;
            self.is_in_lhs_place = saved_lhs_place;
        }

        const open_bracket = try self.consumeLeaf(.token_leaf, .{});
        while (self.peekKind() != .rbracket and
            self.peekKind() != .rbrace and
            self.peekKind() != .semi and
            self.peekKind() != .eof)
        {
            const loop_start = self.cursor;
            if (self.peekKind() == .kw_const) {
                _ = try self.consumeLeaf(.token_leaf, .{});
                try arg_nodes.append(self.ast.allocator, (try self.parseExpr(false)).asInt());
            } else if (isIdentifierKind(self.peekKind()) and
                (self.peekKindNth(1) == .eq or self.peekKindNth(1) == .colon))
            {
                const assoc_cst = try self.startCstNode(.assoc_type_arg);
                var has_assoc_err = false;
                const assoc_tok = try self.expectIdentifierRefWithCasing(
                    .type_ident,
                    .pascal_case,
                    &has_assoc_err,
                    "expected `PascalCase` associated type name inside `[…]`",
                );
                const sep_kind = self.peekKind();
                const sep_tok = try self.consumeLeaf(.token_leaf, .{});
                const rhs_node = if (sep_kind == .eq)
                    try self.parseType()
                else
                    try self.parseConstraintExpr(&has_assoc_err);
                if (has_assoc_err) has_error.* = true;
                self.cst.finishNode(assoc_cst, .{ .has_error = has_assoc_err });
                const assoc_node = try self.ast.appendNodeWithCst(.{
                    .tag = .assoc_type_arg,
                    .main_token = sep_tok,
                    .lhs = PackedOperand.initToken(assoc_tok),
                    .rhs = PackedOperand.initNode(rhs_node),
                }, assoc_cst);
                try arg_nodes.append(self.ast.allocator, assoc_node.asInt());
            } else if (self.isTypeStart(0)) {
                try arg_nodes.append(self.ast.allocator, (try self.parseType()).asInt());
            } else {
                try arg_nodes.append(self.ast.allocator, (try self.parseExpr(false)).asInt());
            }

            if (self.peekKind() == .comma) {
                _ = try self.consumeLeaf(.token_leaf, .{});
            } else {
                break;
            }
            if (self.cursor == loop_start) break;
        }
        try self.expectClosingDelimiter(
            .rbracket,
            open_bracket,
            has_error,
            "expected `]` to close generic type argument list",
        );
        self.cst.finishNode(args_cst, .{ .has_error = has_error.* });
    }

    /// Parses `Block = "{" { Stmt } [ TailExpr ] "}" ;` (`DR-03` Section 5.4 Part 6).
    pub fn parseBlock(self: *Parser) anyerror!NodeIndex {
        const block_cst = try self.startCstNode(.block);
        return self.parseBlockWithCst(block_cst, false);
    }

    /// Parses a `Block` body into an already-opened `block_cst` CST node (supporting leading `{ Attribute }`).
    fn parseBlockWithCst(self: *Parser, block_cst: CstNodeIndex, has_initial_err: bool) anyerror!NodeIndex {
        self.item_depth += 1;
        defer self.item_depth -= 1;
        const saved_cond_header = self.is_in_cond_header;
        const saved_lhs_place = self.is_in_lhs_place;
        const saved_with_val = self.is_in_with_binding_val;
        self.is_in_cond_header = false;
        self.is_in_lhs_place = false;
        self.is_in_with_binding_val = false;
        defer {
            self.is_in_cond_header = saved_cond_header;
            self.is_in_lhs_place = saved_lhs_place;
            self.is_in_with_binding_val = saved_with_val;
        }

        self.pushState(.block_stmt_loop, block_cst) catch |err| switch (err) {
            error.ParseDepthExceeded => {
                return self.recoverDepthOverflow(block_cst, BLOCK_STMT_STOP_SET, .expr_hole);
            },
            else => return err,
        };
        defer self.popStates(1);

        var has_error = has_initial_err;
        const open_brace = if (self.peekKind() == .lbrace)
            try self.consumeLeaf(.token_leaf, .{})
        else
            try self.expectToken(
                .lbrace,
                &has_error,
                "expected `{` to start block",
                "expected `{` here",
            );

        var stmt_indices: std.ArrayList(u32) = .empty;
        defer stmt_indices.deinit(self.ast.allocator);
        var tail_expr_op: PackedOperand = .NONE;

        while (self.peekKind() != .rbrace and self.peekKind() != .eof) {
            const loop_start = self.cursor;
            self.is_recovering_depth_overflow = false;
            if (self.peekKind() == .semi) {
                const empty_cst = try self.startCstNode(.empty_stmt);
                const semi_tok = try self.consumeLeaf(.token_leaf, .{});
                self.cst.finishNode(empty_cst, .{});
                const semi_span = self.getTokenSpan(semi_tok);
                try self.recordOrEmitParserLintCandidate(.{
                    .rule_id = .non_idiomatic_syntax,
                    .fix_kind = 11,
                    .start_byte = semi_span.start_byte,
                    .end_byte = semi_span.end_byte,
                    .node_or_tok = empty_cst.asInt(),
                });
                continue;
            }

            var is_tail = false;
            const stmt_node = try self.parseStmt(&is_tail);
            if (is_tail) {
                tail_expr_op = PackedOperand.initNode(stmt_node);
                break;
            }
            try stmt_indices.append(self.ast.allocator, stmt_node.asInt());

            if (self.cursor == loop_start and self.peekKind() != .rbrace and self.peekKind() != .eof) {
                _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
            }
        }

        try self.expectClosingDelimiter(
            .rbrace,
            open_brace,
            &has_error,
            "expected `}` to close block",
        );
        self.cst.finishNode(block_cst, .{ .has_error = has_error });

        var lhs_op: PackedOperand = .NONE;
        if (stmt_indices.items.len > 0) {
            lhs_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(stmt_indices.items));
        }
        self.has_last_expr_block_body = true;
        return self.ast.appendNodeWithCst(.{
            .tag = .block,
            .main_token = open_brace,
            .lhs = lhs_op,
            .rhs = tail_expr_op,
        }, block_cst);
    }

    /// Returns `true` if `node_id` is a block-bodied expression (`.if_expr` iff its `then` arm is `.block`).
    fn isBlockBodiedExprNode(self: *const Parser, node_id: NodeIndex) bool {
        if (node_id.isNone() or node_id.asInt() >= self.ast.countNodes()) return false;
        const node = self.ast.getNode(node_id);
        if (node.tag == .if_expr) {
            const then_id: NodeIndex = switch (node.rhs.tag) {
                .node => NodeIndex.fromInt(node.rhs.payload),
                .extra => if (node.rhs.payload < self.ast.extra_data.items.len)
                    NodeIndex.fromInt(self.ast.extra_data.items[node.rhs.payload])
                else
                    .none,
                else => .none,
            };
            if (then_id.isNone() or then_id.asInt() >= self.ast.countNodes()) return false;
            return self.ast.getNode(then_id).tag == .block;
        }
        return isBlockBodiedAstTag(node.tag);
    }

    /// Advances `lookahead` past a single `@attr[(…)]` or foreign `@[…]` / `@(…)` prefix.
    fn skipOneAttributeLookahead(self: *const Parser, lookahead: *usize, steps: *usize) bool {
        lookahead.* += 1;
        const head_kind = self.peekKindNth(lookahead.*);
        if (head_kind == .lbracket or head_kind == .lparen) {
            const open_kind = head_kind;
            const close_kind: TokenKind = if (open_kind == .lbracket) .rbracket else .rparen;
            var group_depth: u32 = 1;
            lookahead.* += 1;
            while (steps.* < 256 and group_depth > 0) : (steps.* += 1) {
                const inner_kind = self.peekKindNth(lookahead.*);
                if (inner_kind == .eof) return false;
                if (inner_kind == open_kind) {
                    group_depth += 1;
                } else if (inner_kind == close_kind) {
                    group_depth -= 1;
                }
                lookahead.* += 1;
            }
            return group_depth == 0;
        }
        if (!isIdentifierKind(head_kind) and !isKeywordKind(head_kind)) return false;
        lookahead.* += 1;
        if (self.peekKindNth(lookahead.*) == .lbracket) return false;
        if (self.peekKindNth(lookahead.*) == .lparen) {
            var paren_depth: u32 = 1;
            lookahead.* += 1;
            while (steps.* < 256 and paren_depth > 0) : (steps.* += 1) {
                const inner_kind = self.peekKindNth(lookahead.*);
                if (inner_kind == .eof) return false;
                if (inner_kind == .lparen) {
                    paren_depth += 1;
                } else if (inner_kind == .rparen) {
                    paren_depth -= 1;
                }
                lookahead.* += 1;
            }
            if (paren_depth != 0) return false;
        }
        return true;
    }

    /// Returns `true` if `@` at `peek(0)` starts an `@attribute` prefix on a local declaration/statement (`DR-25`).
    fn isLeadingStmtAttribute(self: *const Parser) bool {
        const first_head_kind = self.peekKindNth(1);
        const is_known_stmt_attr = (isIdentifierKind(first_head_kind) or isKeywordKind(first_head_kind)) and
            isKnownStmtOrBlockAttrName(self.getTokenLexeme(self.peekTokenIndexNth(1)));

        var lookahead: usize = 0;
        var steps: usize = 0;
        while (steps < 256 and self.peekKindNth(lookahead) == .at) : (steps += 1) {
            if (!self.skipOneAttributeLookahead(&lookahead, &steps)) return false;
        }
        if (lookahead == 0) return false;

        const landing_kind = self.peekKindNth(lookahead);
        if (is_known_stmt_attr) {
            return switch (landing_kind) {
                .semi, .rbrace, .rparen, .rbracket, .comma, .eof => false,
                else => true,
            };
        }

        return switch (landing_kind) {
            .kw_let,
            .kw_var,
            .kw_const,
            .kw_type,
            .kw_struct,
            .kw_enum,
            .kw_union,
            .kw_bit_field,
            .kw_fn,
            .kw_extern,
            .kw_use,
            .kw_defer,
            .kw_errdefer,
            .kw_return,
            .kw_break,
            .kw_continue,
            .kw_yield,
            .kw_for,
            .kw_while,
            .kw_loop,
            .kw_if,
            .kw_match,
            .kw_with,
            .kw_comptime,
            .kw_unsafe,
            .kw_async,
            .caret,
            .lbrace,
            => true,
            .ident => self.peekKindNth(lookahead + 1) == .colon or self.isRetiredModDeclAt(lookahead),
            else => false,
        };
    }

    /// Returns `true` if `@` at `peek(0)` precedes a block-local `Item` declaration rather than a `Stmt`.
    fn isLeadingItemAttributeInBlock(self: *const Parser) bool {
        var lookahead: usize = 0;
        var steps: usize = 0;
        while (steps < 256 and self.peekKindNth(lookahead) == .at) : (steps += 1) {
            if (!self.skipOneAttributeLookahead(&lookahead, &steps)) return false;
        }
        return switch (self.peekKindNth(lookahead)) {
            .kw_const, .kw_type, .kw_struct, .kw_enum, .kw_union, .kw_bit_field, .kw_fn, .kw_extern, .kw_use => true,
            .kw_comptime => self.peekKindNth(lookahead + 1) == .kw_fn,
            .ident => self.isRetiredModDeclAt(lookahead),
            else => false,
        };
    }

    /// Parses a single `Stmt` or `TailExpr` inside a `Block`.
    fn parseStmt(self: *Parser, is_tail_out: *bool) anyerror!NodeIndex {
        is_tail_out.* = false;

        // Check for `@attr` annotations on a local declaration/statement (excluding `@intrinsic` calls):
        if (self.peekKind() == .at and self.isLeadingStmtAttribute()) {
            if (self.isLeadingItemAttributeInBlock()) {
                return self.parseItem();
            }
            const decl_cst = try self.startCstNode(.local_decl_stmt);
            var has_attr_err = false;
            try self.parseAttributes(&has_attr_err);
            const saved_allow_stmt = self.is_allowing_non_canonical_case;
            if (self.hasAllowNonCanonicalCaseAttr(decl_cst)) {
                self.is_allowing_non_canonical_case = true;
            }
            defer self.is_allowing_non_canonical_case = saved_allow_stmt;
            if (self.peekKind() == .kw_let or self.peekKind() == .kw_var) {
                return self.parseLocalDeclStmtWithCst(decl_cst, has_attr_err);
            }
            const inner_stmt = try self.parseStmt(is_tail_out);
            self.cst.finishNode(decl_cst, .{ .has_error = has_attr_err });
            if (!inner_stmt.isNone() and inner_stmt.asInt() < self.ast.ast_to_cst.items.len) {
                self.ast.ast_to_cst.items[inner_stmt.asInt()] = decl_cst;
            }
            return inner_stmt;
        }

        if (self.is_in_fmt_hole_wrapper and self.isBareWalrusAt(0)) {
            const bare_walrus = try self.parseBareWalrusExpr();
            if (self.peekKind() == .semi) {
                _ = try self.consumeLeaf(.token_leaf, .{});
            } else if (self.peekKind() == .rbrace or self.peekKind() == .eof) {
                is_tail_out.* = true;
            }
            return bare_walrus;
        }

        switch (self.peekKind()) {
            .kw_let, .kw_var => {
                const decl_cst = try self.startCstNode(.local_decl_stmt);
                return self.parseLocalDeclStmtWithCst(decl_cst, false);
            },
            .kw_defer, .kw_errdefer => return self.parseDeferStmt(),
            .kw_return => return self.parseReturnStmt(),
            .kw_yield => return self.parseYieldStmt(),
            .kw_break => return self.parseBreakStmt(),
            .kw_continue => return self.parseContinueStmt(),
            .kw_comptime => {
                if (self.peekKindNth(1) == .kw_fn) {
                    return self.parseItem();
                }
            },
            .kw_const,
            .kw_type,
            .kw_struct,
            .kw_enum,
            .kw_union,
            .kw_bit_field,
            .kw_fn,
            .kw_extern,
            .kw_use,
            => {
                return self.parseItem();
            },
            .ident => {
                if (self.isRetiredModDeclAt(0)) {
                    return self.parseItem();
                }
                if (std.mem.eql(u8, self.peekLexemeNth(0), "static") and
                    (self.peekKindNth(1) == .kw_mut or
                        (isIdentifierKind(self.peekKindNth(1)) and
                            (self.peekKindNth(2) == .colon or self.peekKindNth(2) == .eq))))
                {
                    return self.parseItem();
                }
                if (self.isRecoveredElifBranchStart()) {
                    const recovered_if = try self.parseRecoveredElifExpr(true, .top);
                    if (self.peekKind() == .rbrace or self.peekKind() == .eof) {
                        is_tail_out.* = true;
                    }
                    return recovered_if;
                }
            },
            else => {},
        }

        // Expression, Assignment (`Expr AssignOp Expr ";"`), or `TailExpr`:
        try self.flushCarrierTokens();
        const stmt_first_tok = self.peekTokenIndexNth(0);
        const stmt_cst_start = CstNodeIndex.fromInt(@intCast(self.cst.countNodes()));
        const stmt_ast_start = self.ast.countNodes();

        self.has_last_expr_block_body = false;
        const saved_stmt_lhs = self.is_in_stmt_lhs;
        const saved_lhs_place = self.is_in_lhs_place;
        self.is_in_stmt_lhs = true;
        self.is_in_lhs_place = true;
        const expr_node = blk_stmt_expr: {
            defer {
                self.is_in_stmt_lhs = saved_stmt_lhs;
                self.is_in_lhs_place = saved_lhs_place;
            }
            break :blk_stmt_expr try self.parseExpr(true);
        };
        const expr_tag = self.ast.getNode(expr_node).tag;
        const is_block_bodied = self.has_last_expr_block_body or self.isBlockBodiedExprNode(expr_node);

        if (isAssignOp(self.peekKind())) {
            const op_tok = self.peekTokenIndexNth(0);
            const op_kind = self.peekKind();
            _ = try self.precedeNode(stmt_cst_start, stmt_ast_start, .assign_stmt, op_tok);
            _ = try self.consumeLeaf(.token_leaf, .{});
            const rhs_expr = try self.parseExpr(true);
            var has_assign_err = false;
            if (op_kind == .eq and
                expr_tag != .wildcard_pat and
                (expr_tag == .tuple_lit or expr_tag == .array_lit or expr_tag == .struct_lit))
            {
                var has_lhs_hole = false;
                const bound_leaves = self.countBoundAssignPlaceLeaves(expr_node, &has_lhs_hole, 0);
                if (!has_lhs_hole and bound_leaves == 0) {
                    has_assign_err = true;
                    const lhs_start = self.getTokenSpan(stmt_first_tok).start_byte;
                    const op_end = self.getTokenSpan(op_tok).end_byte;
                    const discard_span = Span.init(self.file_id, lhs_start, op_end);
                    const has_lhs_cmt = hasCommentMarkerInSlice(self.source, lhs_start, op_end);
                    try self.emitDiagnosticWithFix(
                        .e0235_all_wildcard_destructuring_assign,
                        discard_span,
                        "all-wildcard destructuring assignment binds zero places (`ADR-23E`); write bare `_ = expr;` instead",
                        "destructuring assignment must bind at least one mutable place",
                        discard_span,
                        if (has_lhs_cmt) null else "_ =",
                        "replace all-wildcard destructuring target with `_ =`",
                    );
                }
            }
            if (self.peekKind() == .semi) {
                _ = try self.consumeLeaf(.token_leaf, .{});
            } else {
                has_assign_err = true;
                try self.emitUnexpectedToken(
                    self.peekTokenIndexNth(0),
                    "expected `;` after assignment statement",
                    "expected `;` here",
                );
            }
            self.cst.finishNode(stmt_cst_start, .{ .has_error = has_assign_err });
            return self.ast.appendNodeWithCst(.{
                .tag = .assign_stmt,
                .main_token = op_tok,
                .lhs = PackedOperand.initNode(expr_node),
                .rhs = PackedOperand.initNode(rhs_expr),
            }, stmt_cst_start);
        }

        if (self.peekKind() == .semi) {
            const main_tok = self.ast.getNode(expr_node).main_token;
            _ = try self.precedeNode(stmt_cst_start, stmt_ast_start, .expr_stmt, main_tok);
            _ = try self.consumeLeaf(.token_leaf, .{});
            self.cst.finishNode(stmt_cst_start, .{});
            return expr_node;
        }

        if (self.peekKind() == .rbrace or self.peekKind() == .eof) {
            is_tail_out.* = true;
            return expr_node;
        }

        if (is_block_bodied or expr_tag == .expr_hole or
            expr_tag == .incomplete_member_access or expr_tag == .incomplete_call)
        {
            if (is_block_bodied and
                (self.peekKind() == .lparen or self.peekKind() == .lbracket) and
                !self.peekNth(0).flags.has_leading_newline)
            {
                const expr_start_byte = self.getTokenSpan(stmt_first_tok).start_byte;
                const brace_end_byte = self.prevNonCarrierTokenEndByte(expr_start_byte);
                const trail_tok = self.peekTokenIndexNth(0);
                const is_call = self.peekKind() == .lparen;
                const chained_node = if (is_call)
                    try self.parseCallPostfix(expr_node, stmt_cst_start, stmt_ast_start, true)
                else
                    try self.parseBracketPostfix(expr_node, stmt_cst_start, stmt_ast_start, true);
                const opt_fix = if (self.diagnostic_sink) |sink|
                    (if (expr_start_byte < brace_end_byte and
                        @as(usize, brace_end_byte) <= self.source.len and
                        !hasCommentMarkerInSlice(self.source, expr_start_byte, brace_end_byte))
                        try std.fmt.allocPrint(
                            sink.arena.asAllocator(),
                            "({s})",
                            .{self.source[expr_start_byte..brace_end_byte]},
                        )
                    else
                        null)
                else
                    null;
                try self.emitDiagnosticWithFix(
                    .e0243_braced_stmt_trailing_call_or_index,
                    self.getTokenSpan(trail_tok),
                    "braced control-flow statement terminates at `}` (`DR-26`); wrap in parentheses `(…)` to call or index its result",
                    if (is_call)
                        "trailing `(…)` call after braced statement requires outer `(…)` parentheses"
                    else
                        "trailing `[…]` index after braced statement requires outer `(…)` parentheses",
                    Span.init(self.file_id, expr_start_byte, brace_end_byte),
                    opt_fix,
                    "wrap braced expression in parentheses",
                );
                if (self.peekKind() == .semi) {
                    const main_tok = self.ast.getNode(chained_node).main_token;
                    _ = try self.precedeNode(stmt_cst_start, stmt_ast_start, .expr_stmt, main_tok);
                    _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                    self.cst.finishNode(stmt_cst_start, .{ .has_error = true });
                } else if (self.peekKind() == .rbrace or self.peekKind() == .eof) {
                    is_tail_out.* = true;
                }
                return chained_node;
            }
            return expr_node;
        }

        // Missing `;` after non-block expression statement:
        try self.emitUnexpectedToken(
            self.peekTokenIndexNth(0),
            "expected `;` after expression statement",
            "expected `;` here",
        );
        const main_tok = self.ast.getNode(expr_node).main_token;
        _ = try self.precedeNode(stmt_cst_start, stmt_ast_start, .expr_stmt, main_tok);
        try self.skipToRecoveryAnchor(BLOCK_STMT_CONSUME_SET, BLOCK_STMT_STOP_SET, false);
        self.cst.finishNode(stmt_cst_start, .{ .has_error = true });
        return expr_node;
    }

    /// Parses `LocalDeclStmt = ("let" | "var") Pattern [":" Type] ["=" Expr] ";" ;` (`ADR-22B`, `DR-32`).
    fn parseLocalDeclStmtWithCst(
        self: *Parser,
        decl_cst: CstNodeIndex,
        has_initial_err: bool,
    ) anyerror!NodeIndex {
        self.pushState(.local_decl_init, decl_cst) catch |err| switch (err) {
            error.ParseDepthExceeded => {
                return self.recoverDepthOverflow(decl_cst, BLOCK_STMT_STOP_SET, .stmt_hole);
            },
            else => return err,
        };
        defer self.popStates(1);

        var has_error = has_initial_err;
        const kw_tok = try self.consumeLeaf(.local_decl_introducer, .{});
        if (self.peekKind() == .kw_mut) {
            has_error = true;
            const mut_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            const intro_span = Span.init(
                self.file_id,
                self.getTokenSpan(kw_tok).start_byte,
                self.getTokenSpan(mut_tok).end_byte,
            );
            try self.emitDiagnosticWithFix(
                .e0221_retired_mutability_or_param_mode,
                intro_span,
                "`let mut` / `var mut` has been retired (`ADR-22B`); write `var` for mutable local bindings",
                "retired `mut` local binding introducer",
                intro_span,
                "var",
                "replace with `var`",
            );
        }

        const pat_node = try self.parsePattern(true);
        const pat_end_ast = self.ast.countNodes();

        var has_type_ann = false;
        var rhs_op: PackedOperand = .NONE;
        if (self.peekKind() == .colon) {
            has_type_ann = true;
            _ = try self.consumeLeaf(.token_leaf, .{});
            rhs_op = PackedOperand.initNode(try self.parseType());
        } else if (!pat_node.isNone() and
            self.ast.getNode(pat_node).tag == .bind_pat and
            self.isUnambiguousMissingColonTypeStart(false))
        {
            has_error = true;
            has_type_ann = true;
            try self.emitMissingColonBeforeType(self.ast.getNode(pat_node).main_token);
            rhs_op = PackedOperand.initNode(try self.parseType());
        }

        if (self.peekKind() == .colon_eq) {
            const walrus_tok = try self.consumeLeaf(.token_leaf, .{});
            try self.emitWalrusPositionError(
                self.getTokenSpan(walrus_tok),
                "`:=` is reserved for parenthesized `(x := expr)` condition bindings",
                "use `=` for local `let` / `var` declarations, or wrap `(x := expr)` inside an `if` or `while` header",
            );
            _ = try self.parseExpr(true);
            if (self.peekKind() == .semi) {
                _ = try self.consumeLeaf(.token_leaf, .{});
            } else {
                try self.skipToRecoveryAnchor(BLOCK_STMT_CONSUME_SET, LOCAL_INIT_STOP_SET, false);
            }
            self.cst.finishNode(decl_cst, .{ .has_error = true });
            return self.ast.appendNodeWithCst(.{
                .tag = .stmt_hole,
                .main_token = walrus_tok,
            }, decl_cst);
        }

        var opt_eq_tok: ?TokenIndex = null;
        var init_expr: NodeIndex = .none;
        var has_let_else = false;
        if (self.peekKind() == .eq) {
            opt_eq_tok = try self.consumeLeaf(.token_leaf, .{});
            init_expr = if (self.is_in_fmt_hole_wrapper and self.isBareWalrusAt(0))
                try self.parseBareWalrusExpr()
            else
                try self.parseExpr(true);
            rhs_op = PackedOperand.initNode(init_expr);

            if (self.peekKind() == .kw_else) {
                has_let_else = true;
                has_error = true;
                const else_cst = try self.startCstNode(.else_branch);
                const else_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                _ = try self.parseBlock();
                self.cst.finishNode(else_cst, .{ .has_error = true });
                const end_byte = self.prevNonCarrierTokenEndByte(self.getTokenSpan(else_tok).end_byte);
                try self.emitDiagnosticWithFix(
                    .e0263_retired_let_else_stmt,
                    Span.init(self.file_id, self.getTokenSpan(kw_tok).start_byte, end_byte),
                    "`let … else` has been retired (`DR-32`); use `orelse`, `catch`, or `if expr is not Pattern { … }` instead",
                    "retired `else { … }` diverging branch on local declaration",
                    null,
                    null,
                    null,
                );
            }
        }

        if (self.peekKind() == .semi) {
            _ = try self.consumeLeaf(.token_leaf, .{});
        } else {
            has_error = true;
            try self.emitUnexpectedToken(
                self.peekTokenIndexNth(0),
                "expected `;` after local variable declaration",
                "expected `;` here",
            );
            try self.skipToRecoveryAnchor(BLOCK_STMT_CONSUME_SET, LOCAL_INIT_STOP_SET, false);
        }

        if (!has_error and !has_let_else and !pat_node.isNone()) {
            var has_pat_hole = false;
            const bound_count = self.countBoundPatternIdents(pat_node, pat_end_ast, &has_pat_hole, 0);
            if (!has_pat_hole and bound_count == 0) {
                has_error = true;
                const kw_span = self.getTokenSpan(kw_tok);
                const last_decl_tok = if (self.cursor > 0) TokenIndex.fromInt(self.cursor - 1) else kw_tok;
                const decl_end_byte = self.getTokenSpan(last_decl_tok).end_byte;
                const diag_end_byte = if (opt_eq_tok) |eq_t|
                    self.getTokenSpan(eq_t).end_byte
                else
                    decl_end_byte;
                const diag_span = Span.init(self.file_id, kw_span.start_byte, diag_end_byte);

                const pat_tag = self.ast.getNode(pat_node).tag;
                const is_non_nominal_discard_pat = pat_tag == .wildcard_pat or
                    pat_tag == .tuple_pat or
                    pat_tag == .slice_pat;
                if (!has_type_ann and is_non_nominal_discard_pat and opt_eq_tok != null and !init_expr.isNone()) {
                    const eq_start = self.getTokenSpan(opt_eq_tok.?).start_byte;
                    const has_decl_cmt = hasCommentMarkerInSlice(self.source, kw_span.start_byte, eq_start);
                    try self.emitDiagnosticWithFix(
                        .e0234_non_binding_wildcard_let_var,
                        diag_span,
                        "non-binding `let _ = …;` / `var _ = …;` has been retired (`ADR-23E`); write bare `_ = expr;` instead",
                        "retired non-binding wildcard declaration",
                        Span.init(self.file_id, kw_span.start_byte, eq_start),
                        if (has_decl_cmt) null else "_ ",
                        "replace `let _ =` / `var _ =` with bare `_ =`",
                    );
                } else if (self.diagnostic_sink) |sink| {
                    const arena_alloc = sink.arena.asAllocator();
                    const labels = try arena_alloc.alloc(LabeledSpan, 1);
                    labels[0] = .{
                        .span = diag_span,
                        .label = "wildcard pattern binds zero variables; use `_name` for an intentionally unused typed binding or bare `_ = expr;`",
                        .style = .primary,
                    };
                    if (self.interner) |str_interner| {
                        const pat_cst = self.ast.getCstOrigin(pat_node);
                        const pat_tok = if (!pat_cst.isNone() and pat_cst.asInt() < self.cst.countNodes())
                            self.cst.getNode(pat_cst).token
                        else
                            self.ast.getNode(pat_node).main_token;
                        const pat_span = self.getTokenSpan(pat_tok);
                        const edits = try arena_alloc.alloc(TextEdit, 1);
                        edits[0] = .{
                            .file_id = self.file_id,
                            .start_byte = pat_span.start_byte,
                            .end_byte = pat_span.end_byte,
                            .replacement_id = try str_interner.intern("_<name>"),
                        };
                        const fixes = try arena_alloc.alloc(SuggestedFix, 1);
                        fixes[0] = .{
                            .message = "bind to an underscore-prefixed identifier `_<name>` or remove the type annotation and write `_ = expr;`",
                            .applicability = .has_placeholders,
                            .priority = .syntax_canonicalization,
                            .edits = edits,
                        };
                        try sink.emit(.{
                            .code = .e0234_non_binding_wildcard_let_var,
                            .severity = .err,
                            .primary_span = diag_span,
                            .message = "non-binding wildcard `let` / `var` declaration is forbidden (`ADR-23E`)",
                            .labels = labels,
                            .suggestions = fixes,
                        });
                    } else {
                        try sink.emit(.{
                            .code = .e0234_non_binding_wildcard_let_var,
                            .severity = .err,
                            .primary_span = diag_span,
                            .message = "non-binding wildcard `let` / `var` declaration is forbidden (`ADR-23E`)",
                            .labels = labels,
                        });
                    }
                }
            }
        }

        self.cst.finishNode(decl_cst, .{ .has_error = has_error });
        return self.ast.appendNodeWithCst(.{
            .tag = .local_var_decl,
            .main_token = kw_tok,
            .lhs = PackedOperand.initNode(pat_node),
            .rhs = rhs_op,
        }, decl_cst);
    }

    /// Parses `DeferStmt = "defer" (Block | SimpleCleanupStmt ";") | "errdefer" ["|" IDENT "|"] (Block | SimpleCleanupStmt ";")` (`ADR-32C`).
    fn parseDeferStmt(self: *Parser) anyerror!NodeIndex {
        const defer_cst = try self.startCstNode(.defer_stmt);
        var has_error = false;
        const is_errdefer = self.peekKind() == .kw_errdefer;
        const kw_tok = try self.consumeLeaf(.defer_introducer, .{});

        var capture_op: PackedOperand = .NONE;
        if (is_errdefer and self.peekKind() == .pipe) {
            _ = try self.consumeLeaf(.token_leaf, .{});
            if (self.peekKind() == .kw_var or
                self.peekKind() == .amp or
                self.peekKind() == .kw_mut or
                self.peekKind() == .kw_own or
                self.isRetiredRefPatAt(0))
            {
                has_error = true;
                const first_mod = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                var last_mod = first_mod;
                if (self.peekKind() == .kw_mut) {
                    last_mod = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                }
                const mod_start = self.getTokenSpan(first_mod).start_byte;
                const mod_end = self.getTokenSpan(last_mod).end_byte;
                var del_end = mod_end;
                if (@as(usize, del_end) < self.source.len and self.source[del_end] == ' ') {
                    del_end += 1;
                }
                try self.emitDiagnosticWithFix(
                    .e0459_invalid_error_capture_or_for_own,
                    Span.init(self.file_id, mod_start, mod_end),
                    "`errdefer` error capture is strictly read-only (`DR-32`); modifiers (`var`, `&`, `&mut`, `own`) are forbidden",
                    "invalid modifier on `errdefer` capture; write `errdefer |err|`",
                    Span.init(self.file_id, mod_start, del_end),
                    "",
                    "remove modifier from `errdefer` capture",
                );
            }
            const cap_tok = if (self.peekKind() == .underscore)
                try self.consumeLeaf(.token_leaf, .{})
            else blk_cap: {
                const parsed_cap = try self.expectIdentifierWithCasing(
                    .ident,
                    .snake_case,
                    &has_error,
                    "expected `snake_case` error capture identifier inside `|…|`",
                );
                if (!has_error) try self.checkSingleCharBinding(parsed_cap, 3);
                break :blk_cap parsed_cap;
            };
            capture_op = PackedOperand.initToken(cap_tok);
            _ = try self.expectToken(
                .pipe,
                &has_error,
                "expected closing `|` after `errdefer` capture identifier",
                "expected `|` here",
            );
        }

        var body_node: NodeIndex = .none;
        if (self.peekKind() == .lbrace) {
            body_node = try self.parseBlock();
            if (self.peekKind() == .semi) {
                _ = try self.consumeLeaf(.token_leaf, .{});
            }
        } else {
            const is_forbidden_braceless = switch (self.peekKind()) {
                .kw_if,
                .kw_match,
                .kw_for,
                .kw_while,
                .kw_loop,
                .kw_with,
                .kw_return,
                .kw_break,
                .kw_continue,
                .kw_yield,
                .kw_let,
                .kw_var,
                .kw_defer,
                .kw_errdefer,
                .caret,
                => true,
                else => false,
            };
            if (is_forbidden_braceless) {
                has_error = true;
                try self.emitUnexpectedToken(
                    self.peekTokenIndexNth(0),
                    "control-flow and declaration statements require a braced `defer { … }` block (`DR-32`)",
                    "wrap statement in `{ … }` after `defer` / `errdefer`",
                );
                var dummy_tail = false;
                body_node = try self.parseStmt(&dummy_tail);
            } else {
                try self.flushCarrierTokens();
                const cleanup_cst_start = CstNodeIndex.fromInt(@intCast(self.cst.countNodes()));
                const cleanup_ast_start = self.ast.countNodes();
                const saved_stmt_lhs = self.is_in_stmt_lhs;
                const saved_lhs_place = self.is_in_lhs_place;
                self.is_in_stmt_lhs = true;
                self.is_in_lhs_place = true;
                const lhs_expr = blk_cleanup: {
                    defer {
                        self.is_in_stmt_lhs = saved_stmt_lhs;
                        self.is_in_lhs_place = saved_lhs_place;
                    }
                    break :blk_cleanup try self.parseExpr(true);
                };

                if (isAssignOp(self.peekKind())) {
                    const op_tok = self.peekTokenIndexNth(0);
                    _ = try self.precedeNode(cleanup_cst_start, cleanup_ast_start, .assign_stmt, op_tok);
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    const rhs_expr = try self.parseExpr(true);
                    _ = try self.expectToken(
                        .semi,
                        &has_error,
                        "expected `;` after braceless `defer` assignment",
                        "expected `;` here",
                    );
                    self.cst.finishNode(cleanup_cst_start, .{ .has_error = has_error });
                    body_node = try self.ast.appendNodeWithCst(.{
                        .tag = .assign_stmt,
                        .main_token = op_tok,
                        .lhs = PackedOperand.initNode(lhs_expr),
                        .rhs = PackedOperand.initNode(rhs_expr),
                    }, cleanup_cst_start);
                } else {
                    body_node = lhs_expr;
                    _ = try self.expectToken(
                        .semi,
                        &has_error,
                        "expected `;` after `defer` cleanup statement",
                        "expected `;` here",
                    );
                }
            }
        }

        self.cst.finishNode(defer_cst, .{ .has_error = has_error });
        return self.ast.appendNodeWithCst(.{
            .tag = .defer_stmt,
            .main_token = kw_tok,
            .lhs = capture_op,
            .rhs = PackedOperand.initNode(body_node),
        }, defer_cst);
    }

    /// Parses `ReturnStmt = "return" [ Expr ] ";" ;`.
    fn parseReturnStmt(self: *Parser) anyerror!NodeIndex {
        const ret_cst = try self.startCstNode(.return_stmt);
        var has_error = false;
        const ret_tok = try self.consumeLeaf(.return_introducer, .{});

        var val_op: PackedOperand = .NONE;
        if (isExprStart(self.peekKind(), true)) {
            val_op = PackedOperand.initNode(try self.parseExpr(true));
        }
        _ = try self.expectToken(
            .semi,
            &has_error,
            "expected `;` after `return` statement",
            "expected `;` here",
        );

        self.cst.finishNode(ret_cst, .{ .has_error = has_error });
        return self.ast.appendNodeWithCst(.{
            .tag = .return_stmt,
            .main_token = ret_tok,
            .lhs = val_op,
        }, ret_cst);
    }

    /// Parses `YieldStmt = "yield" Expr ";" ;` (`SE-21`).
    fn parseYieldStmt(self: *Parser) anyerror!NodeIndex {
        const yield_cst = try self.startCstNode(.yield_stmt);
        var has_error = false;
        const yield_tok = try self.consumeLeaf(.token_leaf, .{});
        const val_expr = try self.parseExpr(true);
        _ = try self.expectToken(
            .semi,
            &has_error,
            "expected `;` after `yield` statement",
            "expected `;` here",
        );

        self.cst.finishNode(yield_cst, .{ .has_error = has_error });
        return self.ast.appendNodeWithCst(.{
            .tag = .yield_stmt,
            .main_token = yield_tok,
            .lhs = PackedOperand.initNode(val_expr),
        }, yield_cst);
    }

    /// Parses optional `^label` (recovering spaced `^ label` or retired `:label` via `E0260`, `DR-32` `ADR-32A`).
    fn parseJumpControlLabel(self: *Parser, has_error: *bool) anyerror!PackedOperand {
        if (self.peekKind() == .caret and !self.peekNth(0).flags.has_leading_newline) {
            const label_cst = try self.startCstNode(.loop_label);
            var has_lbl_err = false;
            const caret_tok = try self.consumeLeaf(.token_leaf, .{});
            const caret_span = self.getTokenSpan(caret_tok);
            const next_tok = self.peekTokenIndexNth(0);
            const next_span = self.getTokenSpan(next_tok);
            if (isIdentifierKind(self.peekKind()) and caret_span.end_byte != next_span.start_byte) {
                has_lbl_err = true;
                has_error.* = true;
                const full_span = Span.init(self.file_id, caret_span.start_byte, next_span.end_byte);
                const opt_fix = if (self.diagnostic_sink) |sink|
                    try std.fmt.allocPrint(sink.arena.asAllocator(), "^{s}", .{self.getTokenLexeme(next_tok)})
                else
                    null;
                try self.emitDiagnosticWithFix(
                    .e0260_invalid_or_retired_control_label,
                    full_span,
                    "whitespace is not allowed between `^` and control-flow label (`DR-32`); write `^label`",
                    "remove whitespace after `^`",
                    full_span,
                    opt_fix,
                    "attach `^` flush to control label",
                );
            }
            const label_tok = try self.expectIdentifierRefWithCasing(
                .ident,
                .snake_case,
                &has_lbl_err,
                "expected `snake_case` control-flow label after `^`",
            );
            if (has_lbl_err) has_error.* = true;
            self.cst.finishNode(label_cst, .{ .has_error = has_lbl_err });
            return PackedOperand.initToken(label_tok);
        }

        if (self.peekKind() == .colon and
            !self.peekNth(0).flags.has_leading_newline and
            isIdentifierKind(self.peekKindNth(1)))
        {
            has_error.* = true;
            const label_cst = try self.startCstNode(.loop_label);
            const colon_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            const label_tok = try self.expectIdentifierRefWithCasing(
                .ident,
                .snake_case,
                has_error,
                "expected `snake_case` control-flow label after `:`",
            );
            const full_span = Span.init(
                self.file_id,
                self.getTokenSpan(colon_tok).start_byte,
                self.getTokenSpan(label_tok).end_byte,
            );
            const opt_fix = if (self.diagnostic_sink) |sink|
                try std.fmt.allocPrint(sink.arena.asAllocator(), "^{s}", .{self.getTokenLexeme(label_tok)})
            else
                null;
            try self.emitDiagnosticWithFix(
                .e0260_invalid_or_retired_control_label,
                full_span,
                "`:label` jump target syntax has been retired (`DR-32`); write symmetric `^label` instead",
                "retired `:label` jump target; write `^label`",
                full_span,
                opt_fix,
                "replace `:label` with `^label`",
            );
            self.cst.finishNode(label_cst, .{ .has_error = true });
            return PackedOperand.initToken(label_tok);
        }

        return .NONE;
    }

    /// Parses `BreakStmt = "break" [ "^" IDENT ] [ Expr ] ";" ;` (`DR-32` `ADR-32A`).
    fn parseBreakStmt(self: *Parser) anyerror!NodeIndex {
        const brk_cst = try self.startCstNode(.break_stmt);
        var has_error = false;
        const brk_tok = try self.consumeLeaf(.break_introducer, .{});
        const label_op = try self.parseJumpControlLabel(&has_error);

        var val_op: PackedOperand = .NONE;
        if (isExprStart(self.peekKind(), true) and
            (self.peekKind() != .caret or !self.peekNth(0).flags.has_leading_newline))
        {
            val_op = PackedOperand.initNode(try self.parseExpr(true));
        }
        _ = try self.expectToken(
            .semi,
            &has_error,
            "expected `;` after `break` statement",
            "expected `;` here",
        );

        self.cst.finishNode(brk_cst, .{ .has_error = has_error });
        return self.ast.appendNodeWithCst(.{
            .tag = .break_stmt,
            .main_token = brk_tok,
            .lhs = val_op,
            .rhs = label_op,
        }, brk_cst);
    }

    /// Parses `ContinueStmt = "continue" [ "^" IDENT ] [ Expr ] ";" ;` (`DR-32` `ADR-32A`).
    fn parseContinueStmt(self: *Parser) anyerror!NodeIndex {
        const cont_cst = try self.startCstNode(.continue_stmt);
        var has_error = false;
        const cont_tok = try self.consumeLeaf(.token_leaf, .{});
        const label_op = try self.parseJumpControlLabel(&has_error);

        var val_op: PackedOperand = .NONE;
        if (isExprStart(self.peekKind(), true) and
            (self.peekKind() != .caret or !self.peekNth(0).flags.has_leading_newline))
        {
            val_op = PackedOperand.initNode(try self.parseExpr(true));
        }

        _ = try self.expectToken(
            .semi,
            &has_error,
            "expected `;` after `continue` statement",
            "expected `;` here",
        );
        self.cst.finishNode(cont_cst, .{ .has_error = has_error });
        return self.ast.appendNodeWithCst(.{
            .tag = .continue_stmt,
            .main_token = cont_tok,
            .lhs = label_op,
            .rhs = val_op,
        }, cont_cst);
    }

    /// Returns `true` if `peek(lookahead)` is `.caret` byte-adjacent to an identifier token (`^label`).
    fn isByteAdjacentCaretLabelAt(self: *const Parser, lookahead: usize) bool {
        if (self.peekKindNth(lookahead) != .caret or !isIdentifierKind(self.peekKindNth(lookahead + 1))) {
            return false;
        }
        const caret_span = self.getTokenSpan(self.peekTokenIndexNth(lookahead));
        const ident_span = self.getTokenSpan(self.peekTokenIndexNth(lookahead + 1));
        return caret_span.end_byte == ident_span.start_byte;
    }

    /// Parses an expression-position diverging `return`, `break`, or `continue` without a trailing `;`.
    fn parseDivergingJumpExpr(self: *Parser, is_struct_lit_allowed: bool) anyerror!NodeIndex {
        const div_cst = try self.startCstNode(.diverging_expr);
        var has_error = false;
        const saved_cond_header = self.is_in_cond_header;
        const saved_lhs_place = self.is_in_lhs_place;
        self.is_in_cond_header = false;
        self.is_in_lhs_place = false;
        defer {
            self.is_in_cond_header = saved_cond_header;
            self.is_in_lhs_place = saved_lhs_place;
        }

        switch (self.peekKind()) {
            .kw_return => {
                const ret_tok = try self.consumeLeaf(.return_introducer, .{});
                var val_op: PackedOperand = .NONE;
                if (isExprStart(self.peekKind(), is_struct_lit_allowed) and
                    (self.peekKind() != .caret or
                        !self.peekNth(0).flags.has_leading_newline or
                        self.isByteAdjacentCaretLabelAt(0)))
                {
                    val_op = PackedOperand.initNode(try self.parseExpr(is_struct_lit_allowed));
                }
                self.cst.finishNode(div_cst, .{ .has_error = has_error });
                return self.ast.appendNodeWithCst(.{
                    .tag = .return_stmt,
                    .main_token = ret_tok,
                    .lhs = val_op,
                }, div_cst);
            },
            .kw_break => {
                const brk_tok = try self.consumeLeaf(.break_introducer, .{});
                const label_op = try self.parseJumpControlLabel(&has_error);
                var val_op: PackedOperand = .NONE;
                if (isExprStart(self.peekKind(), is_struct_lit_allowed) and
                    (self.peekKind() != .caret or !self.peekNth(0).flags.has_leading_newline))
                {
                    val_op = PackedOperand.initNode(try self.parseExpr(is_struct_lit_allowed));
                }
                self.cst.finishNode(div_cst, .{ .has_error = has_error });
                return self.ast.appendNodeWithCst(.{
                    .tag = .break_stmt,
                    .main_token = brk_tok,
                    .lhs = val_op,
                    .rhs = label_op,
                }, div_cst);
            },
            else => {
                const cont_tok = try self.consumeLeaf(.token_leaf, .{});
                const label_op = try self.parseJumpControlLabel(&has_error);
                var val_op: PackedOperand = .NONE;
                if (isExprStart(self.peekKind(), is_struct_lit_allowed) and
                    (self.peekKind() != .caret or !self.peekNth(0).flags.has_leading_newline))
                {
                    val_op = PackedOperand.initNode(try self.parseExpr(is_struct_lit_allowed));
                }
                self.cst.finishNode(div_cst, .{ .has_error = has_error });
                return self.ast.appendNodeWithCst(.{
                    .tag = .continue_stmt,
                    .main_token = cont_tok,
                    .lhs = label_op,
                    .rhs = val_op,
                }, div_cst);
            },
        }
    }

    /// Parses `ForExpr = ["^" IDENT] ["comptime"] "for" SinglePatNoStruct ["," IDENT] "in" ["own"] ExprNoStruct Block` (`DR-32`).
    fn parseForExpr(
        self: *Parser,
        opt_existing_cst: ?CstNodeIndex,
        label_tok: TokenIndex,
    ) anyerror!NodeIndex {
        const for_cst = opt_existing_cst orelse try self.startCstNode(.for_stmt);
        var has_error = false;
        var comptime_tok: TokenIndex = .none;
        if (self.peekKind() == .kw_comptime) {
            comptime_tok = try self.consumeLeaf(.token_leaf, .{});
        }
        const for_tok = try self.consumeLeaf(.for_introducer, .{});

        const header_cst = try self.startCstNode(.for_header);
        const saved_cond_header = self.is_in_cond_header;
        const saved_lhs_place = self.is_in_lhs_place;
        self.is_in_cond_header = false;
        self.is_in_lhs_place = false;
        defer {
            self.is_in_cond_header = saved_cond_header;
            self.is_in_lhs_place = saved_lhs_place;
        }

        var ref_mode: u32 = 0;
        var opt_misplaced_own_tok: ?TokenIndex = null;
        if (self.peekKind() == .kw_own) {
            has_error = true;
            opt_misplaced_own_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            ref_mode = 3;
        } else if (self.peekKind() == .amp) {
            _ = try self.consumeLeaf(.token_leaf, .{});
            if (self.peekKind() == .kw_mut) {
                _ = try self.consumeLeaf(.token_leaf, .{});
                ref_mode = 2;
            } else if (self.peekKind() == .kw_own) {
                has_error = true;
                const bad_own = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                try self.emitDiagnosticWithFix(
                    .e0459_invalid_error_capture_or_for_own,
                    self.getTokenSpan(bad_own),
                    "cannot combine `&` borrow with `own` on `for` loop binding (`DR-32`); write `for item in own container`",
                    "invalid `&own` in `for` loop header",
                    null,
                    null,
                    null,
                );
                ref_mode = 3;
            } else {
                ref_mode = 1;
            }
        } else if (self.peekKind() == .ident and
            std.mem.eql(u8, self.peekLexemeNth(0), "ref") and
            (self.peekKindNth(1) == .kw_mut or
                self.peekKindNth(1) == .underscore or
                self.peekKindNth(1) == .lparen or
                self.peekKindNth(1) == .lbracket or
                isIdentifierKind(self.peekKindNth(1))))
        {
            has_error = true;
            const ref_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            var end_mod_tok = ref_tok;
            if (self.peekKind() == .kw_mut) {
                end_mod_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                ref_mode = 2;
            } else {
                ref_mode = 1;
            }
            const ref_span = self.getTokenSpan(ref_tok);
            const end_span = self.getTokenSpan(end_mod_tok);
            const next_tok = self.peekTokenIndexNth(0);
            const next_span = self.getTokenSpan(next_tok);
            const has_only_spaces = blk_spaces: {
                for (self.token_buffer.getLeadingTrivia(next_tok)) |piece| {
                    if (piece.kind != .spaces) break :blk_spaces false;
                }
                break :blk_spaces !self.peekNth(0).flags.has_leading_newline;
            };
            const diag_span = Span.init(self.file_id, ref_span.start_byte, end_span.end_byte);
            const fix_end = if (has_only_spaces and next_span.start_byte >= end_span.end_byte)
                next_span.start_byte
            else
                end_span.end_byte;
            const replacement = if (ref_mode == 2)
                (if (fix_end > end_span.end_byte) "&mut " else "&mut")
            else
                "&";
            try self.emitDiagnosticWithFix(
                .e0221_retired_mutability_or_param_mode,
                diag_span,
                "`for ref` loop header modifier has been retired (`ADR-22B`); write `for &` or `for &mut` instead",
                "retired `ref` loop binding modifier",
                Span.init(self.file_id, ref_span.start_byte, fix_end),
                replacement,
                if (ref_mode == 2) "replace `ref mut` with `&mut`" else "replace `ref` with `&`",
            );
        }

        const pat_node = try self.parsePatternWithOptions(true, false);
        var index_tok: TokenIndex = .none;
        if (self.peekKind() == .comma) {
            _ = try self.consumeLeaf(.token_leaf, .{});
            if (self.peekKind() == .underscore) {
                index_tok = try self.consumeLeaf(.wildcard_pat, .{});
            } else {
                index_tok = try self.expectIdentifierWithCasing(
                    .ident,
                    .snake_case,
                    &has_error,
                    "expected `snake_case` loop index identifier after `,`",
                );
                if (!has_error) try self.checkSingleCharBinding(index_tok, 4);
            }
        }

        const in_tok = try self.expectToken(
            .kw_in,
            &has_error,
            "expected `in` after `for` loop pattern",
            "expected `in` here",
        );
        if (opt_misplaced_own_tok) |own_tok| {
            const own_span = self.getTokenSpan(own_tok);
            const in_span = self.getTokenSpan(in_tok);
            var own_del_end = own_span.end_byte;
            if (@as(usize, own_del_end) < self.source.len and self.source[own_del_end] == ' ') {
                own_del_end += 1;
            }
            if (self.diagnostic_sink) |sink| {
                const arena_alloc = sink.arena.asAllocator();
                const labels = try arena_alloc.alloc(LabeledSpan, 1);
                labels[0] = .{
                    .span = own_span,
                    .label = "move `own` after `in` (`for item in own container`)",
                    .style = .primary,
                };
                if (self.interner != null and self.peekKind() != .kw_own and
                    own_del_end <= in_span.end_byte and
                    !hasCommentMarkerInSlice(self.source, own_span.start_byte, in_span.end_byte))
                {
                    const str_interner = self.interner.?;
                    const edits = try arena_alloc.alloc(TextEdit, 2);
                    edits[0] = .{
                        .file_id = self.file_id,
                        .start_byte = own_span.start_byte,
                        .end_byte = own_del_end,
                        .replacement_id = try str_interner.intern(""),
                    };
                    edits[1] = .{
                        .file_id = self.file_id,
                        .start_byte = in_span.end_byte,
                        .end_byte = in_span.end_byte,
                        .replacement_id = try str_interner.intern(" own"),
                    };
                    const fixes = try arena_alloc.alloc(SuggestedFix, 1);
                    fixes[0] = .{
                        .message = "move `own` after `in`",
                        .applicability = .machine_applicable,
                        .priority = .syntax_canonicalization,
                        .edits = edits,
                    };
                    try sink.emit(.{
                        .code = .e0459_invalid_error_capture_or_for_own,
                        .severity = .err,
                        .primary_span = own_span,
                        .message = "place `own` after `in` to consume an iterable by value (`DR-32`): write `for item in own container`",
                        .labels = labels,
                        .suggestions = fixes,
                    });
                } else {
                    try sink.emit(.{
                        .code = .e0459_invalid_error_capture_or_for_own,
                        .severity = .err,
                        .primary_span = own_span,
                        .message = "place `own` after `in` to consume an iterable by value (`DR-32`): write `for item in own container`",
                        .labels = labels,
                    });
                }
            }
        }
        if (self.peekKind() == .kw_own) {
            const in_own_tok = try self.consumeLeaf(.token_leaf, .{});
            if (ref_mode == 1 or ref_mode == 2) {
                has_error = true;
                try self.emitDiagnosticWithFix(
                    .e0459_invalid_error_capture_or_for_own,
                    self.getTokenSpan(in_own_tok),
                    "cannot combine `for &` / `for &mut` borrow pattern with `in own` consuming iteration (`DR-32`)",
                    "conflicting borrow pattern and `in own` container consumption",
                    null,
                    null,
                    null,
                );
            } else {
                ref_mode = 3;
            }
        }
        const iter_expr = try self.parseExpr(false);
        self.cst.finishNode(header_cst, .{ .has_error = has_error });

        const body_block = try self.parseBlock();
        self.cst.finishNode(for_cst, .{ .has_error = has_error });
        self.has_last_expr_block_body = true;

        const extra_words = [_]u32{
            pat_node.asInt(),
            iter_expr.asInt(),
            index_tok.asInt(),
            label_tok.asInt(),
            ref_mode,
        };
        const extra_idx = try self.ast.appendExtraSlice(&extra_words);
        return self.ast.appendNodeWithCst(.{
            .tag = .for_stmt,
            .main_token = if (!comptime_tok.isNone()) comptime_tok else for_tok,
            .lhs = PackedOperand.initExtra(extra_idx),
            .rhs = PackedOperand.initNode(body_block),
        }, for_cst);
    }

    /// Parses `WhileExpr = ["^" IDENT] "while" CondExprNoStruct Block` (`DR-32`).
    fn parseWhileExpr(
        self: *Parser,
        opt_existing_cst: ?CstNodeIndex,
        label_tok: TokenIndex,
    ) anyerror!NodeIndex {
        const while_cst = opt_existing_cst orelse try self.startCstNode(.while_stmt);
        var has_error = false;
        const while_tok = try self.consumeLeaf(.while_introducer, .{});

        const header_cst = try self.startCstNode(.while_header);
        const saved_lhs_place = self.is_in_lhs_place;
        self.is_in_lhs_place = false;
        defer self.is_in_lhs_place = saved_lhs_place;
        var cond_node: NodeIndex = .none;
        if (self.peekKind() == .kw_let) {
            cond_node = try self.parseRetiredIfWhileLet(header_cst, "while", &has_error);
        } else {
            const saved_cond_header = self.is_in_cond_header;
            self.is_in_cond_header = true;
            cond_node = blk_cond: {
                defer self.is_in_cond_header = saved_cond_header;
                break :blk_cond try self.parseExpr(false);
            };
        }
        self.cst.finishNode(header_cst, .{ .has_error = has_error });

        const body_block = try self.parseBlock();
        self.cst.finishNode(while_cst, .{ .has_error = has_error });
        self.has_last_expr_block_body = true;

        const extra_words = [_]u32{ cond_node.asInt(), label_tok.asInt() };
        const extra_idx = try self.ast.appendExtraSlice(&extra_words);
        return self.ast.appendNodeWithCst(.{
            .tag = .while_stmt,
            .main_token = while_tok,
            .lhs = PackedOperand.initExtra(extra_idx),
            .rhs = PackedOperand.initNode(body_block),
        }, while_cst);
    }

    /// Parses `Pattern = SinglePattern { "|" SinglePattern } ;` (`DR-03` Section 5.4 Part 7).
    pub fn parsePattern(self: *Parser, is_binding_slot: bool) anyerror!NodeIndex {
        return self.parsePatternWithOptions(is_binding_slot, true);
    }

    /// Parses `Pattern` while optionally forbidding outer `{ … }` struct destructuring in `ExprNoStruct` headers.
    pub fn parsePatternWithOptions(
        self: *Parser,
        is_binding_slot: bool,
        is_struct_pat_allowed: bool,
    ) anyerror!NodeIndex {
        try self.flushCarrierTokens();
        const pat_cst_start = CstNodeIndex.fromInt(@intCast(self.cst.countNodes()));
        const pat_ast_start = self.ast.countNodes();

        self.pushState(.pattern_parse, pat_cst_start) catch |parse_err| switch (parse_err) {
            error.ParseDepthExceeded => {
                const hole_cst = try self.startCstNode(.invalid_parse_subtree);
                return self.recoverDepthOverflow(hole_cst, MATCH_ARM_STOP_SET, .pattern_hole);
            },
            else => return parse_err,
        };
        var chain_pushes: usize = 0;
        defer self.popStates(1 + chain_pushes);

        var lhs_pat = try self.parseSinglePattern(is_binding_slot, is_struct_pat_allowed);

        while (!self.is_recovering_depth_overflow and self.peekKind() == .pipe) {
            self.pushState(.pattern_parse, pat_cst_start) catch |parse_err| switch (parse_err) {
                error.ParseDepthExceeded => {
                    _ = try self.precedeNode(
                        pat_cst_start,
                        pat_ast_start,
                        .invalid_parse_subtree,
                        self.peekTokenIndexNth(0),
                    );
                    return self.recoverDepthOverflow(pat_cst_start, MATCH_ARM_STOP_SET, .pattern_hole);
                },
                else => return parse_err,
            };
            chain_pushes += 1;

            const pipe_tok = self.peekTokenIndexNth(0);
            _ = try self.precedeNode(pat_cst_start, pat_ast_start, .or_pat, pipe_tok);
            _ = try self.consumeLeaf(.token_leaf, .{});
            const rhs_pat = try self.parseSinglePattern(is_binding_slot, is_struct_pat_allowed);
            self.cst.finishNode(pat_cst_start, .{});
            lhs_pat = try self.ast.appendNodeWithCst(.{
                .tag = .or_pat,
                .main_token = pipe_tok,
                .lhs = PackedOperand.initNode(lhs_pat),
                .rhs = PackedOperand.initNode(rhs_pat),
            }, pat_cst_start);
        }
        return lhs_pat;
    }

    /// Consumes a mandatory upper-bound literal or qualified constant after `..` or `..=` in a pattern.
    fn consumePatternRangeEnd(self: *Parser, has_err: *bool) !TokenIndex {
        if (self.peekKind() == .minus) {
            _ = try self.consumeLeaf(.token_leaf, .{});
            if (self.peekKind() == .int_lit or self.peekKind() == .float_lit) {
                return self.consumeLeaf(.literal_pat, .{});
            }
            has_err.* = true;
            const err_tok = self.peekTokenIndexNth(0);
            try self.emitDiagnosticWithFix(
                .e0458_invalid_range_or_rest_pattern,
                self.getTokenSpan(err_tok),
                "expected numeric literal after `-` in range pattern (`DR-32`)",
                "expected numeric literal here",
                null,
                null,
                null,
            );
            return err_tok;
        }
        if (isLiteralToken(self.peekKind())) {
            return self.consumeLeaf(.literal_pat, .{});
        }
        if (isIdentifierKind(self.peekKind()) or self.peekKind() == .prim_type or self.peekKind() == .kw_self_type) {
            var end_tok = try self.consumeLeaf(.literal_pat, .{});
            while (self.peekKind() == .dot) {
                _ = try self.consumeLeaf(.token_leaf, .{});
                if (isIdentifierKind(self.peekKind())) {
                    end_tok = try self.consumeLeaf(.literal_pat, .{});
                } else {
                    has_err.* = true;
                    try self.emitUnexpectedToken(
                        self.peekTokenIndexNth(0),
                        "expected constant identifier after `.` in range pattern",
                        "missing range bound segment",
                    );
                    break;
                }
            }
            return end_tok;
        }
        has_err.* = true;
        const err_tok = self.peekTokenIndexNth(0);
        try self.emitDiagnosticWithFix(
            .e0458_invalid_range_or_rest_pattern,
            self.getTokenSpan(err_tok),
            "open-ended range patterns (`lo..`) are not allowed (`DR-32`); specify an explicit upper bound (`lo..hi` or `lo..=hi`)",
            "missing upper bound in range pattern",
            null,
            null,
            null,
        );
        return err_tok;
    }

    /// Returns `true` if `peek(lookahead)` starts a retired `ref [mut] ident` binding modifier (`ADR-22B`).
    fn isRetiredRefPatAt(self: *const Parser, lookahead: usize) bool {
        if (self.peekKindNth(lookahead) != .ident or
            !std.mem.eql(u8, self.peekLexemeNth(lookahead), "ref"))
        {
            return false;
        }
        const after_ref = self.peekKindNth(lookahead + 1);
        return after_ref == .kw_mut or after_ref == .underscore or isIdentifierKind(after_ref);
    }

    /// Consumes a canonical (`var`, `&`, `&mut`) or retired (`mut`, `own`, `ref [mut]`) pattern modifier (`ADR-22B`).
    fn consumePatternBindingModifier(self: *Parser, has_err: *bool) !TokenIndex {
        switch (self.peekKind()) {
            .kw_var => return self.consumeLeaf(.token_leaf, .{}),
            .amp => {
                const amp_tok = try self.consumeLeaf(.token_leaf, .{});
                if (self.peekKind() == .kw_mut) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                }
                return amp_tok;
            },
            .kw_mut => {
                has_err.* = true;
                const mut_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                const mut_span = self.getTokenSpan(mut_tok);
                try self.emitDiagnosticWithFix(
                    .e0221_retired_mutability_or_param_mode,
                    mut_span,
                    "`mut` pattern binding modifier has been retired (`ADR-22B`); write `var` instead",
                    "retired `mut` pattern modifier; write `var`",
                    mut_span,
                    "var",
                    "replace `mut` with `var`",
                );
                return mut_tok;
            },
            .kw_own => {
                has_err.* = true;
                const own_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                const own_span = self.getTokenSpan(own_tok);
                const next_tok = self.peekTokenIndexNth(0);
                const next_span = self.getTokenSpan(next_tok);
                const has_only_spaces = blk_spaces: {
                    for (self.token_buffer.getLeadingTrivia(next_tok)) |piece| {
                        if (piece.kind != .spaces) break :blk_spaces false;
                    }
                    break :blk_spaces !self.peekNth(0).flags.has_leading_newline;
                };
                const fix_end = if (has_only_spaces and next_span.start_byte >= own_span.end_byte)
                    next_span.start_byte
                else
                    own_span.end_byte;
                try self.emitDiagnosticWithFix(
                    .e0221_retired_mutability_or_param_mode,
                    own_span,
                    "`own` pattern binding modifier has been retired (`ADR-22B`); bare pattern bindings move by default",
                    "retired `own` pattern modifier",
                    Span.init(self.file_id, own_span.start_byte, fix_end),
                    "",
                    "remove redundant `own` modifier",
                );
                return own_tok;
            },
            else => {
                has_err.* = true;
                const ref_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                var end_mod_tok = ref_tok;
                var is_mut = false;
                if (self.peekKind() == .kw_mut) {
                    is_mut = true;
                    end_mod_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                }
                const ref_span = self.getTokenSpan(ref_tok);
                const end_span = self.getTokenSpan(end_mod_tok);
                const next_tok = self.peekTokenIndexNth(0);
                const next_span = self.getTokenSpan(next_tok);
                const has_only_spaces = blk_spaces: {
                    for (self.token_buffer.getLeadingTrivia(next_tok)) |piece| {
                        if (piece.kind != .spaces) break :blk_spaces false;
                    }
                    break :blk_spaces !self.peekNth(0).flags.has_leading_newline;
                };
                const diag_span = Span.init(self.file_id, ref_span.start_byte, end_span.end_byte);
                const fix_end = if (has_only_spaces and next_span.start_byte >= end_span.end_byte)
                    next_span.start_byte
                else
                    end_span.end_byte;
                const replacement = if (is_mut)
                    (if (fix_end > end_span.end_byte) "&mut " else "&mut")
                else
                    "&";
                try self.emitDiagnosticWithFix(
                    .e0221_retired_mutability_or_param_mode,
                    diag_span,
                    "`ref` pattern binding modifier has been retired (`ADR-22B`); write `&` or `&mut` instead",
                    "retired `ref` pattern modifier",
                    Span.init(self.file_id, ref_span.start_byte, fix_end),
                    replacement,
                    if (is_mut) "replace `ref mut` with `&mut`" else "replace `ref` with `&`",
                );
                return ref_tok;
            },
        }
    }

    /// Returns `true` if `peek(0)` inside `[…]` starts a retired `[…, mid @ .., …]` or `[…, mid := .., …]` slice rest binding.
    fn isRetiredSliceRestSubbindAt(self: *const Parser) bool {
        var off: usize = 0;
        const k0 = self.peekKindNth(0);
        if (k0 == .kw_var or k0 == .kw_mut or k0 == .kw_own) {
            off = 1;
        } else if (k0 == .amp) {
            off = if (self.peekKindNth(1) == .kw_mut) 2 else 1;
        } else if (self.isRetiredRefPatAt(0)) {
            off = if (self.peekKindNth(1) == .kw_mut) 2 else 1;
        }
        if (!isIdentifierKind(self.peekKindNth(off))) return false;
        const bind_op = self.peekKindNth(off + 1);
        return (bind_op == .at or bind_op == .colon_eq) and self.peekKindNth(off + 2) == .dotdot;
    }

    /// Parses `:= SinglePattern` (or recovers retired `@ SinglePattern` via `E0261`) into `AstTag.bind_sub_pat` (`DR-32`).
    fn parseSubPatternTail(
        self: *Parser,
        bind_cst: CstNodeIndex,
        first_mod_tok: TokenIndex,
        ident_tok: TokenIndex,
        is_binding_slot: bool,
        is_struct_pat_allowed: bool,
        has_err: *bool,
    ) anyerror!NodeIndex {
        self.cst.nodes.items(.kind)[bind_cst.asInt()] = .at_pat;
        self.pushState(.pattern_parse, bind_cst) catch |err| switch (err) {
            error.ParseDepthExceeded => {
                return self.recoverDepthOverflow(bind_cst, MATCH_ARM_STOP_SET, .pattern_hole);
            },
            else => return err,
        };
        defer self.popStates(1);

        if (self.peekKind() == .at) {
            has_err.* = true;
            const at_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            const at_span = self.getTokenSpan(at_tok);
            const ident_end = self.getTokenSpan(ident_tok).end_byte;
            const next_start = self.getTokenSpan(self.peekTokenIndexNth(0)).start_byte;
            const rep_str: []const u8 = if (ident_end == at_span.start_byte and at_span.end_byte == next_start)
                " := "
            else if (ident_end == at_span.start_byte)
                " :="
            else if (at_span.end_byte == next_start)
                ":= "
            else
                ":=";
            try self.emitDiagnosticWithFix(
                .e0261_retired_at_pattern_binding,
                at_span,
                "`@` pattern binding has been retired (`DR-32`); write `name := pattern` instead",
                "retired `@` sub-pattern binding; write `:=`",
                at_span,
                rep_str,
                "replace `@` with `:=`",
            );
        } else {
            _ = try self.consumeLeaf(.token_leaf, .{});
        }

        const subpat_node = try self.parseSinglePattern(
            is_binding_slot,
            is_struct_pat_allowed,
        );
        self.cst.finishNode(bind_cst, .{ .has_error = has_err.* });
        return self.ast.appendNodeWithCst(.{
            .tag = .bind_sub_pat,
            .main_token = ident_tok,
            .lhs = if (!first_mod_tok.isNone()) PackedOperand.initToken(first_mod_tok) else .NONE,
            .rhs = PackedOperand.initNode(subpat_node),
        }, bind_cst);
    }

    /// Parses a single pattern (`_`, literal/range, tuple, slice, `:=` sub-binding, binding, `.Variant`, or `PathPattern`).
    fn parseSinglePattern(
        self: *Parser,
        is_binding_slot: bool,
        is_struct_pat_allowed: bool,
    ) anyerror!NodeIndex {
        try self.flushCarrierTokens();
        const pat_cst_start = CstNodeIndex.fromInt(@intCast(self.cst.countNodes()));
        const pat_ast_start = self.ast.countNodes();

        switch (self.peekKind()) {
            .underscore => {
                const tok = try self.consumeLeaf(.wildcard_pat, .{});
                const leaf_cst = CstNodeIndex.fromInt(@intCast(self.cst.countNodes() - 1));
                return self.ast.appendNodeWithCst(.{
                    .tag = .wildcard_pat,
                    .main_token = tok,
                }, leaf_cst);
            },
            .dotdot, .dotdoteq => {
                const range_cst = try self.startCstNode(.range_pat);
                const range_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                var end_err = false;
                const end_tok = try self.consumePatternRangeEnd(&end_err);
                const end_byte = self.prevNonCarrierTokenEndByte(self.getTokenSpan(range_tok).end_byte);
                try self.emitDiagnosticWithFix(
                    .e0458_invalid_range_or_rest_pattern,
                    Span.init(self.file_id, self.getTokenSpan(range_tok).start_byte, end_byte),
                    "half-open prefix range patterns (`..hi` / `..=hi`) are not allowed (`DR-32`); " ++
                        "specify an explicit lower bound (`lo..hi` or `lo..=hi`)",
                    "missing lower bound in range pattern",
                    null,
                    null,
                    null,
                );
                self.cst.finishNode(range_cst, .{ .has_error = true });
                return self.ast.appendNodeWithCst(.{
                    .tag = .lit_pat,
                    .main_token = range_tok,
                    .rhs = if (end_err) .NONE else PackedOperand.initToken(end_tok),
                }, range_cst);
            },
            .minus, .int_lit, .float_lit, .string_lit, .char_lit, .byte_lit, .byte_string_lit, .kw_true, .kw_false => {
                var lit_tok = self.peekTokenIndexNth(0);
                if (self.peekKind() == .minus) {
                    const neg_cst = try self.startCstNode(.literal_pat);
                    var has_neg_err = false;
                    lit_tok = try self.consumeLeaf(.token_leaf, .{});
                    if (self.peekKind() == .int_lit or self.peekKind() == .float_lit) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                    } else {
                        has_neg_err = true;
                        try self.emitUnexpectedToken(
                            self.peekTokenIndexNth(0),
                            "expected numeric literal after `-` in pattern",
                            "expected numeric literal here",
                        );
                    }
                    self.cst.finishNode(neg_cst, .{ .has_error = has_neg_err });
                } else {
                    lit_tok = try self.consumeLeaf(.literal_pat, .{});
                }
                var lit_node = try self.ast.appendNodeWithCst(.{
                    .tag = .lit_pat,
                    .main_token = lit_tok,
                }, pat_cst_start);

                if (self.peekKind() == .dotdoteq or self.peekKind() == .dotdot) {
                    const range_tok = self.peekTokenIndexNth(0);
                    _ = try self.precedeNode(pat_cst_start, pat_ast_start, .range_pat, range_tok);
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    var has_range_err = false;
                    const end_tok = try self.consumePatternRangeEnd(&has_range_err);
                    self.cst.finishNode(pat_cst_start, .{ .has_error = has_range_err });
                    if (!has_range_err) {
                        lit_node = try self.ast.appendNodeWithCst(.{
                            .tag = .lit_pat,
                            .main_token = range_tok,
                            .lhs = PackedOperand.initNode(lit_node),
                            .rhs = PackedOperand.initToken(end_tok),
                        }, pat_cst_start);
                    }
                }
                return lit_node;
            },
            .lparen => {
                const tup_cst = try self.startCstNode(.tuple_pat);
                var has_err = false;
                var has_comma = false;
                const open_paren = try self.consumeLeaf(.token_leaf, .{});
                var sub_pats: std.ArrayList(u32) = .empty;
                defer sub_pats.deinit(self.ast.allocator);

                while (self.peekKind() != .rparen and
                    self.peekKind() != .rbrace and
                    self.peekKind() != .semi and
                    self.peekKind() != .eof)
                {
                    const loop_start = self.cursor;
                    try sub_pats.append(
                        self.ast.allocator,
                        (try self.parsePatternWithOptions(is_binding_slot, true)).asInt(),
                    );
                    if (self.peekKind() == .comma) {
                        has_comma = true;
                        _ = try self.consumeLeaf(.token_leaf, .{});
                    } else {
                        break;
                    }
                    if (self.cursor == loop_start) break;
                }
                try self.expectClosingDelimiter(
                    .rparen,
                    open_paren,
                    &has_err,
                    "expected `)` to close tuple pattern",
                );
                self.cst.finishNode(tup_cst, .{ .has_error = has_err });
                if (sub_pats.items.len == 1 and !has_comma) {
                    return NodeIndex.fromInt(sub_pats.items[0]);
                }

                var lhs_op: PackedOperand = .NONE;
                var rhs_op: PackedOperand = .NONE;
                if (sub_pats.items.len > 0) {
                    lhs_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(sub_pats.items));
                    rhs_op = .{ .tag = .extra, .payload = @intCast(sub_pats.items.len) };
                }
                return self.ast.appendNodeWithCst(.{
                    .tag = .tuple_pat,
                    .main_token = open_paren,
                    .lhs = lhs_op,
                    .rhs = rhs_op,
                }, tup_cst);
            },
            .lbracket => {
                const slice_cst = try self.startCstNode(.slice_pat);
                var has_err = false;
                const open_bracket = try self.consumeLeaf(.token_leaf, .{});
                var elem_pats: std.ArrayList(u32) = .empty;
                defer elem_pats.deinit(self.ast.allocator);
                var rest_count: u32 = 0;

                while (self.peekKind() != .rbracket and
                    self.peekKind() != .rbrace and
                    self.peekKind() != .semi and
                    self.peekKind() != .eof)
                {
                    const loop_start = self.cursor;
                    if (self.isRetiredSliceRestSubbindAt()) {
                        rest_count += 1;
                        has_err = true;
                        const rest_cst = try self.startCstNode(.ident_pat);
                        const elem_start_byte = self.getTokenSpan(self.peekTokenIndexNth(0)).start_byte;
                        var mod_prefix: []const u8 = "";
                        if (self.peekKind() == .kw_var or self.peekKind() == .kw_mut) {
                            mod_prefix = "var ";
                            _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                        } else if (self.peekKind() == .amp) {
                            _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                            if (self.peekKind() == .kw_mut) {
                                mod_prefix = "&mut ";
                                _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                            } else {
                                mod_prefix = "&";
                            }
                        } else if (self.peekKind() == .kw_own) {
                            const own_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                            try self.emitDiagnosticWithFix(
                                .e0458_invalid_range_or_rest_pattern,
                                self.getTokenSpan(own_tok),
                                "`own` modifier is not valid on a slice rest pattern (`DR-32`)",
                                "invalid `own` modifier on slice rest capture",
                                null,
                                null,
                                null,
                            );
                        } else if (self.isRetiredRefPatAt(0)) {
                            _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                            if (self.peekKind() == .kw_mut) {
                                mod_prefix = "&mut ";
                                _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                            } else {
                                mod_prefix = "&";
                            }
                        }
                        var has_rest_id_err = false;
                        const ident_tok = try self.expectIdentifierWithCasing(
                            .ident,
                            .snake_case,
                            &has_rest_id_err,
                            "expected `snake_case` slice rest binding identifier",
                        );
                        const bind_op_kind = self.peekKind();
                        _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                        const dotdot_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                        const elem_span = Span.init(
                            self.file_id,
                            elem_start_byte,
                            self.getTokenSpan(dotdot_tok).end_byte,
                        );
                        const opt_fix = if (self.diagnostic_sink) |sink|
                            try std.fmt.allocPrint(
                                sink.arena.asAllocator(),
                                "..{s}{s}",
                                .{ mod_prefix, self.getTokenLexeme(ident_tok) },
                            )
                        else
                            null;
                        if (bind_op_kind == .at) {
                            try self.emitDiagnosticWithFix(
                                .e0261_retired_at_pattern_binding,
                                elem_span,
                                "`name @ ..` slice rest binding has been retired (`DR-32`); write `..name` or `..&name` instead",
                                "retired `@ ..` slice rest binding",
                                elem_span,
                                opt_fix,
                                "rewrite as prefix `..` slice rest capture",
                            );
                        } else {
                            try self.emitDiagnosticWithFix(
                                .e0458_invalid_range_or_rest_pattern,
                                elem_span,
                                "slice rest capture uses prefix `..` (`..name` or `..&name`, `DR-32`)",
                                "write `..` before the rest binding identifier",
                                elem_span,
                                opt_fix,
                                "rewrite as prefix `..` slice rest capture",
                            );
                        }
                        if (rest_count > 1) {
                            try self.emitDiagnosticWithFix(
                                .e0458_invalid_range_or_rest_pattern,
                                elem_span,
                                "at most one `..` rest pattern is allowed in a slice or array pattern (`DR-32`)",
                                "duplicate `..` rest pattern in slice pattern",
                                null,
                                null,
                                null,
                            );
                        }
                        self.cst.finishNode(rest_cst, .{ .has_error = true });
                        const rest_node = try self.ast.appendNodeWithCst(.{
                            .tag = .bind_pat,
                            .main_token = ident_tok,
                            .lhs = PackedOperand.initToken(dotdot_tok),
                        }, rest_cst);
                        try elem_pats.append(self.ast.allocator, rest_node.asInt());
                    } else if (self.peekKind() == .dotdot) {
                        rest_count += 1;
                        const next_kind = self.peekKindNth(1);
                        if (next_kind == .underscore) {
                            const rest_cst = try self.startCstNode(.wildcard_pat);
                            const dotdot_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = rest_count > 1 });
                            const us_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = rest_count > 1 });
                            if (rest_count > 1) {
                                has_err = true;
                                try self.emitDiagnosticWithFix(
                                    .e0458_invalid_range_or_rest_pattern,
                                    Span.init(
                                        self.file_id,
                                        self.getTokenSpan(dotdot_tok).start_byte,
                                        self.getTokenSpan(us_tok).end_byte,
                                    ),
                                    "at most one `..` rest pattern is allowed in a slice or array pattern (`DR-32`)",
                                    "duplicate `..` rest pattern in slice pattern",
                                    null,
                                    null,
                                    null,
                                );
                            }
                            self.cst.finishNode(rest_cst, .{ .has_error = rest_count > 1 });
                            const rest_node = try self.ast.appendNodeWithCst(.{
                                .tag = .wildcard_pat,
                                .main_token = dotdot_tok,
                            }, rest_cst);
                            try elem_pats.append(self.ast.allocator, rest_node.asInt());
                        } else if (next_kind == .kw_var or
                            next_kind == .amp or
                            next_kind == .kw_mut or
                            next_kind == .kw_own or
                            isIdentifierKind(next_kind) or
                            self.isRetiredRefPatAt(1))
                        {
                            const rest_cst = try self.startCstNode(.ident_pat);
                            var has_rest_err = rest_count > 1;
                            const dotdot_tok = try self.consumeLeaf(.token_leaf, .{});
                            if (self.peekKind() == .kw_own) {
                                has_rest_err = true;
                                const own_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                                const own_span = self.getTokenSpan(own_tok);
                                var del_end = own_span.end_byte;
                                if (@as(usize, del_end) < self.source.len and self.source[del_end] == ' ') {
                                    del_end += 1;
                                }
                                try self.emitDiagnosticWithFix(
                                    .e0458_invalid_range_or_rest_pattern,
                                    own_span,
                                    "`own` modifier is not valid on a slice rest pattern (`DR-32`); " ++
                                        "write `..mid`, `..var mid`, `..&mid`, or `..&mut mid`",
                                    "invalid `own` modifier on slice rest pattern",
                                    Span.init(self.file_id, own_span.start_byte, del_end),
                                    "",
                                    "remove `own` from slice rest pattern",
                                );
                            } else if (self.peekKind() == .kw_var or
                                self.peekKind() == .amp or
                                self.peekKind() == .kw_mut or
                                self.isRetiredRefPatAt(0))
                            {
                                _ = try self.consumePatternBindingModifier(&has_rest_err);
                            }
                            const ident_tok = try self.expectIdentifierWithCasing(
                                .ident,
                                .snake_case,
                                &has_rest_err,
                                "expected `snake_case` rest binding identifier after `..`",
                            );
                            if (!has_rest_err) try self.checkSingleCharBinding(ident_tok, 5);
                            if (rest_count > 1) {
                                try self.emitDiagnosticWithFix(
                                    .e0458_invalid_range_or_rest_pattern,
                                    Span.init(
                                        self.file_id,
                                        self.getTokenSpan(dotdot_tok).start_byte,
                                        self.getTokenSpan(ident_tok).end_byte,
                                    ),
                                    "at most one `..` rest pattern is allowed in a slice or array pattern (`DR-32`)",
                                    "duplicate `..` rest pattern in slice pattern",
                                    null,
                                    null,
                                    null,
                                );
                            }
                            if (has_rest_err) has_err = true;
                            self.cst.finishNode(rest_cst, .{ .has_error = has_rest_err });
                            const rest_node = try self.ast.appendNodeWithCst(.{
                                .tag = .bind_pat,
                                .main_token = ident_tok,
                                .lhs = PackedOperand.initToken(dotdot_tok),
                            }, rest_cst);
                            try elem_pats.append(self.ast.allocator, rest_node.asInt());
                        } else {
                            const dotdot_tok = try self.consumeLeaf(.wildcard_pat, .{ .has_error = rest_count > 1 });
                            const leaf_cst = CstNodeIndex.fromInt(@intCast(self.cst.countNodes() - 1));
                            if (rest_count > 1) {
                                has_err = true;
                                try self.emitDiagnosticWithFix(
                                    .e0458_invalid_range_or_rest_pattern,
                                    self.getTokenSpan(dotdot_tok),
                                    "at most one `..` rest pattern is allowed in a slice or array pattern (`DR-32`)",
                                    "duplicate `..` rest pattern in slice pattern",
                                    null,
                                    null,
                                    null,
                                );
                            }
                            const rest_node = try self.ast.appendNodeWithCst(.{
                                .tag = .wildcard_pat,
                                .main_token = dotdot_tok,
                            }, leaf_cst);
                            try elem_pats.append(self.ast.allocator, rest_node.asInt());
                        }
                    } else {
                        try elem_pats.append(
                            self.ast.allocator,
                            (try self.parsePatternWithOptions(is_binding_slot, true)).asInt(),
                        );
                    }
                    if (self.peekKind() == .comma) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                    } else {
                        break;
                    }
                    if (self.cursor == loop_start) break;
                }
                try self.expectClosingDelimiter(
                    .rbracket,
                    open_bracket,
                    &has_err,
                    "expected `]` to close slice pattern",
                );
                self.cst.finishNode(slice_cst, .{ .has_error = has_err });

                var lhs_op: PackedOperand = .NONE;
                var rhs_op: PackedOperand = .NONE;
                if (elem_pats.items.len > 0) {
                    lhs_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(elem_pats.items));
                    rhs_op = .{ .tag = .extra, .payload = @intCast(elem_pats.items.len) };
                }
                return self.ast.appendNodeWithCst(.{
                    .tag = .slice_pat,
                    .main_token = open_bracket,
                    .lhs = lhs_op,
                    .rhs = rhs_op,
                }, slice_cst);
            },
            .dot => {
                const var_cst = try self.startCstNode(.variant_pat);
                var has_err = false;
                const dot_tok = try self.consumeLeaf(.token_leaf, .{});
                if (self.peekKind() == .ident and std.mem.eql(u8, self.peekLexemeNth(0), "null")) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                } else {
                    _ = try self.expectIdentifierRefWithCasing(
                        .type_ident,
                        .pascal_case,
                        &has_err,
                        "expected `PascalCase` variant identifier after `.`",
                    );
                }

                var payload_pats: std.ArrayList(u32) = .empty;
                defer payload_pats.deinit(self.ast.allocator);

                if (self.peekKind() == .lparen) {
                    try self.parseTuplePatPayload(&payload_pats, is_binding_slot, &has_err);
                } else if (is_struct_pat_allowed and self.peekKind() == .lbrace) {
                    try self.parseStructPatPayload(&payload_pats, is_binding_slot, &has_err);
                }
                self.cst.finishNode(var_cst, .{ .has_error = has_err });

                var lhs_op: PackedOperand = .NONE;
                var rhs_op: PackedOperand = .NONE;
                if (payload_pats.items.len > 0) {
                    lhs_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(payload_pats.items));
                    rhs_op = .{ .tag = .extra, .payload = @intCast(payload_pats.items.len) };
                }
                return self.ast.appendNodeWithCst(.{
                    .tag = .variant_pat,
                    .main_token = dot_tok,
                    .lhs = lhs_op,
                    .rhs = rhs_op,
                }, var_cst);
            },
            .kw_var, .amp, .kw_mut, .kw_own => {
                const bind_cst = try self.startCstNode(.ident_pat);
                var has_err = false;
                const first_mod_tok = try self.consumePatternBindingModifier(&has_err);
                const ident_tok = try self.expectIdentifierWithCasing(
                    .ident,
                    .snake_case,
                    &has_err,
                    "expected `snake_case` binding identifier",
                );
                if (!has_err) try self.checkSingleCharBinding(ident_tok, 5);
                if (self.peekKind() == .colon_eq or self.peekKind() == .at) {
                    return self.parseSubPatternTail(
                        bind_cst,
                        first_mod_tok,
                        ident_tok,
                        is_binding_slot,
                        is_struct_pat_allowed,
                        &has_err,
                    );
                }
                self.cst.finishNode(bind_cst, .{ .has_error = has_err });
                return self.ast.appendNodeWithCst(.{
                    .tag = .bind_pat,
                    .main_token = ident_tok,
                }, bind_cst);
            },
            .prim_type => {
                if (self.peekKindNth(1) == .dot) {
                    const path_cst = try self.startCstNode(.path_pat);
                    var has_err = false;
                    const first_tok = try self.consumeLeaf(.token_leaf, .{});
                    while (self.peekKind() == .dot) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                        if (isIdentifierKind(self.peekKind()) or
                            (isIdentOrModuleSegment(self.peekKind()) and self.peekKindNth(1) == .dot))
                        {
                            _ = try self.consumeLeaf(.token_leaf, .{});
                        } else {
                            has_err = true;
                            try self.emitUnexpectedToken(
                                self.peekTokenIndexNth(0),
                                "expected associated constant identifier after `.` in pattern",
                                "missing pattern path segment",
                            );
                            break;
                        }
                    }
                    self.cst.finishNode(path_cst, .{ .has_error = has_err });
                    var pat_node = try self.ast.appendNodeWithCst(.{
                        .tag = .variant_pat,
                        .main_token = first_tok,
                    }, path_cst);
                    if (self.peekKind() == .dotdoteq or self.peekKind() == .dotdot) {
                        const range_tok = self.peekTokenIndexNth(0);
                        _ = try self.precedeNode(pat_cst_start, pat_ast_start, .range_pat, range_tok);
                        _ = try self.consumeLeaf(.token_leaf, .{});
                        var has_range_err = false;
                        const end_tok = try self.consumePatternRangeEnd(&has_range_err);
                        self.cst.finishNode(pat_cst_start, .{ .has_error = has_range_err });
                        if (!has_range_err) {
                            pat_node = try self.ast.appendNodeWithCst(.{
                                .tag = .lit_pat,
                                .main_token = range_tok,
                                .lhs = PackedOperand.initNode(pat_node),
                                .rhs = PackedOperand.initToken(end_tok),
                            }, pat_cst_start);
                        }
                    }
                    return pat_node;
                }
                const err_tok = self.peekTokenIndexNth(0);
                try self.emitUnexpectedToken(
                    err_tok,
                    "expected pattern",
                    "unexpected primitive type in pattern position",
                );
                const hole_cst = try self.startCstNode(.invalid_parse_subtree);
                _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                self.cst.finishNode(hole_cst, .{ .has_error = true });
                return self.ast.appendNodeWithCst(.{
                    .tag = .pattern_hole,
                    .main_token = err_tok,
                }, hole_cst);
            },
            .ident, .type_ident, .const_ident, .kw_self_type, .kw_async => {
                if (self.peekKind() == .kw_async and self.peekKindNth(1) != .dot) {
                    const err_tok = self.peekTokenIndexNth(0);
                    try self.emitUnexpectedToken(
                        err_tok,
                        "expected pattern",
                        "unexpected `async` keyword in pattern position",
                    );
                    const hole_cst = try self.startCstNode(.invalid_parse_subtree);
                    _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                    self.cst.finishNode(hole_cst, .{ .has_error = true });
                    return self.ast.appendNodeWithCst(.{
                        .tag = .pattern_hole,
                        .main_token = err_tok,
                    }, hole_cst);
                }
                if (self.isRetiredRefPatAt(0)) {
                    const bind_cst = try self.startCstNode(.ident_pat);
                    var has_err = false;
                    const first_mod_tok = try self.consumePatternBindingModifier(&has_err);
                    const ident_tok = try self.expectIdentifierWithCasing(
                        .ident,
                        .snake_case,
                        &has_err,
                        "expected `snake_case` binding identifier",
                    );
                    if (!has_err) try self.checkSingleCharBinding(ident_tok, 5);
                    if (self.peekKind() == .colon_eq or self.peekKind() == .at) {
                        return self.parseSubPatternTail(
                            bind_cst,
                            first_mod_tok,
                            ident_tok,
                            is_binding_slot,
                            is_struct_pat_allowed,
                            &has_err,
                        );
                    }
                    self.cst.finishNode(bind_cst, .{ .has_error = has_err });
                    return self.ast.appendNodeWithCst(.{
                        .tag = .bind_pat,
                        .main_token = ident_tok,
                    }, bind_cst);
                }

                // Subpattern `:=` binding (`ident := SinglePattern`, recovering retired `ident @ SinglePattern` via `E0261`):
                if (self.peekKindNth(1) == .colon_eq or self.peekKindNth(1) == .at) {
                    const sub_cst = try self.startCstNode(.at_pat);
                    var has_err = false;
                    const ident_tok = try self.expectIdentifierWithCasing(
                        .ident,
                        .snake_case,
                        &has_err,
                        "expected `snake_case` pattern binding identifier before `:=`",
                    );
                    if (!has_err) try self.checkSingleCharBinding(ident_tok, 5);
                    return self.parseSubPatternTail(
                        sub_cst,
                        .none,
                        ident_tok,
                        is_binding_slot,
                        is_struct_pat_allowed,
                        &has_err,
                    );
                }

                // Qualified `.` path, variant, constant, or struct destructuring pattern
                // (`Option.Some(x)`, `Ready`, `MAX_RETRIES`, `Point { x, y }`):
                if (self.peekKindNth(1) == .dot or
                    self.peekKindNth(1) == .lparen or
                    (is_struct_pat_allowed and self.peekKindNth(1) == .lbrace) or
                    (!is_binding_slot and (self.peekKind() == .type_ident or self.peekKind() == .const_ident)))
                {
                    const path_cst = try self.startCstNode(.path_pat);
                    var has_err = false;
                    const first_tok = try self.consumeLeaf(.token_leaf, .{});
                    while (self.peekKind() == .dot) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                        if (isIdentifierKind(self.peekKind()) or
                            (isIdentOrModuleSegment(self.peekKind()) and self.peekKindNth(1) == .dot))
                        {
                            _ = try self.consumeLeaf(.token_leaf, .{});
                        } else {
                            has_err = true;
                            try self.emitUnexpectedToken(
                                self.peekTokenIndexNth(0),
                                "expected identifier after `.` in pattern",
                                "missing pattern path segment",
                            );
                            break;
                        }
                    }

                    var payload_pats: std.ArrayList(u32) = .empty;
                    defer payload_pats.deinit(self.ast.allocator);
                    var res_tag: AstTag = .variant_pat;

                    if (self.peekKind() == .lparen) {
                        self.cst.nodes.items(.kind)[path_cst.asInt()] = .variant_pat;
                        try self.parseTuplePatPayload(&payload_pats, is_binding_slot, &has_err);
                    } else if (is_struct_pat_allowed and self.peekKind() == .lbrace) {
                        self.cst.nodes.items(.kind)[path_cst.asInt()] = .struct_pat;
                        res_tag = .struct_pat;
                        try self.parseStructPatPayload(&payload_pats, is_binding_slot, &has_err);
                    }
                    self.cst.finishNode(path_cst, .{ .has_error = has_err });

                    var lhs_op: PackedOperand = .NONE;
                    var rhs_op: PackedOperand = .NONE;
                    if (payload_pats.items.len > 0) {
                        lhs_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(payload_pats.items));
                        rhs_op = .{ .tag = .extra, .payload = @intCast(payload_pats.items.len) };
                    }
                    var path_node = try self.ast.appendNodeWithCst(.{
                        .tag = res_tag,
                        .main_token = first_tok,
                        .lhs = lhs_op,
                        .rhs = rhs_op,
                    }, path_cst);

                    if (payload_pats.items.len == 0 and
                        res_tag == .variant_pat and
                        (self.peekKind() == .dotdoteq or self.peekKind() == .dotdot))
                    {
                        const range_tok = self.peekTokenIndexNth(0);
                        _ = try self.precedeNode(pat_cst_start, pat_ast_start, .range_pat, range_tok);
                        _ = try self.consumeLeaf(.token_leaf, .{});
                        var has_range_err = false;
                        const end_tok = try self.consumePatternRangeEnd(&has_range_err);
                        self.cst.finishNode(pat_cst_start, .{ .has_error = has_range_err });
                        if (!has_range_err) {
                            path_node = try self.ast.appendNodeWithCst(.{
                                .tag = .lit_pat,
                                .main_token = range_tok,
                                .lhs = PackedOperand.initNode(path_node),
                                .rhs = PackedOperand.initToken(end_tok),
                            }, pat_cst_start);
                        }
                    }
                    return path_node;
                }

                var has_err = false;
                const bind_cst = try self.startCstNode(.ident_pat);
                const ident_tok = try self.expectIdentifierWithCasing(
                    .ident,
                    .snake_case,
                    &has_err,
                    "expected `snake_case` pattern binding identifier",
                );
                if (!has_err) try self.checkSingleCharBinding(ident_tok, 5);
                self.cst.finishNode(bind_cst, .{ .has_error = has_err });
                return self.ast.appendNodeWithCst(.{
                    .tag = .bind_pat,
                    .main_token = ident_tok,
                }, bind_cst);
            },
            .fmt_string_lit => {
                const err_tok = self.peekTokenIndexNth(0);
                try self.emitUnexpectedToken(
                    err_tok,
                    "interpolated format string `f\"…\"` is not allowed in pattern position; use plain `\"…\"` instead",
                    "format string `f\"…\"` is not a constant pattern",
                );
                const hole_cst = try self.startCstNode(.invalid_parse_subtree);
                _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                self.cst.finishNode(hole_cst, .{ .has_error = true });
                return self.ast.appendNodeWithCst(.{
                    .tag = .pattern_hole,
                    .main_token = err_tok,
                }, hole_cst);
            },
            else => {
                const err_tok = self.peekTokenIndexNth(0);
                try self.emitUnexpectedToken(
                    err_tok,
                    "expected pattern",
                    "unexpected token in pattern position",
                );
                const hole_cst = try self.startCstNode(.invalid_parse_subtree);
                if (!MATCH_ARM_STOP_SET.contains(self.peekKind()) and !isClosingDelimiter(self.peekKind())) {
                    _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                }
                self.cst.finishNode(hole_cst, .{ .has_error = true });
                return self.ast.appendNodeWithCst(.{
                    .tag = .pattern_hole,
                    .main_token = err_tok,
                }, hole_cst);
            },
        }
    }

    /// Parses `TuplePatPayload = "(" [ Pattern { "," Pattern } [ "," ] ] ")" ;`.
    fn parseTuplePatPayload(
        self: *Parser,
        payload_pats: *std.ArrayList(u32),
        is_binding_slot: bool,
        has_error: *bool,
    ) anyerror!void {
        const open_paren = try self.consumeLeaf(.token_leaf, .{});
        while (self.peekKind() != .rparen and
            self.peekKind() != .rbrace and
            self.peekKind() != .fat_arrow and
            self.peekKind() != .eof)
        {
            const loop_start = self.cursor;
            try payload_pats.append(self.ast.allocator, (try self.parsePattern(is_binding_slot)).asInt());
            if (self.peekKind() == .comma) {
                _ = try self.consumeLeaf(.token_leaf, .{});
            } else {
                break;
            }
            if (self.cursor == loop_start) break;
        }
        try self.expectClosingDelimiter(
            .rparen,
            open_paren,
            has_error,
            "expected `)` to close variant pattern payload",
        );
    }

    /// Parses `StructPatPayload = "{" [ FieldPat { "," FieldPat } [ "," ] ] "}" ;`.
    fn parseStructPatPayload(
        self: *Parser,
        payload_pats: *std.ArrayList(u32),
        is_binding_slot: bool,
        has_error: *bool,
    ) anyerror!void {
        const open_brace = try self.consumeLeaf(.token_leaf, .{});
        while (self.peekKind() != .rbrace and
            self.peekKind() != .fat_arrow and
            self.peekKind() != .eof)
        {
            const loop_start = self.cursor;
            const field_cst = try self.startCstNode(.field_pat);
            var has_field_err = false;

            if (self.peekKind() == .dotdot) {
                _ = try self.consumeLeaf(.token_leaf, .{});
            } else {
                var has_shorthand_mod = false;
                var field_mod_tok: TokenIndex = .none;
                if (self.peekKind() == .kw_var or
                    self.peekKind() == .amp or
                    self.peekKind() == .kw_mut or
                    self.peekKind() == .kw_own or
                    self.isRetiredRefPatAt(0))
                {
                    has_shorthand_mod = true;
                    field_mod_tok = try self.consumePatternBindingModifier(&has_field_err);
                }
                const field_tok = try self.expectIdentifierRefWithCasing(
                    .ident,
                    .snake_case,
                    &has_field_err,
                    "expected `snake_case` field name in struct pattern",
                );
                if (self.peekKind() == .colon_eq or self.peekKind() == .at) {
                    const sub_cst = try self.startCstNode(.at_pat);
                    if (self.peekKind() == .at) {
                        has_field_err = true;
                        const at_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                        const at_span = self.getTokenSpan(at_tok);
                        try self.emitDiagnosticWithFix(
                            .e0261_retired_at_pattern_binding,
                            at_span,
                            "`@` pattern binding has been retired (`DR-32`); write `field := pattern` instead",
                            "retired `@` sub-pattern binding; write `:=`",
                            at_span,
                            ":=",
                            "replace `@` with `:=`",
                        );
                    } else {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                    }
                    const inner_sub = try self.parseSinglePattern(is_binding_slot, true);
                    self.cst.finishNode(sub_cst, .{ .has_error = has_field_err });
                    const sub_bind_node = try self.ast.appendNodeWithCst(.{
                        .tag = .bind_sub_pat,
                        .main_token = field_tok,
                        .lhs = if (!field_mod_tok.isNone()) PackedOperand.initToken(field_mod_tok) else .NONE,
                        .rhs = PackedOperand.initNode(inner_sub),
                    }, field_cst);
                    try payload_pats.append(self.ast.allocator, sub_bind_node.asInt());
                } else if (self.peekKind() == .colon) {
                    const colon_tok = try self.consumeLeaf(.token_leaf, .{});
                    if (has_shorthand_mod) {
                        has_field_err = true;
                        try self.emitUnexpectedToken(
                            colon_tok,
                            "shorthand binding modifier cannot precede `field: pattern` renaming",
                            "move `var` or `&` into the renamed sub-pattern",
                        );
                    }
                    const pat_cst_before = self.cst.countNodes();
                    const sub_pat = try self.parsePattern(is_binding_slot);
                    try payload_pats.append(self.ast.allocator, sub_pat.asInt());
                    if (!has_field_err and self.cst.countNodes() == pat_cst_before + 2 and !sub_pat.isNone()) {
                        const sub_node = self.ast.getNode(sub_pat);
                        if (sub_node.tag == .bind_pat and !sub_node.main_token.isNone() and
                            self.token_buffer.getToken(sub_node.main_token).kind == .ident)
                        {
                            const field_lex = self.getTokenLexeme(field_tok);
                            const bind_lex = self.getTokenLexeme(sub_node.main_token);
                            if (field_lex.len > 0 and std.mem.eql(u8, field_lex, bind_lex)) {
                                const field_span = self.getTokenSpan(field_tok);
                                const bind_span = self.getTokenSpan(sub_node.main_token);
                                const has_cmt = hasCommentMarkerInSlice(
                                    self.source,
                                    field_span.end_byte,
                                    bind_span.end_byte,
                                );
                                try self.recordOrEmitParserLintCandidate(.{
                                    .rule_id = .non_idiomatic_syntax,
                                    .fix_kind = 12,
                                    .start_byte = field_span.start_byte,
                                    .end_byte = bind_span.end_byte,
                                    .node_or_tok = field_cst.asInt(),
                                    .aux_payload = if (has_cmt) std.math.maxInt(u64) else field_span.end_byte,
                                });
                            }
                        }
                    }
                } else {
                    const bind_node = try self.ast.appendNodeWithCst(.{
                        .tag = .bind_pat,
                        .main_token = field_tok,
                    }, field_cst);
                    try payload_pats.append(self.ast.allocator, bind_node.asInt());
                }
            }
            if (has_field_err) has_error.* = true;
            self.cst.finishNode(field_cst, .{ .has_error = has_field_err });

            if (self.peekKind() == .comma) {
                _ = try self.consumeLeaf(.token_leaf, .{});
            } else {
                break;
            }
            if (self.cursor == loop_start) break;
        }
        try self.expectClosingDelimiter(
            .rbrace,
            open_brace,
            has_error,
            "expected `}` to close struct pattern",
        );
    }

    /// Returns `true` if `[` at `peek(0)` starts generic `TypeArgs` under `DR-21` Section 1.3 Rules 1A–1B.
    fn isTypeArgsAfterLBracket(self: *const Parser, opt_lhs_node: ?NodeIndex) bool {
        if (self.peekKind() != .lbracket) return false;
        if (opt_lhs_node) |lhs_id| {
            if (self.hasTrailingTypeLhs(lhs_id)) return true;
        }
        return self.isTypeStart(1);
    }

    /// Returns `true` if the token at `start_lookahead` begins a `Type` (`DR-22` Section 3.3).
    fn isTypeStart(self: *const Parser, start_lookahead: usize) bool {
        var raw_idx: usize = self.peekTokenIndexNth(start_lookahead).asInt();
        var steps: usize = 0;
        while (steps < MAX_TYPE_LOOKAHEAD) : (steps += 1) {
            switch (self.rawTokenKindAt(raw_idx)) {
                .prim_type => {
                    const next_raw = self.advanceNonCarrierRawIndex(raw_idx, 1);
                    if (self.rawTokenKindAt(next_raw) != .dot) return true;
                    var scan_raw: usize = raw_idx;
                    var seg_steps: usize = 0;
                    while (seg_steps < MAX_TYPE_LOOKAHEAD and
                        isIdentOrModuleSegment(self.rawTokenKindAt(scan_raw)) and
                        self.rawTokenKindAt(self.advanceNonCarrierRawIndex(scan_raw, 1)) == .dot) : (seg_steps += 1)
                    {
                        scan_raw = self.advanceNonCarrierRawIndex(scan_raw, 2);
                    }
                    if (scan_raw > raw_idx and self.rawTokenKindAt(scan_raw) == .type_ident) {
                        raw_idx = scan_raw;
                        continue;
                    }
                    return false;
                },
                .kw_self_type => {
                    const next_raw = self.advanceNonCarrierRawIndex(raw_idx, 1);
                    if (self.rawTokenKindAt(next_raw) == .dot) {
                        return self.rawTokenKindAt(self.advanceNonCarrierRawIndex(next_raw, 1)) == .type_ident;
                    }
                    return true;
                },
                .kw_const,
                .kw_own,
                .tilde,
                .kw_fn,
                .kw_unsafe,
                .kw_extern,
                .pipepipe,
                => return true,
                .invalid_token => {
                    const inv_tok = TokenIndex.fromInt(@intCast(self.skipCarrierRawIndex(raw_idx)));
                    if (std.mem.eql(u8, self.getTokenLexeme(inv_tok), "#soa")) {
                        raw_idx = self.advanceNonCarrierRawIndex(raw_idx, 1);
                        continue;
                    }
                    return false;
                },
                .kw_async => {
                    const next_raw = self.advanceNonCarrierRawIndex(raw_idx, 1);
                    if (self.rawTokenKindAt(next_raw) != .dot) return true;
                    var scan_raw: usize = raw_idx;
                    var seg_steps: usize = 0;
                    while (seg_steps < MAX_TYPE_LOOKAHEAD and
                        isIdentOrModuleSegment(self.rawTokenKindAt(scan_raw)) and
                        self.rawTokenKindAt(self.advanceNonCarrierRawIndex(scan_raw, 1)) == .dot) : (seg_steps += 1)
                    {
                        scan_raw = self.advanceNonCarrierRawIndex(scan_raw, 2);
                    }
                    if (scan_raw > raw_idx and self.rawTokenKindAt(scan_raw) == .type_ident) {
                        raw_idx = scan_raw;
                        continue;
                    }
                    if (self.rawTokenKindAt(scan_raw) == .ident) {
                        const tail_tok = TokenIndex.fromInt(@intCast(self.skipCarrierRawIndex(scan_raw)));
                        const tail_lexeme = self.getTokenLexeme(tail_tok);
                        if (CANONICAL_C_TYPE_ALIASES.has(tail_lexeme) or
                            self.allowed_non_canonical_types.contains(tail_lexeme))
                        {
                            const after_tail = self.rawTokenKindAt(
                                self.advanceNonCarrierRawIndex(scan_raw, 1),
                            );
                            return after_tail != .dot and
                                after_tail != .lparen and
                                after_tail != .lbrace;
                        }
                    }
                    return false;
                },
                .at => {
                    const name_raw = self.advanceNonCarrierRawIndex(raw_idx, 1);
                    const name_kind = self.rawTokenKindAt(name_raw);
                    if (name_kind == .lbracket or name_kind == .lparen) {
                        const open_kind = name_kind;
                        const close_kind: TokenKind = if (open_kind == .lbracket) .rbracket else .rparen;
                        var group_depth: u32 = 1;
                        var after_group = self.advanceNonCarrierRawIndex(name_raw, 1);
                        while (steps < MAX_TYPE_LOOKAHEAD and group_depth > 0) : (steps += 1) {
                            const inner_kind = self.rawTokenKindAt(after_group);
                            if (inner_kind == .eof) return false;
                            if (inner_kind == open_kind) {
                                group_depth += 1;
                            } else if (inner_kind == close_kind) {
                                group_depth -= 1;
                            }
                            after_group = self.advanceNonCarrierRawIndex(after_group, 1);
                        }
                        if (group_depth != 0) return false;
                        raw_idx = after_group;
                        continue;
                    }
                    if (!isIdentifierKind(name_kind) and !isKeywordKind(name_kind)) return false;
                    var after_attr = self.advanceNonCarrierRawIndex(name_raw, 1);
                    const attr_name_tok = TokenIndex.fromInt(@intCast(self.skipCarrierRawIndex(name_raw)));
                    const attr_lexeme = self.getTokenLexeme(attr_name_tok);
                    if (std.mem.eql(u8, attr_lexeme, "Type") and
                        self.rawTokenKindAt(after_attr) == .lparen)
                    {
                        return true;
                    }
                    if (std.mem.eql(u8, attr_lexeme, "soa")) {
                        raw_idx = after_attr;
                        continue;
                    }
                    if (self.rawTokenKindAt(after_attr) == .lbracket) return false;
                    if (self.rawTokenKindAt(after_attr) == .lparen) {
                        var paren_depth: u32 = 1;
                        after_attr = self.advanceNonCarrierRawIndex(after_attr, 1);
                        while (steps < MAX_TYPE_LOOKAHEAD and paren_depth > 0) : (steps += 1) {
                            const inner_kind = self.rawTokenKindAt(after_attr);
                            if (inner_kind == .eof) return false;
                            if (inner_kind == .lparen) {
                                paren_depth += 1;
                            } else if (inner_kind == .rparen) {
                                paren_depth -= 1;
                            }
                            after_attr = self.advanceNonCarrierRawIndex(after_attr, 1);
                        }
                        if (paren_depth != 0) return false;
                    }
                    raw_idx = after_attr;
                },
                .star => {
                    const next_raw = self.advanceNonCarrierRawIndex(raw_idx, 1);
                    const next_kind = self.rawTokenKindAt(next_raw);
                    raw_idx = if (next_kind == .kw_mut or next_kind == .kw_const)
                        self.advanceNonCarrierRawIndex(next_raw, 1)
                    else
                        next_raw;
                },
                .pipe => {
                    var scan_raw: usize = self.advanceNonCarrierRawIndex(raw_idx, 1);
                    var pipe_steps: usize = 0;
                    var nested_depth: u32 = 0;
                    while (pipe_steps < MAX_TYPE_LOOKAHEAD) : (pipe_steps += 1) {
                        const tok_kind = self.rawTokenKindAt(scan_raw);
                        if (tok_kind == .eof or tok_kind == .semi or tok_kind == .rbrace) return false;
                        if (nested_depth == 0 and tok_kind == .pipe) {
                            const after_pipe_raw = self.advanceNonCarrierRawIndex(scan_raw, 1);
                            const after_pipe = self.rawTokenKindAt(after_pipe_raw);
                            return after_pipe == .colon or
                                self.isRetiredThinArrowRawAt(after_pipe_raw) or
                                after_pipe == .rbracket or
                                after_pipe == .rparen or
                                after_pipe == .comma or
                                after_pipe == .question or
                                after_pipe == .bang;
                        }
                        if (tok_kind == .lparen or tok_kind == .lbracket) {
                            nested_depth += 1;
                        } else if (tok_kind == .rparen or tok_kind == .rbracket) {
                            if (nested_depth == 0) return false;
                            nested_depth -= 1;
                        }
                        scan_raw = self.advanceNonCarrierRawIndex(scan_raw, 1);
                    }
                    return false;
                },
                .type_ident => {
                    const next_raw = self.advanceNonCarrierRawIndex(raw_idx, 1);
                    const next_kind = self.rawTokenKindAt(next_raw);
                    if (next_kind == .dot or next_kind == .lparen or next_kind == .lbrace) {
                        return false;
                    }
                    if (next_kind == .lbracket) {
                        var scan_raw: usize = self.advanceNonCarrierRawIndex(next_raw, 1);
                        var scan_steps: usize = 0;
                        var bracket_depth: u32 = 1;
                        while (scan_steps < MAX_TYPE_LOOKAHEAD) : (scan_steps += 1) {
                            const tok_kind = self.rawTokenKindAt(scan_raw);
                            if (tok_kind == .eof or tok_kind == .semi or tok_kind == .rbrace) break;
                            if (tok_kind == .lbracket) {
                                bracket_depth += 1;
                            } else if (tok_kind == .rbracket) {
                                bracket_depth -= 1;
                                if (bracket_depth == 0) {
                                    const after_close = self.rawTokenKindAt(
                                        self.advanceNonCarrierRawIndex(scan_raw, 1),
                                    );
                                    if (after_close == .dot or
                                        after_close == .lparen or
                                        after_close == .lbrace)
                                    {
                                        return false;
                                    }
                                    break;
                                }
                            }
                            scan_raw = self.advanceNonCarrierRawIndex(scan_raw, 1);
                        }
                    }
                    return true;
                },
                .amp => {
                    const next_raw = self.advanceNonCarrierRawIndex(raw_idx, 1);
                    const next_kind = self.rawTokenKindAt(next_raw);
                    if (next_kind == .kw_mut) {
                        raw_idx = self.advanceNonCarrierRawIndex(next_raw, 1);
                    } else if (next_kind == .ident) {
                        const next_tok_id = TokenIndex.fromInt(@intCast(self.skipCarrierRawIndex(next_raw)));
                        const after_out = self.advanceNonCarrierRawIndex(next_raw, 1);
                        if (std.mem.eql(u8, self.getTokenLexeme(next_tok_id), "out") and
                            self.rawTokenKindAt(after_out) != .dot)
                        {
                            raw_idx = after_out;
                        } else {
                            raw_idx = next_raw;
                        }
                    } else {
                        raw_idx = next_raw;
                    }
                },
                .lparen => {
                    const next_raw = self.advanceNonCarrierRawIndex(raw_idx, 1);
                    if (self.rawTokenKindAt(next_raw) == .rparen) return true;
                    raw_idx = next_raw;
                },
                .lbracket => {
                    raw_idx = self.advanceNonCarrierRawIndex(raw_idx, 1);
                },
                .ident => {
                    const cur_tok_id = TokenIndex.fromInt(@intCast(self.skipCarrierRawIndex(raw_idx)));
                    const lexeme = self.getTokenLexeme(cur_tok_id);
                    const next_raw = self.advanceNonCarrierRawIndex(raw_idx, 1);
                    const next_kind = self.rawTokenKindAt(next_raw);
                    if ((std.mem.eql(u8, lexeme, "dyn") or std.mem.eql(u8, lexeme, "any")) and
                        (next_kind == .type_ident or next_kind == .kw_self_type or
                            (next_kind == .lparen and
                                self.rawTokenKindAt(self.advanceNonCarrierRawIndex(next_raw, 1)) != .rparen) or
                            (isIdentOrModuleSegment(next_kind) and
                                self.rawTokenKindAt(self.advanceNonCarrierRawIndex(next_raw, 1)) == .dot)))
                    {
                        raw_idx = next_raw;
                        continue;
                    }
                    var scan_raw: usize = raw_idx;
                    var seg_steps: usize = 0;
                    while (seg_steps < MAX_TYPE_LOOKAHEAD and
                        isIdentOrModuleSegment(self.rawTokenKindAt(scan_raw)) and
                        self.rawTokenKindAt(self.advanceNonCarrierRawIndex(scan_raw, 1)) == .dot) : (seg_steps += 1)
                    {
                        scan_raw = self.advanceNonCarrierRawIndex(scan_raw, 2);
                    }
                    if (scan_raw > raw_idx and self.rawTokenKindAt(scan_raw) == .type_ident) {
                        raw_idx = scan_raw;
                        continue;
                    }
                    if (self.rawTokenKindAt(scan_raw) == .ident) {
                        const tail_tok = TokenIndex.fromInt(@intCast(self.skipCarrierRawIndex(scan_raw)));
                        const tail_lexeme = self.getTokenLexeme(tail_tok);
                        if (CANONICAL_C_TYPE_ALIASES.has(tail_lexeme) or
                            self.allowed_non_canonical_types.contains(tail_lexeme))
                        {
                            const after_tail = self.rawTokenKindAt(
                                self.advanceNonCarrierRawIndex(scan_raw, 1),
                            );
                            return after_tail != .dot and
                                after_tail != .lparen and
                                after_tail != .lbrace;
                        }
                    }
                    return false;
                },
                else => return false,
            }
        }
        return false;
    }

    /// Returns `true` if `lhs_node` is a static path or instantiated type (`DR-21` Section 1.3).
    fn isStaticPathExpr(self: *const Parser, lhs_node: NodeIndex) bool {
        if (lhs_node.isNone() or self.has_last_expr_block_body) return false;
        var cur_node_id = lhs_node;
        var is_type_tail_required = false;
        const max_steps: usize = @min(self.ast.countNodes(), self.options.max_depth);
        var step_count: usize = 0;
        while (step_count <= max_steps) : (step_count += 1) {
            if (cur_node_id.isNone()) return false;
            const node = self.ast.getNode(cur_node_id);
            if (isBlockBodiedAstTag(node.tag)) return false;
            switch (node.tag) {
                .ident_expr => {
                    if (node.main_token.isNone()) return false;
                    const kind = self.token_buffer.getToken(node.main_token).kind;
                    return if (is_type_tail_required)
                        kind == .type_ident or kind == .kw_self_type
                    else
                        isIdentifierKind(kind) or kind == .kw_async or
                            kind == .kw_self_type or kind == .prim_type;
                },
                .path_expr => return !is_type_tail_required,
                .ptr_type, .reified_type => return true,
                .field_access => {
                    if (node.lhs.tag != .node or node.rhs.tag != .token) return false;
                    const rhs_kind = self.token_buffer.getToken(TokenIndex.fromInt(node.rhs.payload)).kind;
                    if (is_type_tail_required) {
                        if (rhs_kind != .type_ident) return false;
                        is_type_tail_required = false;
                    } else if (!isIdentifierKind(rhs_kind) and rhs_kind != .kw_async and rhs_kind != .prim_type) {
                        return false;
                    }
                    cur_node_id = NodeIndex.fromInt(node.lhs.payload);
                },
                .generic_call => {
                    if (!self.isBracketOnlyGenericCallCst(cur_node_id)) return false;
                    is_type_tail_required = true;
                    cur_node_id = NodeIndex.fromInt(node.lhs.payload);
                },
                else => return false,
            }
        }
        return false;
    }

    /// Returns `true` if `lhs_node` syntactically ends in a nominal type or `Self` (`DR-21` Rule 1A).
    fn hasTrailingTypeLhs(self: *const Parser, lhs_node: NodeIndex) bool {
        if (lhs_node.isNone() or self.has_last_expr_block_body) return false;
        var cur_node_id = lhs_node;
        const max_steps: usize = @min(self.ast.countNodes(), self.options.max_depth);
        var step_count: usize = 0;
        while (step_count <= max_steps) : (step_count += 1) {
            if (cur_node_id.isNone()) return false;
            const node = self.ast.getNode(cur_node_id);
            switch (node.tag) {
                .ident_expr => {
                    if (node.main_token.isNone()) return false;
                    const kind = self.token_buffer.getToken(node.main_token).kind;
                    return kind == .type_ident or kind == .kw_self_type;
                },
                .ptr_type, .reified_type => return true,
                .field_access => {
                    if (node.lhs.tag != .node or node.rhs.tag != .token) return false;
                    const rhs_kind = self.token_buffer.getToken(TokenIndex.fromInt(node.rhs.payload)).kind;
                    return rhs_kind == .type_ident and
                        self.isStaticPathExpr(NodeIndex.fromInt(node.lhs.payload));
                },
                .generic_call => {
                    if (!self.isBracketOnlyGenericCallCst(cur_node_id)) return false;
                    cur_node_id = NodeIndex.fromInt(node.lhs.payload);
                },
                else => return false,
            }
        }
        return false;
    }

    /// Returns `true` if `node_id` is a `.generic_call` whose CST subtree ends directly at `]` without `(…)`.
    fn isBracketOnlyGenericCallCst(self: *const Parser, node_id: NodeIndex) bool {
        const node = self.ast.getNode(node_id);
        if (node.tag != .generic_call or node.lhs.tag != .node) return false;
        if (node_id.asInt() >= self.ast.ast_to_cst.items.len) return false;
        const cst_idx = self.ast.ast_to_cst.items[node_id.asInt()];
        if (cst_idx.isNone() or cst_idx.asInt() >= self.cst.countNodes()) return false;
        const cst_rec = self.cst.getNode(cst_idx);
        if (cst_rec.kind != .call_expr or cst_rec.subtree_size == 0) return false;
        const last_cst_idx = CstNodeIndex.fromInt(cst_idx.asInt() + cst_rec.subtree_size - 1);
        if (last_cst_idx.asInt() >= self.cst.countNodes()) return false;
        const last_leaf = self.cst.getNode(last_cst_idx);
        if (last_leaf.token.isNone()) return false;
        return self.token_buffer.getToken(last_leaf.token).kind == .rbracket;
    }

    /// Returns `true` if `src[lo..hi)` contains any `//`, `/|`, `/#`, or `/*` comment marker.
    fn hasCommentMarkerInSlice(src: []const u8, lo: u32, hi: u32) bool {
        const clamped_hi = @min(@as(usize, hi), src.len);
        var idx = @min(@as(usize, lo), clamped_hi);
        while (idx + 1 < clamped_hi) : (idx += 1) {
            if (src[idx] == '/') {
                const next_ch = src[idx + 1];
                if (next_ch == '/' or next_ch == '|' or next_ch == '#' or next_ch == '*') return true;
            }
        }
        return false;
    }

    /// Returns the `extra_data` slice belonging to `node_id` given an upper AST node boundary `ast_limit`.
    fn getParserAstExtraSlice(
        self: *const Parser,
        node_id: NodeIndex,
        ast_limit: usize,
        is_rhs: bool,
    ) []const u32 {
        if (node_id.isNone() or node_id.asInt() >= self.ast.countNodes()) return &.{};
        const node = self.ast.getNode(node_id);
        if (!is_rhs and node.lhs.tag == .extra and node.rhs.tag == .extra) {
            const start_idx: usize = node.lhs.payload;
            const end_idx: usize = @min(
                start_idx +| @as(usize, node.rhs.payload),
                self.ast.extra_data.items.len,
            );
            if (start_idx >= end_idx) return &.{};
            return self.ast.extra_data.items[start_idx..end_idx];
        }
        const op = if (is_rhs) node.rhs else node.lhs;
        if (op.tag != .extra) return &.{};
        const start_idx: usize = op.payload;
        var end_idx: usize = self.ast.extra_data.items.len;
        const clamped_ast = @min(ast_limit, self.ast.countNodes());
        var scan_i: usize = node_id.asInt() + 1;
        while (scan_i < clamped_ast) : (scan_i += 1) {
            const other = self.ast.getNode(NodeIndex.fromInt(@intCast(scan_i)));
            if (other.lhs.tag == .extra and other.rhs.tag == .extra) {
                if (other.lhs.payload > start_idx and other.lhs.payload < end_idx) {
                    end_idx = other.lhs.payload;
                }
            } else {
                if (other.lhs.tag == .extra and other.lhs.payload > start_idx and other.lhs.payload < end_idx) {
                    end_idx = other.lhs.payload;
                }
                if (other.rhs.tag == .extra and other.rhs.payload > start_idx and other.rhs.payload < end_idx) {
                    end_idx = other.rhs.payload;
                }
            }
        }
        if (start_idx >= end_idx or end_idx > self.ast.extra_data.items.len) return &.{};
        return self.ast.extra_data.items[start_idx..end_idx];
    }

    /// Counts bound non-`_` identifiers inside `pat_id` (`E0234`).
    fn countBoundPatternIdents(
        self: *const Parser,
        pat_id: NodeIndex,
        ast_limit: usize,
        has_hole: *bool,
        depth: u32,
    ) u32 {
        if (depth >= 128 or pat_id.isNone() or pat_id.asInt() >= self.ast.countNodes()) return 0;
        const node = self.ast.getNode(pat_id);
        return switch (node.tag) {
            .wildcard_pat,
            .int_lit,
            .float_lit,
            .string_lit,
            .byte_string_lit,
            .char_lit,
            .byte_lit,
            .bool_lit,
            .range_expr,
            .path_expr,
            => 0,
            .expr_hole, .pattern_hole, .stmt_hole => {
                has_hole.* = true;
                return 0;
            },
            .bind_pat => blk: {
                if (node.main_token.isNone()) break :blk 0;
                const lex = self.getTokenLexeme(node.main_token);
                break :blk if (lex.len > 0 and !std.mem.eql(u8, lex, "_")) 1 else 0;
            },
            .bind_sub_pat => blk: {
                var count: u32 = 1;
                if (node.rhs.tag == .node) {
                    count += self.countBoundPatternIdents(
                        NodeIndex.fromInt(node.rhs.payload),
                        ast_limit,
                        has_hole,
                        depth + 1,
                    );
                }
                break :blk count;
            },
            .or_pat => blk: {
                var count: u32 = 0;
                if (node.lhs.tag == .node) {
                    count += self.countBoundPatternIdents(
                        NodeIndex.fromInt(node.lhs.payload),
                        ast_limit,
                        has_hole,
                        depth + 1,
                    );
                }
                if (node.rhs.tag == .node) {
                    count += self.countBoundPatternIdents(
                        NodeIndex.fromInt(node.rhs.payload),
                        ast_limit,
                        has_hole,
                        depth + 1,
                    );
                }
                break :blk count;
            },
            .tuple_pat, .slice_pat, .struct_pat, .variant_pat => blk: {
                var count: u32 = 0;
                for (self.getParserAstExtraSlice(pat_id, ast_limit, false)) |raw_child| {
                    count += self.countBoundPatternIdents(
                        NodeIndex.fromInt(raw_child),
                        ast_limit,
                        has_hole,
                        depth + 1,
                    );
                }
                break :blk count;
            },
            else => 0,
        };
    }

    /// Counts non-`_` bound place leaves inside a destructuring assignment LHS (`E0235`).
    fn countBoundAssignPlaceLeaves(
        self: *const Parser,
        lhs_id: NodeIndex,
        has_hole: *bool,
        depth: u32,
    ) u32 {
        if (depth >= 128 or lhs_id.isNone() or lhs_id.asInt() >= self.ast.countNodes()) return 0;
        const ast_limit = self.ast.countNodes();
        const node = self.ast.getNode(lhs_id);
        return switch (node.tag) {
            .wildcard_pat => 0,
            .range_expr => if (node.lhs.tag == .none and node.rhs.tag == .none) 0 else 1,
            .expr_hole, .pattern_hole, .stmt_hole, .incomplete_member_access, .incomplete_call => {
                has_hole.* = true;
                return 0;
            },
            .tuple_lit, .array_lit => blk: {
                var count: u32 = 0;
                for (self.getParserAstExtraSlice(lhs_id, ast_limit, false)) |raw_elem| {
                    count += self.countBoundAssignPlaceLeaves(
                        NodeIndex.fromInt(raw_elem),
                        has_hole,
                        depth + 1,
                    );
                }
                break :blk count;
            },
            .struct_lit => blk: {
                var count: u32 = 0;
                for (self.getParserAstExtraSlice(lhs_id, ast_limit, true)) |raw_field| {
                    count += self.countBoundAssignPlaceLeaves(
                        NodeIndex.fromInt(raw_field),
                        has_hole,
                        depth + 1,
                    );
                }
                break :blk count;
            },
            else => 1,
        };
    }

    /// Returns `true` if the token at `lookahead` unambiguously begins a `Type` where `:` was omitted (`ADR-23F`, `E0236`).
    fn isUnambiguousMissingColonTypeStartAt(
        self: *const Parser,
        lookahead: usize,
        is_closure_param: bool,
    ) bool {
        if (self.peekNth(lookahead).flags.has_leading_newline) return false;
        return switch (self.peekKindNth(lookahead)) {
            .prim_type,
            .type_ident,
            .kw_self_type,
            .amp,
            .kw_own,
            .tilde,
            .lbracket,
            .kw_fn,
            .kw_unsafe,
            .kw_extern,
            => true,
            .at => self.isAtSoaAt(lookahead) or self.isAtReifiedTypeAt(lookahead),
            .invalid_token => self.isRecoveredHashSoaAt(lookahead),
            .star => blk: {
                const after_star = self.peekKindNth(lookahead + 1);
                break :blk after_star == .kw_mut or
                    after_star == .kw_const or
                    self.isTypeStart(lookahead + 1);
            },
            .pipe, .pipepipe => !is_closure_param and self.isTypeStart(lookahead),
            .lparen => self.peekKindNth(lookahead + 1) == .rparen or self.isTypeStart(lookahead + 1),
            .kw_async => self.isTypeStart(lookahead),
            .ident => blk: {
                const lex = self.peekLexemeNth(lookahead);
                if (FOREIGN_TYPE_PREFIX_MODIFIER_MAP.has(lex) and self.isTypeStart(lookahead + 1)) {
                    break :blk true;
                }
                if (CANONICAL_C_TYPE_ALIASES.has(lex) or
                    self.allowed_non_canonical_types.contains(lex) or
                    FOREIGN_LOWERCASE_SCALAR_MAP.has(lex))
                {
                    break :blk true;
                }
                break :blk self.peekKindNth(lookahead + 1) == .dot and self.isTypeStart(lookahead);
            },
            else => false,
        };
    }

    /// Returns `true` if `peek(0)` unambiguously begins a `Type` after an identifier missing `:` (`E0236`).
    fn isUnambiguousMissingColonTypeStart(self: *const Parser, is_closure_param: bool) bool {
        return self.isUnambiguousMissingColonTypeStartAt(0, is_closure_param);
    }

    /// Emits `E0236` (`e0236_missing_colon_before_type`) inserting `:` (or `: ` if adjacent) after `ident_tok`.
    fn emitMissingColonBeforeType(self: *Parser, ident_tok: TokenIndex) !void {
        const ident_span = self.getTokenSpan(ident_tok);
        const next_span = self.getTokenSpan(self.peekTokenIndexNth(0));
        const insert_span = Span.init(self.file_id, ident_span.end_byte, ident_span.end_byte);
        const is_adjacent = next_span.start_byte == ident_span.end_byte;
        const diag_span = Span.init(
            self.file_id,
            ident_span.start_byte,
            @max(ident_span.end_byte, next_span.end_byte),
        );
        try self.emitDiagnosticWithFix(
            .e0236_missing_colon_before_type,
            diag_span,
            "missing `:` separator before type annotation (`ADR-23F`); write `name: Type`",
            "insert `:` between identifier and type",
            insert_span,
            if (is_adjacent) ": " else ":",
            "insert `:` before type annotation",
        );
    }

    /// Returns `true` if `peek(start_off)` begins an unwrapped `["var"] IDENT [":" Type] ":="` binding (`SW-035`).
    fn isBareWalrusAt(self: *const Parser, start_off: usize) bool {
        const first_kind = self.peekKindNth(start_off);
        const ident_off = if (first_kind == .kw_var) start_off + 1 else start_off;
        if (!isIdentifierKind(self.peekKindNth(ident_off))) return false;
        const after_ident_off = ident_off + 1;
        const second_kind = self.peekKindNth(after_ident_off);
        if (second_kind == .colon_eq) return true;
        const is_missing_colon_ty = second_kind != .colon and
            self.isUnambiguousMissingColonTypeStartAt(after_ident_off, false);
        if (second_kind != .colon and !is_missing_colon_ty) return false;

        if (second_kind == .colon) {
            const third_kind = self.peekKindNth(after_ident_off + 1);
            if (third_kind == .kw_for or
                third_kind == .kw_while or
                third_kind == .kw_loop or
                third_kind == .kw_match or
                (third_kind == .kw_comptime and self.peekKindNth(after_ident_off + 2) == .kw_for))
            {
                return false;
            }
        }

        var scan_off: usize = if (second_kind == .colon) after_ident_off + 1 else after_ident_off;
        var steps: usize = 0;
        var delim_depth: u32 = 0;
        while (steps < MAX_TYPE_LOOKAHEAD) : (steps += 1) {
            const cur_kind = self.peekKindNth(scan_off);
            if (delim_depth == 0) {
                if (cur_kind == .colon_eq) return true;
                if (cur_kind == .rparen or
                    cur_kind == .comma or
                    cur_kind == .semi or
                    cur_kind == .lbrace or
                    cur_kind == .rbrace or
                    cur_kind == .eof)
                {
                    return false;
                }
            }
            if (cur_kind == .lparen or cur_kind == .lbracket or cur_kind == .lbrace) {
                delim_depth += 1;
            } else if (cur_kind == .rparen or cur_kind == .rbracket or cur_kind == .rbrace) {
                if (delim_depth == 0) return false;
                delim_depth -= 1;
            }
            scan_off += 1;
        }
        return false;
    }

    /// Returns `true` if `(` at `peek(0)` starts a `WalrusCondExpr` (`([var] x [: T] := expr)`).
    fn isWalrusAfterLParen(self: *const Parser) bool {
        if (self.peekKind() != .lparen) return false;
        if (self.peekKindNth(1) == .kw_var) return true;
        return self.isBareWalrusAt(1);
    }

    /// Returns `true` if `peek(0)` starts a retired colon-labeled loop, `match`, or `{ … }` block (`E0260`).
    fn isLabeledLoopStart(self: *const Parser) bool {
        if (self.peekKind() != .ident or self.peekKindNth(1) != .colon) return false;
        return switch (self.peekKindNth(2)) {
            .kw_for, .kw_while, .kw_loop, .kw_match, .lbrace => true,
            .kw_comptime => self.peekKindNth(3) == .kw_for,
            else => false,
        };
    }

    /// Returns `true` if `{` at `peek(0)` in a `with` slot binding is a `StructLiteral` followed by `,`, `{`, or continuation (`ADR-26A.4`).
    fn isWithStructLitFollowedByContinuation(self: *const Parser) bool {
        if (!self.isStructLiteralBrace()) return false;
        var scan_off: usize = 1;
        var brace_depth: u32 = 1;
        var steps: usize = 0;
        while (steps < 512 and brace_depth > 0) : (steps += 1) {
            const cur_kind = self.peekKindNth(scan_off);
            if (cur_kind == .eof) return false;
            if (cur_kind == .lbrace) {
                brace_depth += 1;
            } else if (cur_kind == .rbrace) {
                brace_depth -= 1;
            }
            scan_off += 1;
        }
        if (brace_depth != 0) return false;
        const after_kind = self.peekKindNth(scan_off);
        if (after_kind == .lbrace) return true;
        if (after_kind == .comma) {
            return (self.peekKindNth(scan_off + 1) == .kw_context and
                self.peekKindNth(scan_off + 2) == .dot) or
                self.peekKindNth(scan_off + 1) == .lbrace;
        }
        const is_cont_head = after_kind == .dot or
            after_kind == .question or
            after_kind == .lparen or
            after_kind == .lbracket or
            getInfixBindingPower(after_kind) != null;
        if (!is_cont_head) return false;

        var nest_depth: u32 = 0;
        var tail_steps: usize = 0;
        while (tail_steps < 256) : (tail_steps += 1) {
            const tk = self.peekKindNth(scan_off);
            if (tk == .eof) return false;
            if (nest_depth == 0) {
                if (tk == .lbrace) return true;
                if (tk == .comma) {
                    return (self.peekKindNth(scan_off + 1) == .kw_context and
                        self.peekKindNth(scan_off + 2) == .dot) or
                        self.peekKindNth(scan_off + 1) == .lbrace;
                }
                if (tk == .semi or tk == .rparen or tk == .rbracket or tk == .rbrace or tk == .fat_arrow) {
                    return false;
                }
            }
            if (tk == .lparen or tk == .lbracket or tk == .lbrace) {
                nest_depth += 1;
            } else if (tk == .rparen or tk == .rbracket or tk == .rbrace) {
                if (nest_depth == 0) return false;
                nest_depth -= 1;
            }
            scan_off += 1;
        }
        return false;
    }

    /// Returns `true` if `peek(lookahead)` and `peek(lookahead + 1)` form a byte-adjacent retired `|>` pipeline operator (`DR-32`, `E0264`).
    fn isRetiredPipeGtAt(self: *const Parser, lookahead: usize) bool {
        if (self.peekKindNth(lookahead) != .pipe or self.peekKindNth(lookahead + 1) != .gt) return false;
        const pipe_span = self.getTokenSpan(self.peekTokenIndexNth(lookahead));
        const gt_span = self.getTokenSpan(self.peekTokenIndexNth(lookahead + 1));
        return pipe_span.end_byte == gt_span.start_byte;
    }

    /// Returns `true` if `{` at `peek(0)` starts a `StructLiteral` (`{}`, `{ ..x }`, `{ a: 1 }`, `{ a, }`).
    fn isStructLiteralBrace(self: *const Parser) bool {
        if (self.peekKind() != .lbrace) return false;
        const first_inside = self.peekKindNth(1);
        if (first_inside == .rbrace or first_inside == .dotdot) return true;
        if (isIdentifierKind(first_inside)) {
            const second_inside = self.peekKindNth(2);
            return second_inside == .colon or second_inside == .comma or second_inside == .rbrace;
        }
        return false;
    }

    /// Parses an expression at minimum binding power `0` (`is_struct_lit_allowed = true` for `Expr`, `false` for `ExprNoStruct`).
    pub fn parseExpr(self: *Parser, is_struct_lit_allowed: bool) anyerror!NodeIndex {
        return self.parseExprBp(0, is_struct_lit_allowed);
    }

    /// Parses a Pratt precedence-climbing expression with `min_bp` (`DR-03` Section 5.3).
    pub fn parseExprBp(self: *Parser, min_bp: u8, is_struct_lit_allowed: bool) anyerror!NodeIndex {
        try self.flushCarrierTokens();
        const lhs_cst_start = CstNodeIndex.fromInt(@intCast(self.cst.countNodes()));
        const lhs_ast_start = self.ast.countNodes();

        self.pushState(.expr_pratt_loop, lhs_cst_start) catch |err| switch (err) {
            error.ParseDepthExceeded => {
                const hole_cst = try self.startCstNode(.invalid_parse_subtree);
                return self.recoverDepthOverflow(hole_cst, EXPR_SYNC_STOP_SET, .expr_hole);
            },
            else => return err,
        };
        var chain_pushes: usize = 0;
        defer self.popStates(1 + chain_pushes);

        var lhs_node = try self.parsePrefixExpr(is_struct_lit_allowed);

        while (!self.is_recovering_depth_overflow) {
            const cur_kind = self.peekKind();

            // [1] Tier 14 Postfix Operators (`l_bp = 28`):
            if (28 >= min_bp) {
                if (cur_kind == .question) {
                    self.pushState(.expr_pratt_loop, lhs_cst_start) catch |err| switch (err) {
                        error.ParseDepthExceeded => {
                            _ = try self.precedeNode(
                                lhs_cst_start,
                                lhs_ast_start,
                                .invalid_parse_subtree,
                                self.peekTokenIndexNth(0),
                            );
                            return self.recoverDepthOverflow(
                                lhs_cst_start,
                                EXPR_SYNC_STOP_SET,
                                .expr_hole,
                            );
                        },
                        else => return err,
                    };
                    chain_pushes += 1;

                    const q_tok = self.peekTokenIndexNth(0);
                    _ = try self.precedeNode(lhs_cst_start, lhs_ast_start, .postfix_try_expr, q_tok);
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    self.cst.finishNode(lhs_cst_start, .{});
                    self.has_last_expr_block_body = false;
                    lhs_node = try self.ast.appendNodeWithCst(.{
                        .tag = .try_expr,
                        .main_token = q_tok,
                        .lhs = PackedOperand.initNode(lhs_node),
                    }, lhs_cst_start);
                    continue;
                }

                if (cur_kind == .dot) {
                    const after_dot = self.peekKindNth(1);
                    if ((self.has_last_expr_block_body or
                        self.isBlockBodiedExprNode(lhs_node)) and
                        (after_dot == .type_ident or after_dot == .const_ident))
                    {
                        break;
                    }

                    self.pushState(.expr_pratt_loop, lhs_cst_start) catch |err| switch (err) {
                        error.ParseDepthExceeded => {
                            _ = try self.precedeNode(
                                lhs_cst_start,
                                lhs_ast_start,
                                .invalid_parse_subtree,
                                self.peekTokenIndexNth(0),
                            );
                            return self.recoverDepthOverflow(
                                lhs_cst_start,
                                EXPR_SYNC_STOP_SET,
                                .expr_hole,
                            );
                        },
                        else => return err,
                    };
                    chain_pushes += 1;

                    lhs_node = try self.parseDotPostfix(
                        lhs_node,
                        lhs_cst_start,
                        lhs_ast_start,
                        is_struct_lit_allowed,
                    );
                    continue;
                }

                if (cur_kind == .lbracket) {
                    if (self.is_in_stmt_lhs and
                        (self.has_last_expr_block_body or self.isBlockBodiedExprNode(lhs_node)))
                    {
                        break;
                    }
                    self.pushState(.expr_pratt_loop, lhs_cst_start) catch |err| switch (err) {
                        error.ParseDepthExceeded => {
                            _ = try self.precedeNode(
                                lhs_cst_start,
                                lhs_ast_start,
                                .invalid_parse_subtree,
                                self.peekTokenIndexNth(0),
                            );
                            return self.recoverDepthOverflow(
                                lhs_cst_start,
                                EXPR_SYNC_STOP_SET,
                                .expr_hole,
                            );
                        },
                        else => return err,
                    };
                    chain_pushes += 1;

                    lhs_node = try self.parseBracketPostfix(
                        lhs_node,
                        lhs_cst_start,
                        lhs_ast_start,
                        is_struct_lit_allowed,
                    );
                    continue;
                }

                if (cur_kind == .lparen) {
                    if (self.is_in_stmt_lhs and
                        (self.has_last_expr_block_body or self.isBlockBodiedExprNode(lhs_node)))
                    {
                        break;
                    }
                    self.pushState(.expr_pratt_loop, lhs_cst_start) catch |err| switch (err) {
                        error.ParseDepthExceeded => {
                            _ = try self.precedeNode(
                                lhs_cst_start,
                                lhs_ast_start,
                                .invalid_parse_subtree,
                                self.peekTokenIndexNth(0),
                            );
                            return self.recoverDepthOverflow(
                                lhs_cst_start,
                                EXPR_SYNC_STOP_SET,
                                .expr_hole,
                            );
                        },
                        else => return err,
                    };
                    chain_pushes += 1;

                    lhs_node = try self.parseCallPostfix(
                        lhs_node,
                        lhs_cst_start,
                        lhs_ast_start,
                        is_struct_lit_allowed,
                    );
                    continue;
                }

                const can_with_struct_lit = self.is_in_with_binding_val and
                    self.isWithStructLitFollowedByContinuation();
                if (cur_kind == .lbrace and
                    (is_struct_lit_allowed or can_with_struct_lit) and
                    !self.has_last_expr_block_body and
                    self.hasTrailingTypeLhs(lhs_node))
                {
                    self.pushState(.expr_pratt_loop, lhs_cst_start) catch |err| switch (err) {
                        error.ParseDepthExceeded => {
                            _ = try self.precedeNode(
                                lhs_cst_start,
                                lhs_ast_start,
                                .invalid_parse_subtree,
                                self.peekTokenIndexNth(0),
                            );
                            return self.recoverDepthOverflow(
                                lhs_cst_start,
                                EXPR_SYNC_STOP_SET,
                                .expr_hole,
                            );
                        },
                        else => return err,
                    };
                    chain_pushes += 1;

                    const lbrace_tok = self.peekTokenIndexNth(0);
                    var has_lit_err = false;
                    if (self.isStructLiteralBrace()) {
                        _ = try self.precedeNode(
                            lhs_cst_start,
                            lhs_ast_start,
                            .struct_lit_expr,
                            lbrace_tok,
                        );
                        var field_nodes: std.ArrayList(u32) = .empty;
                        defer field_nodes.deinit(self.ast.allocator);
                        const saved_cond_header = self.is_in_cond_header;
                        self.is_in_cond_header = false;
                        try self.parseStructLiteralBody(&field_nodes, &has_lit_err);
                        self.is_in_cond_header = saved_cond_header;
                        self.cst.finishNode(lhs_cst_start, .{ .has_error = has_lit_err });
                        self.has_last_expr_block_body = false;

                        var rhs_op: PackedOperand = .NONE;
                        if (field_nodes.items.len > 0) {
                            rhs_op = PackedOperand.initExtra(
                                try self.ast.appendExtraSlice(field_nodes.items),
                            );
                        }
                        lhs_node = try self.ast.appendNodeWithCst(.{
                            .tag = .struct_lit,
                            .main_token = lbrace_tok,
                            .lhs = PackedOperand.initNode(lhs_node),
                            .rhs = rhs_op,
                        }, lhs_cst_start);
                        continue;
                    }

                    _ = try self.precedeNode(
                        lhs_cst_start,
                        lhs_ast_start,
                        .view_block_expr,
                        lbrace_tok,
                    );
                    const vb_node = try self.parseBlock();
                    self.cst.finishNode(lhs_cst_start, .{ .has_error = has_lit_err });
                    self.has_last_expr_block_body = true;
                    lhs_node = try self.ast.appendNodeWithCst(.{
                        .tag = .call_expr,
                        .main_token = lbrace_tok,
                        .lhs = PackedOperand.initNode(lhs_node),
                        .rhs = PackedOperand.initNode(vb_node),
                    }, lhs_cst_start);
                    continue;
                }
            }

            // [2] Reject bare unparenthesized `:=` bindings (`E0215`) cleanly without cascading:
            if (cur_kind == .colon_eq) {
                self.is_in_stmt_lhs = false;
                self.is_in_lhs_place = false;
                const walrus_tok = self.peekTokenIndexNth(0);
                try self.emitWalrusPositionError(
                    self.getTokenSpan(walrus_tok),
                    "unparenthesized `:=` binding is not allowed here",
                    "wrap condition binding in parentheses: `(x := expr)` inside `if`/`while`, or use `let`/`var` with `=` for a statement",
                );
                _ = try self.precedeNode(lhs_cst_start, lhs_ast_start, .invalid_parse_subtree, walrus_tok);
                _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                const saved_cond_header = self.is_in_cond_header;
                self.is_in_cond_header = false;
                _ = try self.parseExprBp(1, is_struct_lit_allowed);
                self.is_in_cond_header = saved_cond_header;
                self.cst.finishNode(lhs_cst_start, .{ .has_error = true });
                self.has_last_expr_block_body = false;
                lhs_node = try self.ast.appendNodeWithCst(.{
                    .tag = .expr_hole,
                    .main_token = walrus_tok,
                }, lhs_cst_start);
                continue;
            }

            // [3] Break on outer statement-level assignment, or reject nested assignment inside expressions:
            if (isAssignOp(cur_kind)) {
                if (self.is_in_stmt_lhs) break;
                self.is_in_lhs_place = false;
                const assign_tok = self.peekTokenIndexNth(0);
                try self.emitUnexpectedToken(
                    assign_tok,
                    "assignment is a statement in CoreX and cannot be nested inside an expression",
                    "unexpected assignment operator in expression",
                );
                _ = try self.precedeNode(lhs_cst_start, lhs_ast_start, .infix_expr, assign_tok);
                _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                const rhs_node = try self.parseExprBp(1, is_struct_lit_allowed);
                self.cst.finishNode(lhs_cst_start, .{ .has_error = true });
                lhs_node = try self.ast.appendNodeWithCst(.{
                    .tag = .expr_hole,
                    .main_token = assign_tok,
                    .lhs = PackedOperand.initNode(lhs_node),
                    .rhs = PackedOperand.initNode(rhs_node),
                }, lhs_cst_start);
                continue;
            }

            // [3b] Retired infix `||` (`ADR-22A`, `E0219`); preserve newline 0-arg closure after block expr:
            if (cur_kind == .pipepipe and 2 >= min_bp) {
                if ((self.has_last_expr_block_body or
                    self.isBlockBodiedExprNode(lhs_node)) and
                    self.peekNth(0).flags.has_leading_newline)
                {
                    break;
                }
                self.is_in_stmt_lhs = false;
                self.is_in_lhs_place = false;

                self.pushState(.expr_pratt_loop, lhs_cst_start) catch |err| switch (err) {
                    error.ParseDepthExceeded => {
                        _ = try self.precedeNode(
                            lhs_cst_start,
                            lhs_ast_start,
                            .invalid_parse_subtree,
                            self.peekTokenIndexNth(0),
                        );
                        return self.recoverDepthOverflow(
                            lhs_cst_start,
                            EXPR_SYNC_STOP_SET,
                            .expr_hole,
                        );
                    },
                    else => return err,
                };
                chain_pushes += 1;

                const op_tok = self.peekTokenIndexNth(0);
                _ = try self.precedeNode(lhs_cst_start, lhs_ast_start, .infix_expr, op_tok);
                _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                try self.emitRetiredLogicalOr(op_tok);
                const rhs_node = try self.parseExprBp(3, is_struct_lit_allowed);
                self.cst.finishNode(lhs_cst_start, .{ .has_error = true });
                self.has_last_expr_block_body = false;
                lhs_node = try self.ast.appendNodeWithCst(.{
                    .tag = .binary_expr,
                    .main_token = op_tok,
                    .lhs = PackedOperand.initNode(lhs_node),
                    .rhs = PackedOperand.initNode(rhs_node),
                }, lhs_cst_start);
                continue;
            }

            // [3c] Retired `|>` pipeline operator (`DR-32` `ADR-32D`, `E0264` -> `AstTag.pipe_expr` for `UR-32-05`):
            if (self.isRetiredPipeGtAt(0)) {
                if (10 < min_bp) break;
                self.is_in_stmt_lhs = false;
                self.is_in_lhs_place = false;

                self.pushState(.expr_pratt_loop, lhs_cst_start) catch |err| switch (err) {
                    error.ParseDepthExceeded => {
                        _ = try self.precedeNode(
                            lhs_cst_start,
                            lhs_ast_start,
                            .invalid_parse_subtree,
                            self.peekTokenIndexNth(0),
                        );
                        return self.recoverDepthOverflow(
                            lhs_cst_start,
                            EXPR_SYNC_STOP_SET,
                            .expr_hole,
                        );
                    },
                    else => return err,
                };
                chain_pushes += 1;

                const pipe_tok = self.peekTokenIndexNth(0);
                const gt_tok = self.peekTokenIndexNth(1);
                const pipe_gt_span = Span.init(
                    self.file_id,
                    self.getTokenSpan(pipe_tok).start_byte,
                    self.getTokenSpan(gt_tok).end_byte,
                );
                _ = try self.precedeNode(lhs_cst_start, lhs_ast_start, .infix_expr, pipe_tok);
                _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                _ = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                try self.emitDiagnosticWithFix(
                    .e0264_retired_pipeline_operator,
                    pipe_gt_span,
                    "`|>` pipeline operator has been retired (`DR-32`); call `.method()` directly or pass arguments explicitly",
                    "retired `|>` pipeline operator",
                    null,
                    null,
                    null,
                );
                const rhs_node = try self.parseExprBp(11, is_struct_lit_allowed);
                self.cst.finishNode(lhs_cst_start, .{ .has_error = true });
                self.has_last_expr_block_body = false;
                lhs_node = try self.ast.appendNodeWithCst(.{
                    .tag = .pipe_expr,
                    .main_token = pipe_tok,
                    .lhs = PackedOperand.initNode(lhs_node),
                    .rhs = PackedOperand.initNode(rhs_node),
                }, lhs_cst_start);
                continue;
            }

            // [4] Infix Operators (Tiers 12 down to 1):
            if (cur_kind == .caret and
                (self.has_last_expr_block_body or self.isBlockBodiedExprNode(lhs_node)) and
                (self.peekNth(0).flags.has_leading_newline or
                    (isIdentifierKind(self.peekKindNth(1)) and
                        switch (self.peekKindNth(2)) {
                            .kw_for, .kw_while, .kw_loop, .kw_match, .lbrace, .kw_comptime => true,
                            else => false,
                        })))
            {
                break;
            }
            if (getInfixBindingPower(cur_kind)) |bp_info| {
                if (bp_info.left_bp < min_bp) break;
                self.is_in_stmt_lhs = false;
                self.is_in_lhs_place = false;

                self.pushState(.expr_pratt_loop, lhs_cst_start) catch |err| switch (err) {
                    error.ParseDepthExceeded => {
                        _ = try self.precedeNode(
                            lhs_cst_start,
                            lhs_ast_start,
                            .invalid_parse_subtree,
                            self.peekTokenIndexNth(0),
                        );
                        return self.recoverDepthOverflow(
                            lhs_cst_start,
                            EXPR_SYNC_STOP_SET,
                            .expr_hole,
                        );
                    },
                    else => return err,
                };
                chain_pushes += 1;

                if (cur_kind == .kw_as) {
                    const lhs_first_tok = if (lhs_cst_start.asInt() < self.cst.countNodes())
                        self.cst.getNode(lhs_cst_start).token
                    else
                        TokenIndex.none;
                    const as_tok = self.peekTokenIndexNth(0);
                    const as_span = self.getTokenSpan(as_tok);
                    _ = try self.precedeNode(lhs_cst_start, lhs_ast_start, .cast_expr, as_tok);
                    _ = try self.consumeLeaf(.token_leaf, .{});

                    var cast_main_tok = as_tok;
                    var has_cast_err = false;
                    const next_kind = self.peekKind();
                    if (next_kind == .percent or next_kind == .pipe or next_kind == .question) {
                        const sigil_peek = self.peekTokenIndexNth(0);
                        const sigil_span = self.getTokenSpan(sigil_peek);
                        if (sigil_span.start_byte == as_span.end_byte) {
                            cast_main_tok = try self.consumeLeaf(.token_leaf, .{});
                        } else {
                            has_cast_err = true;
                            cast_main_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                            const gap_span = Span.init(self.file_id, as_span.end_byte, sigil_span.start_byte);
                            const has_gap_cmt = hasCommentMarkerInSlice(
                                self.source,
                                as_span.end_byte,
                                sigil_span.start_byte,
                            );
                            const modal_text = syntax_arenas.CastMode.fromTokenKind(next_kind).asOpText();
                            if (self.diagnostic_sink) |sink| {
                                const msg = try std.fmt.allocPrint(
                                    sink.arena.asAllocator(),
                                    "whitespace is not allowed inside modal cast operator `{s}` (`DR-31` `ADR-31A`)",
                                    .{modal_text},
                                );
                                try self.emitDiagnosticWithFix(
                                    .e0255_invalid_modal_cast_syntax,
                                    Span.init(self.file_id, as_span.start_byte, sigil_span.end_byte),
                                    msg,
                                    "remove whitespace between `as` and modal sigil",
                                    gap_span,
                                    if (has_gap_cmt) null else "",
                                    "delete whitespace inside modal cast operator",
                                );
                            }
                        }
                    } else if (next_kind == .bang and
                        self.getTokenSpan(self.peekTokenIndexNth(0)).start_byte == as_span.end_byte)
                    {
                        has_cast_err = true;
                        const bang_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                        try self.emitDiagnosticWithFix(
                            .e0255_invalid_modal_cast_syntax,
                            Span.init(self.file_id, as_span.start_byte, self.getTokenSpan(bang_tok).end_byte),
                            "`as!` is not a CoreX modal cast operator (`DR-31` `ADR-31A`); " ++
                                "use `as` (lossless), `as%` (modular/lossy), `as|` (saturating), or `as?` (checked `T?`)",
                            "unknown `as!` cast operator",
                            null,
                            null,
                            null,
                        );
                    }

                    const target_first_tok = self.peekTokenIndexNth(0);
                    const target_start_byte = self.getTokenSpan(target_first_tok).start_byte;
                    const target_ty = try self.parseNonCallablePrimaryType();
                    const target_end_byte = self.prevNonCarrierTokenEndByte(target_start_byte);

                    if (self.peekKind() == .question) {
                        has_cast_err = true;
                        const trail_q_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                        const trail_q_span = self.getTokenSpan(trail_q_tok);
                        const is_checked_cast = self.token_buffer.getToken(cast_main_tok).kind == .question;
                        const lhs_start_byte = if (!lhs_first_tok.isNone())
                            self.getTokenSpan(lhs_first_tok).start_byte
                        else
                            as_span.start_byte;
                        if (is_checked_cast) {
                            const full_span = Span.init(self.file_id, lhs_start_byte, trail_q_span.end_byte);
                            const opt_fix = if (self.diagnostic_sink) |sink|
                                (if (lhs_start_byte < target_end_byte and
                                    @as(usize, target_end_byte) <= self.source.len and
                                    !hasCommentMarkerInSlice(self.source, lhs_start_byte, trail_q_span.end_byte))
                                    try std.fmt.allocPrint(
                                        sink.arena.asAllocator(),
                                        "({s})?",
                                        .{self.source[lhs_start_byte..target_end_byte]},
                                    )
                                else
                                    null)
                            else
                                null;
                            try self.emitDiagnosticWithFix(
                                .e0255_invalid_modal_cast_syntax,
                                trail_q_span,
                                "unparenthesized trailing `?` after `as?` cast target is ambiguous with " ++
                                    "option propagation (`DR-31` `ADR-31A`); write `(x as? T)?`",
                                "parenthesize `(x as? T)?` to propagate checked cast failure",
                                full_span,
                                opt_fix,
                                "wrap checked cast in parentheses before `?`",
                            );
                        } else {
                            const target_q_span = Span.init(self.file_id, target_start_byte, trail_q_span.end_byte);
                            const opt_fix = if (self.diagnostic_sink) |sink|
                                (if (target_start_byte < trail_q_span.end_byte and
                                    @as(usize, trail_q_span.end_byte) <= self.source.len and
                                    !hasCommentMarkerInSlice(self.source, target_start_byte, trail_q_span.end_byte))
                                    try std.fmt.allocPrint(
                                        sink.arena.asAllocator(),
                                        "({s})",
                                        .{self.source[target_start_byte..trail_q_span.end_byte]},
                                    )
                                else
                                    null)
                            else
                                null;
                            try self.emitDiagnosticWithFix(
                                .e0255_invalid_modal_cast_syntax,
                                trail_q_span,
                                "unparenthesized trailing `?` after cast target is ambiguous with `?` " ++
                                    "propagation (`DR-31` `ADR-31A`); parenthesize `(x as T)?` or `x as (T?)`",
                                "add explicit parentheses around cast or optional target type",
                                target_q_span,
                                opt_fix,
                                "parenthesize optional cast target type",
                            );
                        }
                    }

                    self.cst.finishNode(lhs_cst_start, .{ .has_error = has_cast_err });
                    self.has_last_expr_block_body = false;
                    lhs_node = try self.ast.appendNodeWithCst(.{
                        .tag = .cast_expr,
                        .main_token = cast_main_tok,
                        .lhs = PackedOperand.initNode(lhs_node),
                        .rhs = PackedOperand.initNode(target_ty),
                    }, lhs_cst_start);
                    continue;
                }

                if (cur_kind == .kw_orelse) {
                    const orelse_tok = self.peekTokenIndexNth(0);
                    _ = try self.precedeNode(lhs_cst_start, lhs_ast_start, .infix_expr, orelse_tok);
                    _ = try self.consumeLeaf(.token_leaf, .{});

                    var is_rhs_block = false;
                    const fallback_node = if (self.peekKind() == .lbrace) blk: {
                        is_rhs_block = true;
                        break :blk try self.parseBlock();
                    } else blk: {
                        const rhs_expr = try self.parseExprBp(bp_info.right_bp, is_struct_lit_allowed);
                        is_rhs_block = self.has_last_expr_block_body;
                        break :blk rhs_expr;
                    };

                    self.cst.finishNode(lhs_cst_start, .{});
                    self.has_last_expr_block_body = is_rhs_block;
                    lhs_node = try self.ast.appendNodeWithCst(.{
                        .tag = .binary_expr,
                        .main_token = orelse_tok,
                        .lhs = PackedOperand.initNode(lhs_node),
                        .rhs = PackedOperand.initNode(fallback_node),
                    }, lhs_cst_start);
                    continue;
                }

                if (cur_kind == .kw_catch) {
                    const catch_tok = self.peekTokenIndexNth(0);
                    var has_catch_err = false;
                    _ = try self.precedeNode(lhs_cst_start, lhs_ast_start, .infix_expr, catch_tok);
                    _ = try self.consumeLeaf(.token_leaf, .{});

                    if (self.peekKind() == .pipe) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                        if (self.peekKind() == .kw_var) {
                            _ = try self.consumeLeaf(.token_leaf, .{});
                        } else if (self.peekKind() == .amp) {
                            const amp_tok = try self.consumeLeaf(.token_leaf, .{});
                            if (self.peekKind() == .kw_mut) {
                                has_catch_err = true;
                                const mut_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                                const bad_span = Span.init(
                                    self.file_id,
                                    self.getTokenSpan(amp_tok).start_byte,
                                    self.getTokenSpan(mut_tok).end_byte,
                                );
                                try self.emitDiagnosticWithFix(
                                    .e0459_invalid_error_capture_or_for_own,
                                    bad_span,
                                    "`catch |&mut err|` mutable reference capture is forbidden (`DR-32`); " ++
                                        "write `|var err|` for local mutation or `|&err|` for shared borrow",
                                    "invalid `&mut` modifier on `catch` capture",
                                    bad_span,
                                    "var",
                                    "replace `&mut` with `var`",
                                );
                            }
                        } else if (self.peekKind() == .kw_mut or
                            self.peekKind() == .kw_own or
                            self.isRetiredRefPatAt(0))
                        {
                            has_catch_err = true;
                            const first_mod = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                            var last_mod = first_mod;
                            if (self.peekKind() == .kw_mut) {
                                last_mod = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                            }
                            try self.emitDiagnosticWithFix(
                                .e0459_invalid_error_capture_or_for_own,
                                Span.init(
                                    self.file_id,
                                    self.getTokenSpan(first_mod).start_byte,
                                    self.getTokenSpan(last_mod).end_byte,
                                ),
                                "invalid `catch` error capture modifier (`DR-32`); only `|err|`, `|var err|`, or `|&err|` is allowed",
                                "invalid modifier on `catch` capture",
                                null,
                                null,
                                null,
                            );
                        }
                        if (self.peekKind() == .underscore) {
                            _ = try self.consumeLeaf(.token_leaf, .{});
                        } else {
                            const cap_tok = try self.expectIdentifierWithCasing(
                                .ident,
                                .snake_case,
                                &has_catch_err,
                                "expected `snake_case` error capture identifier after `catch |`",
                            );
                            if (!has_catch_err) try self.checkSingleCharBinding(cap_tok, 6);
                        }
                        if (self.peekKind() == .colon) {
                            has_catch_err = true;
                            const colon_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                            _ = try self.parseType();
                            const colon_span = self.getTokenSpan(colon_tok);
                            const end_b = self.prevNonCarrierTokenEndByte(colon_span.end_byte);
                            try self.emitDiagnosticWithFix(
                                .e0459_invalid_error_capture_or_for_own,
                                Span.init(self.file_id, colon_span.start_byte, end_b),
                                "type annotations are not allowed on `catch` error captures (`DR-32`); " ++
                                    "parenthesize `catch (|x: T| …)` if passing a closure fallback",
                                "unexpected `: Type` in `catch` error capture",
                                Span.init(self.file_id, colon_span.start_byte, end_b),
                                "",
                                "remove type annotation from `catch` capture",
                            );
                        }
                        _ = try self.expectToken(
                            .pipe,
                            &has_catch_err,
                            "expected closing `|` after `catch` identifier",
                            "expected `|` here",
                        );
                    }

                    var is_rhs_block = false;
                    const fallback_node = if (self.peekKind() == .lbrace) blk: {
                        is_rhs_block = true;
                        break :blk try self.parseBlock();
                    } else blk: {
                        const rhs_expr = try self.parseExprBp(bp_info.right_bp, is_struct_lit_allowed);
                        is_rhs_block = self.has_last_expr_block_body;
                        break :blk rhs_expr;
                    };

                    self.cst.finishNode(lhs_cst_start, .{ .has_error = has_catch_err });
                    self.has_last_expr_block_body = is_rhs_block;
                    lhs_node = try self.ast.appendNodeWithCst(.{
                        .tag = .binary_expr,
                        .main_token = catch_tok,
                        .lhs = PackedOperand.initNode(lhs_node),
                        .rhs = PackedOperand.initNode(fallback_node),
                    }, lhs_cst_start);
                    continue;
                }

                if (cur_kind == .kw_is) {
                    const is_tok = self.peekTokenIndexNth(0);
                    _ = try self.precedeNode(lhs_cst_start, lhs_ast_start, .infix_expr, is_tok);
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    const op_tok = if (self.peekKind() == .kw_not)
                        try self.consumeLeaf(.token_leaf, .{})
                    else
                        is_tok;
                    const rhs_pat = try self.parsePatternWithOptions(false, is_struct_lit_allowed);

                    var has_is_chain_err = false;
                    if (self.peekKind() == .kw_is or isRelationalOp(self.peekKind())) {
                        has_is_chain_err = true;
                        const chain_tok = self.peekTokenIndexNth(0);
                        try self.emitUnexpectedToken(
                            chain_tok,
                            "chained `is` or relational operators are non-associative in CoreX",
                            "combine predicates with `and` or add explicit parentheses",
                        );
                        _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                        if (self.peekKind() == .kw_not) {
                            _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                        }
                        _ = try self.parsePatternWithOptions(false, is_struct_lit_allowed);
                    }

                    self.cst.finishNode(lhs_cst_start, .{ .has_error = has_is_chain_err });
                    self.has_last_expr_block_body = false;
                    lhs_node = try self.ast.appendNodeWithCst(.{
                        .tag = .is_expr,
                        .main_token = op_tok,
                        .lhs = PackedOperand.initNode(lhs_node),
                        .rhs = PackedOperand.initNode(rhs_pat),
                    }, lhs_cst_start);
                    continue;
                }

                if (cur_kind == .dotdot or cur_kind == .dotdoteq) {
                    const range_tok = self.peekTokenIndexNth(0);
                    _ = try self.precedeNode(lhs_cst_start, lhs_ast_start, .infix_expr, range_tok);
                    _ = try self.consumeLeaf(.token_leaf, .{});

                    var rhs_op: PackedOperand = .NONE;
                    if (cur_kind == .dotdoteq or isExprStart(self.peekKind(), is_struct_lit_allowed)) {
                        rhs_op = PackedOperand.initNode(
                            try self.parseExprBp(bp_info.right_bp, is_struct_lit_allowed),
                        );
                    }

                    var has_range_chain_err = false;
                    if (isRangeOp(self.peekKind())) {
                        has_range_chain_err = true;
                        const chain_tok = self.peekTokenIndexNth(0);
                        try self.emitUnexpectedToken(
                            chain_tok,
                            "chained range operators are non-associative in CoreX",
                            "add explicit parentheses around the range operand",
                        );
                        _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                        if (isExprStart(self.peekKind(), is_struct_lit_allowed)) {
                            _ = try self.parseExprBp(bp_info.right_bp, is_struct_lit_allowed);
                        }
                    }

                    self.cst.finishNode(lhs_cst_start, .{ .has_error = has_range_chain_err });
                    self.has_last_expr_block_body = false;
                    lhs_node = try self.ast.appendNodeWithCst(.{
                        .tag = .range_expr,
                        .main_token = range_tok,
                        .lhs = PackedOperand.initNode(lhs_node),
                        .rhs = rhs_op,
                    }, lhs_cst_start);
                    continue;
                }

                const op_tok = self.peekTokenIndexNth(0);
                _ = try self.precedeNode(lhs_cst_start, lhs_ast_start, .infix_expr, op_tok);
                _ = try self.consumeLeaf(.token_leaf, .{});
                const rhs_node = try self.parseExprBp(bp_info.right_bp, is_struct_lit_allowed);

                // Enforce non-associativity on relational (`<`, `==`, etc.) and `is` tiers:
                var has_non_assoc_err = false;
                if (bp_info.is_non_associative) {
                    const next_kind = self.peekKind();
                    if (isRelationalOp(cur_kind) and (isRelationalOp(next_kind) or next_kind == .kw_is)) {
                        has_non_assoc_err = true;
                        const chain_tok = self.peekTokenIndexNth(0);
                        try self.emitUnexpectedToken(
                            chain_tok,
                            "chained relational operators are non-associative in CoreX",
                            "chain comparisons with `and` or add explicit parentheses",
                        );
                        _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                        _ = try self.parseExprBp(bp_info.right_bp, is_struct_lit_allowed);
                    }
                }

                self.cst.finishNode(lhs_cst_start, .{ .has_error = has_non_assoc_err });
                self.has_last_expr_block_body = false;
                lhs_node = try self.ast.appendNodeWithCst(.{
                    .tag = .binary_expr,
                    .main_token = op_tok,
                    .lhs = PackedOperand.initNode(lhs_node),
                    .rhs = PackedOperand.initNode(rhs_node),
                }, lhs_cst_start);
                continue;
            }

            break;
        }
        return lhs_node;
    }

    /// Parses postfix `.*`, `.await`, `.field`, `.0`, `.method[T](args)`, or mid-keystroke `expr.`.
    fn parseDotPostfix(
        self: *Parser,
        lhs_node: NodeIndex,
        lhs_cst_start: CstNodeIndex,
        lhs_ast_start: usize,
        is_struct_lit_allowed: bool,
    ) anyerror!NodeIndex {
        const dot_tok = self.peekTokenIndexNth(0);
        if (self.peekKindNth(1) == .star) {
            _ = try self.precedeNode(lhs_cst_start, lhs_ast_start, .postfix_deref_expr, dot_tok);
            _ = try self.consumeLeaf(.token_leaf, .{});
            const star_tok = try self.consumeLeaf(.token_leaf, .{});
            self.cst.finishNode(lhs_cst_start, .{});
            self.has_last_expr_block_body = false;
            return self.ast.appendNodeWithCst(.{
                .tag = .deref_expr,
                .main_token = star_tok,
                .lhs = PackedOperand.initNode(lhs_node),
            }, lhs_cst_start);
        }

        if (self.peekKindNth(1) == .kw_await) {
            _ = try self.precedeNode(lhs_cst_start, lhs_ast_start, .postfix_await_expr, dot_tok);
            _ = try self.consumeLeaf(.token_leaf, .{});
            _ = try self.consumeLeaf(.token_leaf, .{});
            self.cst.finishNode(lhs_cst_start, .{});
            self.has_last_expr_block_body = false;
            return self.ast.appendNodeWithCst(.{
                .tag = .await_expr,
                .main_token = dot_tok,
                .lhs = PackedOperand.initNode(lhs_node),
            }, lhs_cst_start);
        }

        _ = try self.precedeNode(lhs_cst_start, lhs_ast_start, .field_or_method_expr, dot_tok);
        _ = try self.consumeLeaf(.token_leaf, .{});

        if ((self.peekKind() == .type_ident or self.peekKind() == .const_ident) and
            self.isStaticPathExpr(lhs_node))
        {
            const member_tok = try self.consumeLeaf(.token_leaf, .{});
            self.cst.finishNode(lhs_cst_start, .{});
            self.has_last_expr_block_body = false;
            return self.ast.appendNodeWithCst(.{
                .tag = .field_access,
                .main_token = dot_tok,
                .lhs = PackedOperand.initNode(lhs_node),
                .rhs = PackedOperand.initToken(member_tok),
            }, lhs_cst_start);
        }

        const is_mod_kw_seg = isIdentOrModuleSegment(self.peekKind()) and
            self.isStaticPathExpr(lhs_node) and
            self.peekKindNth(1) == .dot;
        if (isIdentifierKind(self.peekKind()) or
            is_mod_kw_seg or
            self.peekKind() == .int_lit)
        {
            var has_err = false;
            const member_tok = if (self.peekKind() == .int_lit or
                (self.peekKind() != .ident and is_mod_kw_seg))
                try self.consumeLeaf(.token_leaf, .{})
            else
                try self.expectIdentifierRefWithCasing(
                    .ident,
                    .snake_case,
                    &has_err,
                    "expected `snake_case` field or method name after `.`",
                );

            var call_items: std.ArrayList(u32) = .empty;
            defer call_items.deinit(self.ast.allocator);
            try call_items.append(self.ast.allocator, member_tok.asInt());

            var has_type_args = false;
            if (self.isTypeArgsAfterLBracket(null)) {
                has_type_args = true;
                try self.parseTypeArgs(&call_items, &has_err);
            }

            if (self.peekKind() == .lparen or has_type_args) {
                var is_incomplete = false;
                if (self.peekKind() == .lparen) {
                    try self.parseCallArgs(&call_items, &has_err, &is_incomplete);
                }
                self.cst.finishNode(lhs_cst_start, .{ .has_error = has_err or is_incomplete });
                self.has_last_expr_block_body = false;

                if (is_struct_lit_allowed and self.peekKind() == .lbrace) {
                    const vb_tok = self.peekTokenIndexNth(0);
                    _ = try self.precedeNode(lhs_cst_start, lhs_ast_start, .view_block_expr, vb_tok);
                    try call_items.append(self.ast.allocator, (try self.parseBlock()).asInt());
                    self.cst.finishNode(lhs_cst_start, .{ .has_error = has_err or is_incomplete });
                    self.has_last_expr_block_body = true;
                }

                const extra_idx = try self.ast.appendExtraSlice(call_items.items);
                return self.ast.appendNodeWithCst(.{
                    .tag = if (is_incomplete) .incomplete_call else .method_call,
                    .main_token = dot_tok,
                    .lhs = PackedOperand.initNode(lhs_node),
                    .rhs = PackedOperand.initExtra(extra_idx),
                }, lhs_cst_start);
            }

            self.cst.finishNode(lhs_cst_start, .{ .has_error = has_err });
            self.has_last_expr_block_body = false;
            return self.ast.appendNodeWithCst(.{
                .tag = .field_access,
                .main_token = dot_tok,
                .lhs = PackedOperand.initNode(lhs_node),
                .rhs = PackedOperand.initToken(member_tok),
            }, lhs_cst_start);
        }

        // Mid-keystroke trailing `.`; synthesize missing leaf and lower to `.incomplete_member_access`:
        try self.emitUnexpectedToken(
            dot_tok,
            "expected field, method, `*`, or `await` after `.`",
            "incomplete member access after `.`",
        );
        _ = try self.cst.appendLeafNode(.invalid_parse_leaf, dot_tok, .{
            .has_error = true,
            .is_missing_or_injected = true,
        });
        self.cst.finishNode(lhs_cst_start, .{ .has_error = true });
        self.has_last_expr_block_body = false;
        return self.ast.appendNodeWithCst(.{
            .tag = .incomplete_member_access,
            .main_token = dot_tok,
            .lhs = PackedOperand.initNode(lhs_node),
            .rhs = PackedOperand.initToken(dot_tok),
        }, lhs_cst_start);
    }

    /// Parses postfix generic call `callee[T](args)` or index expression `base[i]` / `base[i, j]` (`SE-21`).
    fn parseBracketPostfix(
        self: *Parser,
        lhs_node: NodeIndex,
        lhs_cst_start: CstNodeIndex,
        lhs_ast_start: usize,
        is_struct_lit_allowed: bool,
    ) anyerror!NodeIndex {
        const saved_stmt_lhs = self.is_in_stmt_lhs;
        const saved_lhs_place = self.is_in_lhs_place;
        self.is_in_stmt_lhs = false;
        self.is_in_lhs_place = false;
        defer {
            self.is_in_stmt_lhs = saved_stmt_lhs;
            self.is_in_lhs_place = saved_lhs_place;
        }
        const bracket_tok = self.peekTokenIndexNth(0);
        const lhs_ast = self.ast.getNode(lhs_node);
        const is_intrinsic_callee = lhs_ast.tag == .ident_expr and
            !lhs_ast.main_token.isNone() and
            self.token_buffer.getToken(lhs_ast.main_token).kind == .at;
        if (is_intrinsic_callee or self.isTypeArgsAfterLBracket(lhs_node)) {
            _ = try self.precedeNode(lhs_cst_start, lhs_ast_start, .call_expr, bracket_tok);
            var has_err = false;
            var call_items: std.ArrayList(u32) = .empty;
            defer call_items.deinit(self.ast.allocator);

            try self.parseTypeArgs(&call_items, &has_err);
            var has_call_parens = false;
            var is_incomplete = false;
            if (self.peekKind() == .lparen) {
                has_call_parens = true;
                try self.parseCallArgs(&call_items, &has_err, &is_incomplete);
            }
            self.cst.finishNode(lhs_cst_start, .{ .has_error = has_err or is_incomplete });
            self.has_last_expr_block_body = false;

            if (is_struct_lit_allowed and self.peekKind() == .lbrace and
                (has_call_parens or !self.isStructLiteralBrace()))
            {
                const vb_tok = self.peekTokenIndexNth(0);
                _ = try self.precedeNode(lhs_cst_start, lhs_ast_start, .view_block_expr, vb_tok);
                try call_items.append(self.ast.allocator, (try self.parseBlock()).asInt());
                self.cst.finishNode(lhs_cst_start, .{ .has_error = has_err or is_incomplete });
                self.has_last_expr_block_body = true;
            }

            var rhs_op: PackedOperand = .NONE;
            if (call_items.items.len > 0) {
                rhs_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(call_items.items));
            }
            return self.ast.appendNodeWithCst(.{
                .tag = if (is_incomplete) .incomplete_call else .generic_call,
                .main_token = bracket_tok,
                .lhs = PackedOperand.initNode(lhs_node),
                .rhs = rhs_op,
            }, lhs_cst_start);
        }

        // Array, slice, or multi-index subscript expression (`base[i]` or `base[i, j]`):
        _ = try self.precedeNode(lhs_cst_start, lhs_ast_start, .index_expr, bracket_tok);
        var has_err = false;
        const open_bracket = try self.consumeLeaf(.token_leaf, .{});
        const saved_cond_header = self.is_in_cond_header;
        self.is_in_cond_header = false;
        defer self.is_in_cond_header = saved_cond_header;

        var idx_nodes: std.ArrayList(u32) = .empty;
        defer idx_nodes.deinit(self.ast.allocator);
        const first_idx = try self.parseExpr(true);
        try idx_nodes.append(self.ast.allocator, first_idx.asInt());
        while (self.peekKind() == .comma) {
            _ = try self.consumeLeaf(.token_leaf, .{});
            if (self.peekKind() == .rbracket) break;
            try idx_nodes.append(self.ast.allocator, (try self.parseExpr(true)).asInt());
        }
        try self.expectClosingDelimiter(
            .rbracket,
            open_bracket,
            &has_err,
            "expected `]` to close index expression",
        );
        self.cst.finishNode(lhs_cst_start, .{ .has_error = has_err });
        self.has_last_expr_block_body = false;
        const rhs_op: PackedOperand = if (idx_nodes.items.len <= 1)
            PackedOperand.initNode(first_idx)
        else
            PackedOperand.initExtra(try self.ast.appendExtraSlice(idx_nodes.items));
        return self.ast.appendNodeWithCst(.{
            .tag = .index_expr,
            .main_token = open_bracket,
            .lhs = PackedOperand.initNode(lhs_node),
            .rhs = rhs_op,
        }, lhs_cst_start);
    }

    /// Parses postfix function call `callee(args)` and optional trailing declarative view block `{ … }`.
    fn parseCallPostfix(
        self: *Parser,
        lhs_node: NodeIndex,
        lhs_cst_start: CstNodeIndex,
        lhs_ast_start: usize,
        is_struct_lit_allowed: bool,
    ) anyerror!NodeIndex {
        const lparen_tok = self.peekTokenIndexNth(0);
        _ = try self.precedeNode(lhs_cst_start, lhs_ast_start, .call_expr, lparen_tok);
        var has_err = false;
        var is_incomplete = false;
        var arg_nodes: std.ArrayList(u32) = .empty;
        defer arg_nodes.deinit(self.ast.allocator);

        try self.parseCallArgs(&arg_nodes, &has_err, &is_incomplete);
        self.cst.finishNode(lhs_cst_start, .{ .has_error = has_err or is_incomplete });
        self.has_last_expr_block_body = false;

        if (is_struct_lit_allowed and self.peekKind() == .lbrace) {
            const vb_tok = self.peekTokenIndexNth(0);
            _ = try self.precedeNode(lhs_cst_start, lhs_ast_start, .view_block_expr, vb_tok);
            try arg_nodes.append(self.ast.allocator, (try self.parseBlock()).asInt());
            self.cst.finishNode(lhs_cst_start, .{ .has_error = has_err or is_incomplete });
            self.has_last_expr_block_body = true;
        }

        var rhs_op: PackedOperand = .NONE;
        if (arg_nodes.items.len > 0) {
            rhs_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(arg_nodes.items));
        }
        return self.ast.appendNodeWithCst(.{
            .tag = if (is_incomplete) .incomplete_call else .call_expr,
            .main_token = lparen_tok,
            .lhs = PackedOperand.initNode(lhs_node),
            .rhs = rhs_op,
        }, lhs_cst_start);
    }

    /// Parses `CallArgs = "(" [ CallArg { "," CallArg } [ "," ] ] ")"`, detecting `incomplete_call`.
    fn parseCallArgs(
        self: *Parser,
        arg_nodes: *std.ArrayList(u32),
        has_error: *bool,
        is_incomplete_out: *bool,
    ) anyerror!void {
        const saved_stmt_lhs = self.is_in_stmt_lhs;
        const saved_lhs_place = self.is_in_lhs_place;
        const saved_cond_header = self.is_in_cond_header;
        self.is_in_stmt_lhs = false;
        self.is_in_lhs_place = false;
        self.is_in_cond_header = false;
        defer {
            self.is_in_stmt_lhs = saved_stmt_lhs;
            self.is_in_lhs_place = saved_lhs_place;
            self.is_in_cond_header = saved_cond_header;
        }
        const open_paren = try self.consumeLeaf(.token_leaf, .{});
        self.pushState(.call_args_loop, CstNodeIndex.fromInt(@intCast(self.cst.countNodes() - 1))) catch |err| switch (err) {
            error.ParseDepthExceeded => {
                const hole_cst = try self.startCstNode(.invalid_parse_subtree);
                const hole_node = try self.recoverDepthOverflow(
                    hole_cst,
                    EXPR_SYNC_STOP_SET,
                    .expr_hole,
                );
                try arg_nodes.append(self.ast.allocator, hole_node.asInt());
                has_error.* = true;
                is_incomplete_out.* = true;
                return;
            },
            else => return err,
        };
        defer self.popStates(1);

        var has_trailing_comma = false;
        var trailing_comma_tok = open_paren;

        while (self.peekKind() != .rparen and
            self.peekKind() != .rbrace and
            self.peekKind() != .semi and
            self.peekKind() != .eof)
        {
            const loop_start = self.cursor;
            const arg_cst = try self.startCstNode(.call_arg);
            var has_arg_err = false;
            has_trailing_comma = false;

            var opt_label_tok: TokenIndex = .none;
            if (isIdentifierKind(self.peekKind()) and self.peekKindNth(1) == .colon) {
                opt_label_tok = try self.expectIdentifierRefWithCasing(
                    .ident,
                    .snake_case,
                    &has_arg_err,
                    "expected `snake_case` named argument label",
                );
                _ = try self.consumeLeaf(.token_leaf, .{});
            }

            const arg_expr = try self.parseExpr(true);
            if (self.ast.getNode(arg_expr).tag == .expr_hole) {
                has_arg_err = true;
                is_incomplete_out.* = true;
            }
            if (has_arg_err) has_error.* = true;
            self.cst.finishNode(arg_cst, .{ .has_error = has_arg_err });

            if (!opt_label_tok.isNone()) {
                const named_node = try self.ast.appendNodeWithCst(.{
                    .tag = .named_arg,
                    .main_token = opt_label_tok,
                    .lhs = PackedOperand.initNode(arg_expr),
                }, arg_cst);
                try arg_nodes.append(self.ast.allocator, named_node.asInt());
            } else {
                try arg_nodes.append(self.ast.allocator, arg_expr.asInt());
            }

            if (self.peekKind() == .comma) {
                trailing_comma_tok = try self.consumeLeaf(.token_leaf, .{});
                has_trailing_comma = true;
            } else {
                break;
            }
            if (self.cursor == loop_start) break;
        }

        if (self.peekKind() == .rparen) {
            const rparen_rec = self.peekNth(0);
            if (has_trailing_comma and
                (rparen_rec.flags.is_synthesized or !rparen_rec.flags.has_leading_newline))
            {
                is_incomplete_out.* = true;
                const hole_cst = try self.cst.appendLeafNode(
                    .invalid_parse_leaf,
                    trailing_comma_tok,
                    .{ .has_error = true, .is_missing_or_injected = true },
                );
                const hole_node = try self.ast.appendNodeWithCst(.{
                    .tag = .expr_hole,
                    .main_token = trailing_comma_tok,
                }, hole_cst);
                try arg_nodes.append(self.ast.allocator, hole_node.asInt());
            }
            if (rparen_rec.flags.is_synthesized) {
                has_error.* = true;
                is_incomplete_out.* = true;
                try self.emitUnclosedDelimiter(
                    open_paren,
                    "expected `)` to close argument list",
                );
            }
            _ = try self.consumeLeaf(.token_leaf, .{});
        } else {
            has_error.* = true;
            is_incomplete_out.* = true;
            if (has_trailing_comma) {
                const hole_cst = try self.cst.appendLeafNode(
                    .invalid_parse_leaf,
                    trailing_comma_tok,
                    .{ .has_error = true, .is_missing_or_injected = true },
                );
                const hole_node = try self.ast.appendNodeWithCst(.{
                    .tag = .expr_hole,
                    .main_token = trailing_comma_tok,
                }, hole_cst);
                try arg_nodes.append(self.ast.allocator, hole_node.asInt());
            }
            try self.emitUnclosedDelimiter(
                open_paren,
                "expected `)` to close argument list",
            );
        }
    }

    /// Parses `PrefixExpr = [ UnaryOp | RangePrefix ] PrimaryExpr` (`DR-22` Section 3.2 Tier 14, `r_bp = 28`).
    fn parsePrefixExpr(self: *Parser, is_struct_lit_allowed: bool) anyerror!NodeIndex {
        const cur_kind = self.peekKind();
        if (cur_kind == .kw_own and
            (self.peekKindNth(1) == .pipe or
                self.peekKindNth(1) == .pipepipe or
                (self.peekKindNth(1) == .kw_async and
                    (self.peekKindNth(2) == .pipe or self.peekKindNth(2) == .pipepipe))))
        {
            return self.parseClosureExpr(is_struct_lit_allowed);
        }

        if (cur_kind == .dotdot or cur_kind == .dotdoteq) {
            const pref_cst = try self.startCstNode(.prefix_expr);
            self.pushState(.expr_prefix_finish, pref_cst) catch |err| switch (err) {
                error.ParseDepthExceeded => {
                    return self.recoverDepthOverflow(pref_cst, EXPR_SYNC_STOP_SET, .expr_hole);
                },
                else => return err,
            };
            defer self.popStates(1);

            const saved_stmt_lhs = self.is_in_stmt_lhs;
            const saved_lhs_place = self.is_in_lhs_place;
            self.is_in_stmt_lhs = false;
            self.is_in_lhs_place = false;
            defer {
                self.is_in_stmt_lhs = saved_stmt_lhs;
                self.is_in_lhs_place = saved_lhs_place;
            }

            const range_tok = try self.consumeLeaf(.token_leaf, .{});
            var end_op: PackedOperand = .NONE;
            if (cur_kind == .dotdoteq or isExprStart(self.peekKind(), is_struct_lit_allowed)) {
                end_op = PackedOperand.initNode(try self.parseExprBp(11, is_struct_lit_allowed));
            }

            var has_range_err = false;
            if (isRangeOp(self.peekKind())) {
                has_range_err = true;
                const chain_tok = self.peekTokenIndexNth(0);
                try self.emitUnexpectedToken(
                    chain_tok,
                    "chained range operators are non-associative in CoreX",
                    "add explicit parentheses around the range operand",
                );
                _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                if (isExprStart(self.peekKind(), is_struct_lit_allowed)) {
                    _ = try self.parseExprBp(11, is_struct_lit_allowed);
                }
            }

            self.cst.finishNode(pref_cst, .{ .has_error = has_range_err });
            self.has_last_expr_block_body = false;
            return self.ast.appendNodeWithCst(.{
                .tag = .range_expr,
                .main_token = range_tok,
                .rhs = end_op,
            }, pref_cst);
        }

        // Retired standalone call-site / borrow prefix (`ref [mut] place`, `inout place`, `sink expr`, `set place`):
        if (cur_kind == .ident) {
            if (RETIRED_PARAM_MODE_MAP.get(self.peekLexemeNth(0))) |retired_kind| {
                const next_kind = self.peekKindNth(1);
                const is_retired_ref = retired_kind == .ref and
                    (next_kind == .kw_mut or next_kind == .ident or next_kind == .kw_self_val);
                const is_retired_mode = (retired_kind == .inout or retired_kind == .sink or retired_kind == .set) and
                    (next_kind == .ident or next_kind == .kw_self_val);
                if (is_retired_ref or is_retired_mode) {
                    const pref_cst = try self.startCstNode(.prefix_expr);
                    self.pushState(.expr_prefix_finish, pref_cst) catch |err| switch (err) {
                        error.ParseDepthExceeded => {
                            return self.recoverDepthOverflow(pref_cst, EXPR_SYNC_STOP_SET, .expr_hole);
                        },
                        else => return err,
                    };
                    defer self.popStates(1);

                    const first_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                    var end_tok = first_tok;
                    var is_ref_mut = false;
                    if (is_retired_ref and self.peekKind() == .kw_mut) {
                        is_ref_mut = true;
                        end_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                    }
                    const first_span = self.getTokenSpan(first_tok);
                    const end_span = self.getTokenSpan(end_tok);
                    const next_tok = self.peekTokenIndexNth(0);
                    const next_span = self.getTokenSpan(next_tok);
                    const has_only_spaces = blk_spaces: {
                        for (self.token_buffer.getLeadingTrivia(next_tok)) |piece| {
                            if (piece.kind != .spaces) break :blk_spaces false;
                        }
                        break :blk_spaces !self.peekNth(0).flags.has_leading_newline;
                    };
                    const diag_span = Span.init(self.file_id, first_span.start_byte, end_span.end_byte);
                    const fix_end = if (has_only_spaces and next_span.start_byte >= end_span.end_byte)
                        next_span.start_byte
                    else
                        end_span.end_byte;
                    const is_with_space = fix_end > end_span.end_byte;
                    const replacement = switch (retired_kind) {
                        .ref => if (is_ref_mut) (if (is_with_space) "&mut " else "&mut") else "&",
                        .inout, .yielded => if (is_with_space) "&mut " else "&mut",
                        .sink => if (is_with_space) "own " else "own",
                        .out, .set => if (is_with_space) "&out " else "&out",
                    };

                    try self.emitDiagnosticWithFix(
                        .e0221_retired_mutability_or_param_mode,
                        diag_span,
                        "retired call-site / borrow prefix (`ADR-22B`); use `&`, `&mut`, `&out`, or `own`",
                        "retired call-site or borrow prefix",
                        Span.init(self.file_id, first_span.start_byte, fix_end),
                        replacement,
                        "replace with canonical CoreX borrow/ownership prefix",
                    );

                    const saved_stmt_lhs = self.is_in_stmt_lhs;
                    const saved_lhs_place = self.is_in_lhs_place;
                    self.is_in_stmt_lhs = false;
                    self.is_in_lhs_place = false;
                    const operand = blk_ret_pref: {
                        defer {
                            self.is_in_stmt_lhs = saved_stmt_lhs;
                            self.is_in_lhs_place = saved_lhs_place;
                        }
                        break :blk_ret_pref try self.parseExprBp(26, is_struct_lit_allowed);
                    };
                    self.cst.finishNode(pref_cst, .{ .has_error = true });
                    self.has_last_expr_block_body = false;
                    return self.ast.appendNodeWithCst(.{
                        .tag = .unary_expr,
                        .main_token = first_tok,
                        .lhs = PackedOperand.initNode(operand),
                    }, pref_cst);
                }
            }
        }

        if (getPrefixRightBindingPower(cur_kind)) |right_bp| {
            const pref_cst = try self.startCstNode(.prefix_expr);
            self.pushState(.expr_prefix_finish, pref_cst) catch |err| switch (err) {
                error.ParseDepthExceeded => {
                    return self.recoverDepthOverflow(pref_cst, EXPR_SYNC_STOP_SET, .expr_hole);
                },
                else => return err,
            };
            defer self.popStates(1);

            var has_pref_err = false;
            const op_kind = self.peekKind();
            const op_tok = try self.consumeLeaf(.token_leaf, .{});

            if (op_kind == .amp) {
                if (self.peekKind() == .kw_mut) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                } else if (self.peekKind() == .ident) {
                    const mod_lexeme = self.peekLexemeNth(0);
                    const after_mod = self.peekKindNth(1);
                    const after_lparen = self.peekKindNth(2);
                    if (std.mem.eql(u8, mod_lexeme, "out") and
                        isUnambiguousAddrOperandStart(after_mod, after_lparen))
                    {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                    } else if (std.mem.eql(u8, mod_lexeme, "raw") and
                        (after_mod == .kw_mut or
                            isUnambiguousAddrOperandStart(after_mod, after_lparen)))
                    {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                        if (self.peekKind() == .kw_mut) {
                            _ = try self.consumeLeaf(.token_leaf, .{});
                        }
                    } else if (RETIRED_PARAM_MODE_MAP.get(mod_lexeme)) |retired_amp_kind| {
                        if ((retired_amp_kind == .inout or retired_amp_kind == .sink or retired_amp_kind == .set) and
                            isUnambiguousAddrOperandStart(after_mod, after_lparen))
                        {
                            has_pref_err = true;
                            const mod_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                            const amp_span = self.getTokenSpan(op_tok);
                            const mod_span = self.getTokenSpan(mod_tok);
                            const diag_span = Span.init(self.file_id, amp_span.start_byte, mod_span.end_byte);
                            const replacement = switch (retired_amp_kind) {
                                .inout, .yielded, .ref => "&mut",
                                .sink => "own",
                                .out, .set => "&out",
                            };
                            try self.emitDiagnosticWithFix(
                                .e0221_retired_mutability_or_param_mode,
                                diag_span,
                                "retired `&inout` / `&sink` / `&set` spelling (`ADR-22B`); write `&mut`, `own`, or `&out`",
                                "retired borrow/projection modifier",
                                diag_span,
                                replacement,
                                "replace with canonical CoreX prefix",
                            );
                        }
                    }
                } else if (self.peekKind() == .kw_let and
                    isUnambiguousAddrOperandStart(self.peekKindNth(1), self.peekKindNth(2)))
                {
                    has_pref_err = true;
                    const let_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                    const amp_span = self.getTokenSpan(op_tok);
                    const let_span = self.getTokenSpan(let_tok);
                    const next_span = self.getTokenSpan(self.peekTokenIndexNth(0));
                    const diag_span = Span.init(self.file_id, amp_span.start_byte, let_span.end_byte);
                    const fix_span = Span.init(
                        self.file_id,
                        amp_span.start_byte,
                        @max(let_span.end_byte, next_span.start_byte),
                    );
                    try self.emitDiagnosticWithFix(
                        .e0221_retired_mutability_or_param_mode,
                        diag_span,
                        "`&let` borrow spelling has been retired (`ADR-22B`); write `&` instead",
                        "retired `&let`; write `&`",
                        fix_span,
                        "&",
                        "replace `&let ` with `&`",
                    );
                }
            }

            const first_operand_tok = self.peekTokenIndexNth(0);
            const saved_stmt_lhs = self.is_in_stmt_lhs;
            const saved_lhs_place = self.is_in_lhs_place;
            self.is_in_stmt_lhs = saved_stmt_lhs and (op_kind == .star);
            self.is_in_lhs_place = saved_lhs_place and (op_kind == .star);
            const operand_cst_start = self.cst.countNodes();
            const operand = blk_pref: {
                defer {
                    self.is_in_stmt_lhs = saved_stmt_lhs;
                    self.is_in_lhs_place = saved_lhs_place;
                }
                break :blk_pref try self.parseExprBp(right_bp, is_struct_lit_allowed);
            };

            if (op_kind == .bang) {
                has_pref_err = true;
                const bang_span = self.getTokenSpan(op_tok);
                try self.emitDiagnosticWithFix(
                    .e0220_retired_bang_prefix,
                    bang_span,
                    "prefix `!` has been retired (`ADR-22A`); write `not expr` for boolean negation or `~expr` for bitwise NOT",
                    "retired `!` prefix operator",
                    null,
                    null,
                    null,
                );
            } else if (op_kind == .star) {
                has_pref_err = true;
                const star_span = self.getTokenSpan(op_tok);
                var full_span = star_span;
                var opt_fix_text: ?[]u8 = null;
                defer if (opt_fix_text) |allocated| self.ast.allocator.free(allocated);

                if (!first_operand_tok.isNone() and self.cursor > first_operand_tok.asInt()) {
                    const last_operand_tok = TokenIndex.fromInt(self.cursor - 1);
                    const op_start = self.getTokenSpan(first_operand_tok).start_byte;
                    const op_end = self.getTokenSpan(last_operand_tok).end_byte;
                    if (op_end >= op_start and op_end <= self.source.len) {
                        full_span = Span.init(self.file_id, star_span.start_byte, op_end);
                        const op_slice = self.source[op_start..op_end];
                        const is_paren_wrapped = blk_paren: {
                            if (operand_cst_start >= self.cst.countNodes()) break :blk_paren false;
                            const op_cst = self.cst.getNode(CstNodeIndex.fromInt(@intCast(operand_cst_start)));
                            break :blk_paren op_cst.kind == .tuple_or_paren_expr and
                                operand_cst_start + @as(usize, op_cst.subtree_size) == self.cst.countNodes();
                        };
                        const operand_node = self.ast.getNode(operand);
                        const is_postfix_tight = is_paren_wrapped or switch (operand_node.tag) {
                            .ident_expr,
                            .self_val,
                            .field_access,
                            .method_call,
                            .call_expr,
                            .generic_call,
                            .index_expr,
                            .try_expr,
                            .await_expr,
                            => true,
                            .deref_expr => !operand_node.main_token.isNone() and
                                self.token_buffer.getToken(operand_node.main_token).kind != .star,
                            else => false,
                        };
                        opt_fix_text = if (is_postfix_tight)
                            try std.fmt.allocPrint(self.ast.allocator, "{s}.*", .{op_slice})
                        else
                            try std.fmt.allocPrint(self.ast.allocator, "({s}).*", .{op_slice});
                    }
                }
                try self.emitDiagnosticWithFix(
                    .e0227_retired_prefix_deref,
                    full_span,
                    "prefix `*ptr` dereference has been retired (`ADR-22F`); write postfix `ptr.*` instead",
                    "retired prefix `*` dereference; write `.*`",
                    if (opt_fix_text != null) full_span else null,
                    opt_fix_text,
                    "rewrite as postfix `.*` dereference",
                );
                self.cst.finishNode(pref_cst, .{ .has_error = true });
                self.has_last_expr_block_body = false;
                return self.ast.appendNodeWithCst(.{
                    .tag = .deref_expr,
                    .main_token = op_tok,
                    .lhs = PackedOperand.initNode(operand),
                }, pref_cst);
            }

            self.cst.finishNode(pref_cst, .{ .has_error = has_pref_err });
            self.has_last_expr_block_body = false;
            return self.ast.appendNodeWithCst(.{
                .tag = .unary_expr,
                .main_token = op_tok,
                .lhs = PackedOperand.initNode(operand),
            }, pref_cst);
        }
        return self.parsePrimaryExpr(is_struct_lit_allowed);
    }

    /// Returns `true` if `@` at `peek(0)` begins an attributed closure expression (`@attr [own] [async] |…|`).
    fn isAttributedClosureExpr(self: *const Parser) bool {
        var lookahead: usize = 0;
        var steps: usize = 0;
        while (steps < 256 and self.peekKindNth(lookahead) == .at) : (steps += 1) {
            if (!self.skipOneAttributeLookahead(&lookahead, &steps)) return false;
        }
        if (lookahead == 0) return false;
        if (self.peekKindNth(lookahead) == .kw_own) lookahead += 1;
        if (self.peekKindNth(lookahead) == .kw_async) lookahead += 1;
        const open_kind = self.peekKindNth(lookahead);
        return open_kind == .pipe or open_kind == .pipepipe;
    }

    /// Returns `true` if `@` at `peek(0)` begins an attributed block expression (`{ Attribute } [unsafe|async|comptime] { … }`).
    fn isAttributedBlockExpr(self: *const Parser) bool {
        const first_head_kind = self.peekKindNth(1);
        const has_no_call_parens = self.peekKindNth(2) != .lparen and self.peekKindNth(2) != .lbracket;
        const is_block_attr = has_no_call_parens or
            ((isIdentifierKind(first_head_kind) or isKeywordKind(first_head_kind)) and
                isKnownStmtOrBlockAttrName(self.getTokenLexeme(self.peekTokenIndexNth(1))));
        if (!is_block_attr) return false;

        var lookahead: usize = 0;
        var steps: usize = 0;
        while (steps < 256 and self.peekKindNth(lookahead) == .at) : (steps += 1) {
            if (!self.skipOneAttributeLookahead(&lookahead, &steps)) return false;
        }
        if (lookahead == 0) return false;
        const next_kind = self.peekKindNth(lookahead);
        if (next_kind == .lbrace) return true;
        if ((next_kind == .kw_unsafe or next_kind == .kw_async or next_kind == .kw_comptime) and
            self.peekKindNth(lookahead + 1) == .lbrace)
        {
            return true;
        }
        return false;
    }

    /// Parses an attributed block expression (`{ Attribute } [unsafe | async | comptime] { … }`) (`DR-25`).
    fn parseAttributedBlockExpr(self: *Parser) anyerror!NodeIndex {
        const blk_cst = try self.startCstNode(.block);
        var has_attr_err = false;
        try self.parseAttributes(&has_attr_err);

        const saved_allow_blk = self.is_allowing_non_canonical_case;
        if (self.hasAllowNonCanonicalCaseAttr(blk_cst)) {
            self.is_allowing_non_canonical_case = true;
        }
        defer self.is_allowing_non_canonical_case = saved_allow_blk;

        if (self.peekKind() == .kw_unsafe or self.peekKind() == .kw_async) {
            _ = try self.consumeLeaf(.token_leaf, .{});
            const inner_blk = try self.parseBlock();
            self.cst.finishNode(blk_cst, .{ .has_error = has_attr_err });
            if (!inner_blk.isNone() and inner_blk.asInt() < self.ast.ast_to_cst.items.len) {
                self.ast.ast_to_cst.items[inner_blk.asInt()] = blk_cst;
            }
            self.has_last_expr_block_body = true;
            return inner_blk;
        }
        if (self.peekKind() == .kw_comptime) {
            const comp_tok = try self.consumeLeaf(.token_leaf, .{});
            const inner_blk = try self.parseBlock();
            self.cst.finishNode(blk_cst, .{ .has_error = has_attr_err });
            self.has_last_expr_block_body = true;
            return self.ast.appendNodeWithCst(.{
                .tag = .unary_expr,
                .main_token = comp_tok,
                .lhs = PackedOperand.initNode(inner_blk),
            }, blk_cst);
        }
        return self.parseBlockWithCst(blk_cst, has_attr_err);
    }

    /// Parses a `PrimaryExpr` (`DR-03` Section 5.4 Part 8, `DR-22` Section 3.3 & `DR-24` Section 2.2).
    fn parsePrimaryExpr(self: *Parser, is_struct_lit_allowed: bool) anyerror!NodeIndex {
        const saved_stmt_lhs = self.is_in_stmt_lhs;
        const saved_lhs_place = self.is_in_lhs_place;
        self.is_in_stmt_lhs = false;
        defer self.is_in_stmt_lhs = saved_stmt_lhs;
        self.has_last_expr_block_body = false;
        switch (self.peekKind()) {
            .int_lit => {
                const tok = try self.consumeLeaf(.literal_expr, .{});
                const leaf_cst = CstNodeIndex.fromInt(@intCast(self.cst.countNodes() - 1));
                return self.ast.appendNodeWithCst(.{ .tag = .int_lit, .main_token = tok }, leaf_cst);
            },
            .float_lit => {
                const tok = try self.consumeLeaf(.literal_expr, .{});
                const leaf_cst = CstNodeIndex.fromInt(@intCast(self.cst.countNodes() - 1));
                return self.ast.appendNodeWithCst(.{ .tag = .float_lit, .main_token = tok }, leaf_cst);
            },
            .string_lit => {
                const tok = try self.consumeLeaf(.literal_expr, .{});
                const leaf_cst = CstNodeIndex.fromInt(@intCast(self.cst.countNodes() - 1));
                return self.ast.appendNodeWithCst(.{ .tag = .string_lit, .main_token = tok }, leaf_cst);
            },
            .char_lit => {
                const tok = try self.consumeLeaf(.literal_expr, .{});
                const leaf_cst = CstNodeIndex.fromInt(@intCast(self.cst.countNodes() - 1));
                return self.ast.appendNodeWithCst(.{ .tag = .char_lit, .main_token = tok }, leaf_cst);
            },
            .byte_lit => {
                const tok = try self.consumeLeaf(.literal_expr, .{});
                const leaf_cst = CstNodeIndex.fromInt(@intCast(self.cst.countNodes() - 1));
                return self.ast.appendNodeWithCst(.{ .tag = .byte_lit, .main_token = tok }, leaf_cst);
            },
            .byte_string_lit => {
                const tok = try self.consumeLeaf(.literal_expr, .{});
                const leaf_cst = CstNodeIndex.fromInt(@intCast(self.cst.countNodes() - 1));
                return self.ast.appendNodeWithCst(.{ .tag = .byte_string_lit, .main_token = tok }, leaf_cst);
            },
            .fmt_string_lit => {
                const tok = try self.consumeLeaf(.literal_expr, .{});
                const leaf_cst = CstNodeIndex.fromInt(@intCast(self.cst.countNodes() - 1));
                return self.ast.appendNodeWithCst(.{ .tag = .fmt_string_lit, .main_token = tok }, leaf_cst);
            },
            .kw_true, .kw_false => {
                const tok = try self.consumeLeaf(.literal_expr, .{});
                const leaf_cst = CstNodeIndex.fromInt(@intCast(self.cst.countNodes() - 1));
                return self.ast.appendNodeWithCst(.{ .tag = .bool_lit, .main_token = tok }, leaf_cst);
            },
            .underscore => {
                if (saved_lhs_place and (!saved_stmt_lhs or self.peekKindNth(1) == .eq)) {
                    const tok = try self.consumeLeaf(.wildcard_pat, .{});
                    const leaf_cst = CstNodeIndex.fromInt(@intCast(self.cst.countNodes() - 1));
                    return self.ast.appendNodeWithCst(.{
                        .tag = .wildcard_pat,
                        .main_token = tok,
                    }, leaf_cst);
                }
                const err_tok = self.peekTokenIndexNth(0);
                try self.emitUnexpectedToken(
                    err_tok,
                    "`_` discard placeholder is only valid on the left-hand side of an assignment or in a pattern",
                    "unexpected `_` in expression",
                );
                const hole_cst = try self.startCstNode(.invalid_parse_subtree);
                _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                self.cst.finishNode(hole_cst, .{ .has_error = true });
                return self.ast.appendNodeWithCst(.{
                    .tag = .expr_hole,
                    .main_token = err_tok,
                }, hole_cst);
            },
            .kw_self_val => {
                const tok = try self.consumeLeaf(.self_expr, .{});
                const leaf_cst = CstNodeIndex.fromInt(@intCast(self.cst.countNodes() - 1));
                return self.ast.appendNodeWithCst(.{ .tag = .self_val, .main_token = tok }, leaf_cst);
            },
            .dollar => {
                const tok = try self.consumeLeaf(.literal_expr, .{});
                const leaf_cst = CstNodeIndex.fromInt(@intCast(self.cst.countNodes() - 1));
                return self.ast.appendNodeWithCst(.{ .tag = .dollar_expr, .main_token = tok }, leaf_cst);
            },
            .kw_context => {
                const tok = try self.consumeLeaf(.self_expr, .{});
                const leaf_cst = CstNodeIndex.fromInt(@intCast(self.cst.countNodes() - 1));
                return self.ast.appendNodeWithCst(.{ .tag = .context_expr, .main_token = tok }, leaf_cst);
            },
            .kw_unreachable => {
                const tok = try self.consumeLeaf(.diverging_expr, .{});
                const leaf_cst = CstNodeIndex.fromInt(@intCast(self.cst.countNodes() - 1));
                return self.ast.appendNodeWithCst(
                    .{ .tag = .unreachable_expr, .main_token = tok },
                    leaf_cst,
                );
            },
            .kw_return, .kw_break, .kw_continue => {
                return self.parseDivergingJumpExpr(is_struct_lit_allowed);
            },
            .dot => {
                const var_cst = try self.startCstNode(.contextual_variant_expr);
                var has_err = false;
                const dot_tok = try self.consumeLeaf(.token_leaf, .{});
                const is_contextual_null = self.peekKind() == .ident and
                    std.mem.eql(u8, self.peekLexemeNth(0), "null");
                const var_tok = if (is_contextual_null)
                    try self.consumeLeaf(.token_leaf, .{})
                else
                    try self.expectIdentifierRefWithCasing(
                        .type_ident,
                        .pascal_case,
                        &has_err,
                        "expected `PascalCase` variant identifier after `.`",
                    );

                var arg_nodes: std.ArrayList(u32) = .empty;
                defer arg_nodes.deinit(self.ast.allocator);
                var is_incomplete = false;

                if (!is_contextual_null) {
                    if (self.peekKind() == .lparen) {
                        try self.parseCallArgs(&arg_nodes, &has_err, &is_incomplete);
                    } else if (is_struct_lit_allowed and self.isStructLiteralBrace()) {
                        try self.parseStructLiteralBody(&arg_nodes, &has_err);
                    }
                }
                self.cst.finishNode(var_cst, .{ .has_error = has_err or is_incomplete });

                var rhs_op: PackedOperand = .NONE;
                if (arg_nodes.items.len > 0) {
                    rhs_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(arg_nodes.items));
                }
                return self.ast.appendNodeWithCst(.{
                    .tag = if (is_incomplete) .incomplete_call else .contextual_variant,
                    .main_token = dot_tok,
                    .lhs = PackedOperand.initToken(var_tok),
                    .rhs = rhs_op,
                }, var_cst);
            },
            .lparen => {
                if (self.isWalrusAfterLParen()) {
                    return self.parseWalrusCondExpr();
                }
                if ((self.peekKindNth(1) == .star and self.isTypeStart(1)) or
                    self.isAtReifiedTypeAt(1))
                {
                    const ty_grp_cst = try self.startCstNode(.tuple_or_paren_expr);
                    self.pushState(.delimited_paren, ty_grp_cst) catch |err| switch (err) {
                        error.ParseDepthExceeded => {
                            return self.recoverDepthOverflow(ty_grp_cst, EXPR_SYNC_STOP_SET, .expr_hole);
                        },
                        else => return err,
                    };
                    defer self.popStates(1);

                    var has_ty_grp_err = false;
                    const open_paren = try self.consumeLeaf(.token_leaf, .{});
                    const inner_ty = try self.parseTypeWithMode(.none);
                    try self.expectClosingDelimiter(
                        .rparen,
                        open_paren,
                        &has_ty_grp_err,
                        "expected `)` to close parenthesized type receiver",
                    );
                    self.cst.finishNode(ty_grp_cst, .{ .has_error = has_ty_grp_err });
                    self.has_last_expr_block_body = false;
                    return inner_ty;
                }

                const grp_cst = try self.startCstNode(.tuple_or_paren_expr);
                self.pushState(.delimited_paren, grp_cst) catch |err| switch (err) {
                    error.ParseDepthExceeded => {
                        return self.recoverDepthOverflow(grp_cst, EXPR_SYNC_STOP_SET, .expr_hole);
                    },
                    else => return err,
                };
                defer self.popStates(1);

                var has_err = false;
                const open_paren = try self.consumeLeaf(.token_leaf, .{});
                var elem_nodes: std.ArrayList(u32) = .empty;
                defer elem_nodes.deinit(self.ast.allocator);
                var has_comma = false;
                const saved_cond_header = self.is_in_cond_header;
                const saved_with_val = self.is_in_with_binding_val;
                self.is_in_with_binding_val = false;
                defer {
                    self.is_in_cond_header = saved_cond_header;
                    self.is_in_with_binding_val = saved_with_val;
                }

                while (self.peekKind() != .rparen and
                    self.peekKind() != .rbrace and
                    self.peekKind() != .semi and
                    self.peekKind() != .eof)
                {
                    const loop_start = self.cursor;
                    try elem_nodes.append(self.ast.allocator, (try self.parseExpr(true)).asInt());
                    if (self.peekKind() == .comma) {
                        has_comma = true;
                        self.is_in_cond_header = false;
                        _ = try self.consumeLeaf(.token_leaf, .{});
                    } else {
                        break;
                    }
                    if (self.cursor == loop_start) break;
                }
                try self.expectClosingDelimiter(
                    .rparen,
                    open_paren,
                    &has_err,
                    "expected `)` to close parenthesized or tuple expression",
                );
                self.cst.finishNode(grp_cst, .{ .has_error = has_err });
                self.has_last_expr_block_body = false;

                if (elem_nodes.items.len == 1 and !has_comma) {
                    return NodeIndex.fromInt(elem_nodes.items[0]);
                }
                var lhs_op: PackedOperand = .NONE;
                var rhs_op: PackedOperand = .NONE;
                if (elem_nodes.items.len > 0) {
                    lhs_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(elem_nodes.items));
                    rhs_op = .{ .tag = .extra, .payload = @intCast(elem_nodes.items.len) };
                }
                return self.ast.appendNodeWithCst(.{
                    .tag = .tuple_lit,
                    .main_token = open_paren,
                    .lhs = lhs_op,
                    .rhs = rhs_op,
                }, grp_cst);
            },
            .lbracket => {
                const saved_cond_header = self.is_in_cond_header;
                const saved_with_val = self.is_in_with_binding_val;
                self.is_in_cond_header = false;
                self.is_in_with_binding_val = false;
                defer {
                    self.is_in_cond_header = saved_cond_header;
                    self.is_in_with_binding_val = saved_with_val;
                }

                const arr_cst = try self.startCstNode(.array_expr);
                self.pushState(.delimited_bracket, arr_cst) catch |err| switch (err) {
                    error.ParseDepthExceeded => {
                        return self.recoverDepthOverflow(arr_cst, EXPR_SYNC_STOP_SET, .expr_hole);
                    },
                    else => return err,
                };
                defer self.popStates(1);

                var has_err = false;
                const open_bracket = try self.consumeLeaf(.token_leaf, .{});
                var elem_nodes: std.ArrayList(u32) = .empty;
                defer elem_nodes.deinit(self.ast.allocator);

                if (self.peekKind() != .rbracket and
                    self.peekKind() != .rbrace and
                    self.peekKind() != .eof)
                {
                    try elem_nodes.append(self.ast.allocator, (try self.parseExpr(true)).asInt());

                    if (self.peekKind() == .semi) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                        try elem_nodes.append(
                            self.ast.allocator,
                            (try self.parseExpr(true)).asInt(),
                        );
                    } else {
                        while (self.peekKind() == .comma) {
                            _ = try self.consumeLeaf(.token_leaf, .{});
                            if (self.peekKind() == .rbracket or
                                self.peekKind() == .rbrace or
                                self.peekKind() == .eof)
                            {
                                break;
                            }
                            try elem_nodes.append(
                                self.ast.allocator,
                                (try self.parseExpr(true)).asInt(),
                            );
                        }
                    }
                }
                try self.expectClosingDelimiter(
                    .rbracket,
                    open_bracket,
                    &has_err,
                    "expected `]` to close array literal",
                );
                self.cst.finishNode(arr_cst, .{ .has_error = has_err });
                self.has_last_expr_block_body = false;

                var lhs_op: PackedOperand = .NONE;
                var rhs_op: PackedOperand = .NONE;
                if (elem_nodes.items.len > 0) {
                    lhs_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(elem_nodes.items));
                    rhs_op = .{ .tag = .extra, .payload = @intCast(elem_nodes.items.len) };
                }
                return self.ast.appendNodeWithCst(.{
                    .tag = .array_lit,
                    .main_token = open_bracket,
                    .lhs = lhs_op,
                    .rhs = rhs_op,
                }, arr_cst);
            },
            .caret => return self.parseCaretLabeledControlExpr(is_struct_lit_allowed),
            .pipe, .pipepipe => return self.parseClosureExpr(is_struct_lit_allowed),
            .kw_if => return self.parseIfExpr(is_struct_lit_allowed, .top),
            .kw_match => return self.parseMatchExpr(null),
            .kw_for => return self.parseForExpr(null, .none),
            .kw_while => return self.parseWhileExpr(null, .none),
            .kw_loop => return self.parseLoopExpr(null, .none),
            .kw_with => return self.parseWithExpr(),
            .at => {
                if (self.isAtReifiedTypeAt(0)) {
                    return self.parseReifiedType();
                }
                if (self.isAtSoaAt(0)) {
                    return self.parseSoaModeType();
                }
                if (self.isAttributedClosureExpr()) {
                    return self.parseClosureExpr(is_struct_lit_allowed);
                }
                if (self.isAttributedBlockExpr()) {
                    return self.parseAttributedBlockExpr();
                }
                const intr_cst = try self.startCstNode(.path_pat);
                var has_intr_err = false;
                const at_tok = try self.consumeLeaf(.token_leaf, .{});
                const ident_tok = try self.expectIdentifierRefWithCasing(
                    .ident,
                    .snake_case,
                    &has_intr_err,
                    "expected `snake_case` intrinsic identifier after `@`",
                );
                self.cst.finishNode(intr_cst, .{ .has_error = has_intr_err });
                self.has_last_expr_block_body = false;
                return self.ast.appendNodeWithCst(.{
                    .tag = .ident_expr,
                    .main_token = at_tok,
                    .lhs = PackedOperand.initToken(ident_tok),
                }, intr_cst);
            },
            .kw_comptime => {
                if (self.peekKindNth(1) == .kw_for) {
                    return self.parseForExpr(null, .none);
                }

                const comp_cst = try self.startCstNode(.prefix_expr);
                self.pushState(.expr_prefix_finish, comp_cst) catch |parse_err| switch (parse_err) {
                    error.ParseDepthExceeded => {
                        return self.recoverDepthOverflow(comp_cst, EXPR_SYNC_STOP_SET, .expr_hole);
                    },
                    else => return parse_err,
                };
                defer self.popStates(1);

                const saved_place = self.is_in_lhs_place;
                self.is_in_lhs_place = false;
                defer self.is_in_lhs_place = saved_place;

                const comp_tok = try self.consumeLeaf(.token_leaf, .{});
                var has_inner_block = false;
                const inner_node = switch (self.peekKind()) {
                    .lbrace => blk: {
                        const parsed_blk = try self.parseBlock();
                        has_inner_block = true;
                        break :blk parsed_blk;
                    },
                    .kw_if => blk: {
                        const parsed_if = try self.parseIfExpr(is_struct_lit_allowed, .top);
                        has_inner_block = self.has_last_expr_block_body or self.isBlockBodiedExprNode(parsed_if);
                        break :blk parsed_if;
                    },
                    .kw_match => blk: {
                        const parsed_match = try self.parseMatchExpr(null);
                        has_inner_block = true;
                        break :blk parsed_match;
                    },
                    else => blk: {
                        const parsed_expr = try self.parseExprBp(26, is_struct_lit_allowed);
                        has_inner_block = self.has_last_expr_block_body or
                            self.isBlockBodiedExprNode(parsed_expr);
                        break :blk parsed_expr;
                    },
                };
                self.cst.finishNode(comp_cst, .{});
                self.has_last_expr_block_body = has_inner_block;
                return self.ast.appendNodeWithCst(.{
                    .tag = .unary_expr,
                    .main_token = comp_tok,
                    .lhs = PackedOperand.initNode(inner_node),
                }, comp_cst);
            },
            .kw_unsafe, .kw_async => {
                if (self.peekKind() == .kw_async) {
                    if (self.peekKindNth(1) == .dot) {
                        const async_tok = try self.consumeLeaf(.ident_pat, .{});
                        const leaf_cst = CstNodeIndex.fromInt(@intCast(self.cst.countNodes() - 1));
                        return self.ast.appendNodeWithCst(.{
                            .tag = .ident_expr,
                            .main_token = async_tok,
                        }, leaf_cst);
                    }
                    if (self.peekKindNth(1) == .pipe or self.peekKindNth(1) == .pipepipe) {
                        return self.parseClosureExpr(is_struct_lit_allowed);
                    }
                }
                const blk_cst = try self.startCstNode(.block);
                _ = try self.consumeLeaf(.token_leaf, .{});
                const inner_blk = try self.parseBlock();
                self.cst.finishNode(blk_cst, .{});
                if (!inner_blk.isNone() and inner_blk.asInt() < self.ast.ast_to_cst.items.len) {
                    self.ast.ast_to_cst.items[inner_blk.asInt()] = blk_cst;
                }
                self.has_last_expr_block_body = true;
                return inner_blk;
            },
            .lbrace => return self.parseBlock(),
            .ident, .type_ident, .const_ident, .kw_self_type, .prim_type => {
                return self.parsePathOrConstructExpr(is_struct_lit_allowed);
            },
            else => {
                if (self.isRecoveredHashSoaAt(0)) {
                    return self.parseSoaModeType();
                }
                if (isIdentOrModuleSegment(self.peekKind()) and self.peekKindNth(1) == .dot) {
                    return self.parsePathOrConstructExpr(is_struct_lit_allowed);
                }
                const err_tok = self.peekTokenIndexNth(0);
                try self.emitUnexpectedToken(
                    err_tok,
                    "expected expression",
                    "unexpected token in expression",
                );
                const hole_cst = try self.startCstNode(.invalid_parse_subtree);
                if (!EXPR_SYNC_STOP_SET.contains(self.peekKind()) and !isClosingDelimiter(self.peekKind())) {
                    _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                }
                self.cst.finishNode(hole_cst, .{ .has_error = true });
                return self.ast.appendNodeWithCst(.{
                    .tag = .expr_hole,
                    .main_token = err_tok,
                }, hole_cst);
            },
        }
    }

    /// Parses a parenthesized `WalrusCondExpr = "(" ["var"] IDENT [":" Type] ":=" Expr ")"`.
    fn parseWalrusCondExpr(self: *Parser) anyerror!NodeIndex {
        const walrus_cst = try self.startCstNode(.walrus_cond_expr);
        self.pushState(.delimited_paren, walrus_cst) catch |err| switch (err) {
            error.ParseDepthExceeded => {
                return self.recoverDepthOverflow(walrus_cst, EXPR_SYNC_STOP_SET, .expr_hole);
            },
            else => return err,
        };
        defer self.popStates(1);

        var has_err = false;
        const open_paren = try self.consumeLeaf(.token_leaf, .{});
        var is_var = false;
        if (self.peekKind() == .kw_var) {
            is_var = true;
            _ = try self.consumeLeaf(.token_leaf, .{});
        }
        const ident_tok = try self.expectIdentifierWithCasing(
            .ident,
            .snake_case,
            &has_err,
            "expected `snake_case` binding identifier in `(… := …)`",
        );
        if (!has_err) try self.checkSingleCharBinding(ident_tok, 7);

        var type_node: NodeIndex = .none;
        if (self.peekKind() == .colon) {
            _ = try self.consumeLeaf(.token_leaf, .{});
            type_node = try self.parseType();
        } else if (self.isUnambiguousMissingColonTypeStart(false)) {
            has_err = true;
            try self.emitMissingColonBeforeType(ident_tok);
            type_node = try self.parseType();
        }

        const colon_eq_tok = try self.expectToken(
            .colon_eq,
            &has_err,
            "expected `:=` in parenthesized condition binding",
            "expected `:=` here",
        );

        const is_valid_header = self.is_in_cond_header;
        self.is_in_cond_header = false;
        const init_expr = blk_init: {
            defer self.is_in_cond_header = is_valid_header;
            break :blk_init try self.parseExpr(true);
        };

        try self.expectClosingDelimiter(
            .rparen,
            open_paren,
            &has_err,
            "expected `)` to close `:=` condition binding",
        );

        self.cst.finishNode(walrus_cst, .{ .has_error = has_err });
        self.has_last_expr_block_body = false;
        const extra_words = [_]u32{
            @intFromBool(is_var),
            type_node.asInt(),
            init_expr.asInt(),
        };
        const extra_idx = try self.ast.appendExtraSlice(&extra_words);
        return self.ast.appendNodeWithCst(.{
            .tag = .walrus_expr,
            .main_token = colon_eq_tok,
            .lhs = PackedOperand.initToken(ident_tok),
            .rhs = PackedOperand.initExtra(extra_idx),
        }, walrus_cst);
    }

    /// Parses an unwrapped top-level `["var"] IDENT [":" Type] ":=" Expr` binding inside an `f"…"` hole (`SW-035`).
    fn parseBareWalrusExpr(self: *Parser) anyerror!NodeIndex {
        const walrus_cst = try self.startCstNode(.walrus_cond_expr);
        self.pushState(.expr_pratt_loop, walrus_cst) catch |err| switch (err) {
            error.ParseDepthExceeded => {
                return self.recoverDepthOverflow(walrus_cst, EXPR_SYNC_STOP_SET, .expr_hole);
            },
            else => return err,
        };
        defer self.popStates(1);

        var has_err = false;
        var is_var = false;
        if (self.peekKind() == .kw_var) {
            is_var = true;
            _ = try self.consumeLeaf(.token_leaf, .{});
        }
        const ident_tok = try self.expectIdentifierWithCasing(
            .ident,
            .snake_case,
            &has_err,
            "expected `snake_case` binding identifier before `:=`",
        );
        if (!has_err) try self.checkSingleCharBinding(ident_tok, 7);

        var type_node: NodeIndex = .none;
        if (self.peekKind() == .colon) {
            _ = try self.consumeLeaf(.token_leaf, .{});
            type_node = try self.parseType();
        } else if (self.isUnambiguousMissingColonTypeStart(false)) {
            has_err = true;
            try self.emitMissingColonBeforeType(ident_tok);
            type_node = try self.parseType();
        }

        const colon_eq_tok = try self.expectToken(
            .colon_eq,
            &has_err,
            "expected `:=` in format-string expression binding",
            "expected `:=` here",
        );

        const saved_cond_header = self.is_in_cond_header;
        self.is_in_cond_header = false;
        const init_expr = blk_bare_init: {
            defer self.is_in_cond_header = saved_cond_header;
            break :blk_bare_init try self.parseExpr(true);
        };

        self.cst.finishNode(walrus_cst, .{ .has_error = has_err });
        self.has_last_expr_block_body = false;
        const extra_words = [_]u32{
            @intFromBool(is_var),
            type_node.asInt(),
            init_expr.asInt(),
        };
        const extra_idx = try self.ast.appendExtraSlice(&extra_words);
        return self.ast.appendNodeWithCst(.{
            .tag = .walrus_expr,
            .main_token = colon_eq_tok,
            .lhs = PackedOperand.initToken(ident_tok),
            .rhs = PackedOperand.initExtra(extra_idx),
        }, walrus_cst);
    }

    /// Parses a standalone `f"…"` interpolation hole expression (allowing bare top-level `[var] x [: T] := expr`, `SW-035`).
    pub fn parseFmtHoleExpr(self: *Parser) anyerror!NodeIndex {
        const cst_start = self.cst.countNodes();
        const ast_start = self.ast.countNodes();
        const expr_node = if (self.isBareWalrusAt(0))
            try self.parseBareWalrusExpr()
        else
            try self.parseExpr(true);
        try self.validateWalrusDominanceInRange(
            cst_start,
            self.cst.countNodes(),
            ast_start,
            self.ast.countNodes(),
            true,
            expr_node,
        );
        return expr_node;
    }

    /// Validates `SW-035` strict left-to-right dominance for every `.walrus_expr` in `[ast_start..ast_end)`, emitting `E0215` on violations.
    fn validateWalrusDominanceInRange(
        self: *Parser,
        cst_start: usize,
        cst_end: usize,
        ast_start: usize,
        ast_end: usize,
        is_fmt_wrapper_item: bool,
        root_item_node: NodeIndex,
    ) anyerror!void {
        const clamped_ast_end = @min(ast_end, self.ast.countNodes());
        if (ast_start >= clamped_ast_end) return;

        const tags = self.ast.nodes.items(.tag);
        var has_any_walrus = false;
        for (tags[ast_start..clamped_ast_end]) |tag| {
            if (tag == .walrus_expr) {
                has_any_walrus = true;
                break;
            }
        }
        if (!has_any_walrus) return;

        const range_len = clamped_ast_end - ast_start;
        const visited = try self.ast.allocator.alloc(bool, range_len);
        defer self.ast.allocator.free(visited);
        @memset(visited, false);

        const extra_ends = try syntax_arenas.computeAstNodeExtraEnds(self.ast.allocator, self.ast);
        defer self.ast.allocator.free(extra_ends);

        // [1] Visit `f"…"` interpolation hole roots with positive top-level `:=` dominance:
        if (is_fmt_wrapper_item and !root_item_node.isNone() and root_item_node.asInt() < clamped_ast_end) {
            const root_node = self.ast.getNode(root_item_node);
            if (root_node.tag == .fn_decl and root_node.rhs.tag == .node) {
                const body_id = NodeIndex.fromInt(root_node.rhs.payload);
                if (!body_id.isNone() and body_id.asInt() < clamped_ast_end) {
                    const body_node = self.ast.getNode(body_id);
                    if (body_node.tag == .block) {
                        if (body_node.rhs.tag == .node) {
                            try self.validateWalrusDominanceNode(
                                NodeIndex.fromInt(body_node.rhs.payload),
                                ast_start,
                                clamped_ast_end,
                                visited,
                                extra_ends,
                                true,
                                true,
                                0,
                            );
                        }
                        if (body_node.lhs.tag == .extra) {
                            const stmt_slice = self.getAstExtraSliceWithEnds(body_id, false, extra_ends);
                            for (stmt_slice) |raw_stmt| {
                                const stmt_id = NodeIndex.fromInt(raw_stmt);
                                if (!stmt_id.isNone() and stmt_id.asInt() < clamped_ast_end) {
                                    const stmt_node = self.ast.getNode(stmt_id);
                                    if (stmt_node.tag == .local_var_decl and stmt_node.rhs.tag == .node) {
                                        try self.validateWalrusDominanceNode(
                                            NodeIndex.fromInt(stmt_node.rhs.payload),
                                            ast_start,
                                            clamped_ast_end,
                                            visited,
                                            extra_ends,
                                            true,
                                            true,
                                            0,
                                        );
                                    } else {
                                        try self.validateWalrusDominanceNode(
                                            stmt_id,
                                            ast_start,
                                            clamped_ast_end,
                                            visited,
                                            extra_ends,
                                            true,
                                            true,
                                            0,
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
            } else {
                try self.validateWalrusDominanceNode(
                    root_item_node,
                    ast_start,
                    clamped_ast_end,
                    visited,
                    extra_ends,
                    true,
                    true,
                    0,
                );
            }
        }

        // [2] Visit `.match_guard` CST subtrees (`Pat where CondExpr =>`) with positive `:=` dominance:
        const clamped_cst_end = @min(cst_end, self.cst.countNodes());
        var cst_idx = cst_start;
        while (cst_idx < clamped_cst_end) : (cst_idx += 1) {
            const cst_rec = self.cst.getNode(CstNodeIndex.fromInt(@intCast(cst_idx)));
            if (cst_rec.kind == .match_guard and cst_rec.subtree_size > 1) {
                const guard_lo: u32 = @intCast(cst_idx);
                const guard_hi: u32 = guard_lo +| cst_rec.subtree_size;
                var scan_ast: usize = clamped_ast_end;
                while (scan_ast > ast_start) {
                    scan_ast -= 1;
                    const origin = self.ast.ast_to_cst.items[scan_ast];
                    if (!origin.isNone() and origin.asInt() >= guard_lo and origin.asInt() < guard_hi) {
                        try self.validateWalrusDominanceNode(
                            NodeIndex.fromInt(@intCast(scan_ast)),
                            ast_start,
                            clamped_ast_end,
                            visited,
                            extra_ends,
                            true,
                            true,
                            0,
                        );
                        break;
                    }
                }
            }
        }

        // [3] Sweep all remaining unvisited AST roots in reverse post-order (parents before children):
        var rev_idx: usize = clamped_ast_end;
        while (rev_idx > ast_start) {
            rev_idx -= 1;
            if (!visited[rev_idx - ast_start]) {
                try self.validateWalrusDominanceNode(
                    NodeIndex.fromInt(@intCast(rev_idx)),
                    ast_start,
                    clamped_ast_end,
                    visited,
                    extra_ends,
                    false,
                    false,
                    0,
                );
            }
        }
    }

    /// Returns the exact `extra_data` slice for `node_id` using precomputed `extra_ends`.
    fn getAstExtraSliceWithEnds(
        self: *const Parser,
        node_id: NodeIndex,
        is_rhs: bool,
        extra_ends: []const u32,
    ) []const u32 {
        if (node_id.isNone() or node_id.asInt() >= extra_ends.len) return &.{};
        const node = self.ast.getNode(node_id);
        const op = if (is_rhs) node.rhs else node.lhs;
        if (op.tag != .extra) return &.{};
        const start_idx: usize = op.payload;
        const end_idx: usize = if (!is_rhs and node.lhs.tag == .extra and node.rhs.tag == .extra)
            @min(start_idx +| @as(usize, node.rhs.payload), self.ast.extra_data.items.len)
        else
            @min(@as(usize, extra_ends[node_id.asInt()]), self.ast.extra_data.items.len);
        if (start_idx >= end_idx) return &.{};
        return self.ast.extra_data.items[start_idx..end_idx];
    }

    /// Returns `true` if `cst_idx` lies inside a direct `.type_args` child of `call_cst`.
    fn isCstOriginInsideCallTypeArgs(
        self: *const Parser,
        call_cst: CstNodeIndex,
        child_origin: CstNodeIndex,
    ) bool {
        if (call_cst.isNone() or child_origin.isNone()) return false;
        if (call_cst.asInt() >= self.cst.countNodes()) return false;
        const call_rec = self.cst.getNode(call_cst);
        const call_end: usize = @min(
            @as(usize, call_cst.asInt()) + @max(@as(usize, call_rec.subtree_size), 1),
            self.cst.countNodes(),
        );
        var cur: usize = @as(usize, call_cst.asInt()) + 1;
        while (cur < call_end) {
            const sub_rec = self.cst.getNode(CstNodeIndex.fromInt(@intCast(cur)));
            const sub_len = @max(@as(usize, sub_rec.subtree_size), 1);
            if (sub_rec.kind == .type_args) {
                const orig_idx: usize = child_origin.asInt();
                if (orig_idx >= cur and orig_idx < cur + sub_len) return true;
            }
            cur += sub_len;
        }
        return false;
    }

    /// Returns `true` if `array_cst` is a `[val; count]` repeat array expression with a direct `.semi` leaf.
    fn isRepeatArrayCst(self: *const Parser, array_cst: CstNodeIndex) bool {
        if (array_cst.isNone() or array_cst.asInt() >= self.cst.countNodes()) return false;
        const arr_rec = self.cst.getNode(array_cst);
        const arr_end: usize = @min(
            @as(usize, array_cst.asInt()) + @max(@as(usize, arr_rec.subtree_size), 1),
            self.cst.countNodes(),
        );
        var cur: usize = @as(usize, array_cst.asInt()) + 1;
        while (cur < arr_end) {
            const sub_rec = self.cst.getNode(CstNodeIndex.fromInt(@intCast(cur)));
            const sub_len = @max(@as(usize, sub_rec.subtree_size), 1);
            if (sub_len == 1 and !sub_rec.token.isNone() and
                sub_rec.token.asInt() < self.token_buffer.countTokens() and
                self.token_buffer.getToken(sub_rec.token).kind == .semi)
            {
                return true;
            }
            cur += sub_len;
        }
        return false;
    }

    /// Recursively checks `SW-035` `:=` dominance across `node_id` and its sub-expressions.
    fn validateWalrusDominanceNode(
        self: *Parser,
        node_id: NodeIndex,
        ast_start: usize,
        ast_end: usize,
        visited: []bool,
        extra_ends: []const u32,
        can_bind_uncond: bool,
        allow_positive_and_tail: bool,
        depth: u32,
    ) anyerror!void {
        if (depth >= self.options.max_depth or node_id.isNone()) return;
        const idx: usize = node_id.asInt();
        if (idx < ast_start or idx >= ast_end) return;
        if (visited[idx - ast_start]) return;
        visited[idx - ast_start] = true;

        const node = self.ast.getNode(node_id);
        switch (node.tag) {
            .walrus_expr => {
                const slice = self.getAstExtraSliceWithEnds(node_id, true, extra_ends);
                if (slice.len >= 3) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(slice[1]),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(slice[2]),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                }
                if (!can_bind_uncond) {
                    const colon_eq_span = self.getTokenSpan(node.main_token);
                    try self.emitWalrusPositionError(
                        colon_eq_span,
                        "`:=` binding does not strictly dominate any subsequent sub-expression or branch",
                        "use `let` or `var` for a local statement, or place `(x := expr)` in a positive " ++
                            "`if`/`while`/`match` header, positive `and` chain, `f\"…\"` hole, or argument/initializer list",
                    );
                    const cst_orig = self.ast.getCstOrigin(node_id);
                    if (!cst_orig.isNone() and cst_orig.asInt() < self.cst.countNodes()) {
                        self.cst.nodes.items(.flags)[cst_orig.asInt()].has_error = true;
                    }
                    self.ast.nodes.items(.tag)[idx] = .expr_hole;
                }
            },
            .if_expr => {
                if (node.lhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.lhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        true,
                        true,
                        depth + 1,
                    );
                }
                if (node.rhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.rhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                } else if (node.rhs.tag == .extra) {
                    for (self.getAstExtraSliceWithEnds(node_id, true, extra_ends)) |raw_branch| {
                        try self.validateWalrusDominanceNode(
                            NodeIndex.fromInt(raw_branch),
                            ast_start,
                            ast_end,
                            visited,
                            extra_ends,
                            false,
                            false,
                            depth + 1,
                        );
                    }
                }
            },
            .while_stmt => {
                const hdr_slice = self.getAstExtraSliceWithEnds(node_id, false, extra_ends);
                if (hdr_slice.len >= 1) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(hdr_slice[0]),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        true,
                        true,
                        depth + 1,
                    );
                }
                if (node.rhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.rhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                }
            },
            .for_stmt => {
                const hdr_slice = self.getAstExtraSliceWithEnds(node_id, false, extra_ends);
                if (hdr_slice.len >= 2) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(hdr_slice[0]),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(hdr_slice[1]),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                }
                if (node.rhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.rhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                }
            },
            .match_expr => {
                if (node.lhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.lhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        true,
                        true,
                        depth + 1,
                    );
                }
                for (self.getAstExtraSliceWithEnds(node_id, true, extra_ends)) |raw_arm_item| {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(raw_arm_item),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                }
            },
            .with_expr => {
                const bind_slice = self.getAstExtraSliceWithEnds(node_id, false, extra_ends);
                var bind_off: usize = 2;
                while (bind_off < bind_slice.len) : (bind_off += 2) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(bind_slice[bind_off]),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                }
                if (node.rhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.rhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                }
            },
            .binary_expr => {
                const op_kind = if (!node.main_token.isNone() and
                    node.main_token.asInt() < self.token_buffer.countTokens())
                    self.token_buffer.getToken(node.main_token).kind
                else
                    TokenKind.invalid_token;

                if (op_kind == .kw_and) {
                    var conjuncts: std.ArrayListUnmanaged(NodeIndex) = .empty;
                    defer conjuncts.deinit(self.ast.allocator);
                    try self.collectFlatAndConjuncts(
                        node_id,
                        ast_start,
                        ast_end,
                        visited,
                        &conjuncts,
                        0,
                    );
                    for (conjuncts.items, 0..) |conj_id, i| {
                        const is_last = (i + 1 == conjuncts.items.len);
                        const conj_can_bind = if (is_last) allow_positive_and_tail else true;
                        const conj_allow_tail = if (is_last) allow_positive_and_tail else false;
                        try self.validateWalrusDominanceNode(
                            conj_id,
                            ast_start,
                            ast_end,
                            visited,
                            extra_ends,
                            conj_can_bind,
                            conj_allow_tail,
                            depth + 1,
                        );
                    }
                } else if (op_kind == .kw_or or op_kind == .pipepipe) {
                    if (node.lhs.tag == .node) {
                        try self.validateWalrusDominanceNode(
                            NodeIndex.fromInt(node.lhs.payload),
                            ast_start,
                            ast_end,
                            visited,
                            extra_ends,
                            false,
                            false,
                            depth + 1,
                        );
                    }
                    if (node.rhs.tag == .node) {
                        try self.validateWalrusDominanceNode(
                            NodeIndex.fromInt(node.rhs.payload),
                            ast_start,
                            ast_end,
                            visited,
                            extra_ends,
                            false,
                            false,
                            depth + 1,
                        );
                    }
                } else if (op_kind == .kw_orelse or op_kind == .kw_catch) {
                    if (node.lhs.tag == .node) {
                        try self.validateWalrusDominanceNode(
                            NodeIndex.fromInt(node.lhs.payload),
                            ast_start,
                            ast_end,
                            visited,
                            extra_ends,
                            can_bind_uncond,
                            false,
                            depth + 1,
                        );
                    }
                    if (node.rhs.tag == .node) {
                        try self.validateWalrusDominanceNode(
                            NodeIndex.fromInt(node.rhs.payload),
                            ast_start,
                            ast_end,
                            visited,
                            extra_ends,
                            false,
                            false,
                            depth + 1,
                        );
                    }
                } else {
                    if (node.lhs.tag == .node) {
                        try self.validateWalrusDominanceNode(
                            NodeIndex.fromInt(node.lhs.payload),
                            ast_start,
                            ast_end,
                            visited,
                            extra_ends,
                            can_bind_uncond,
                            false,
                            depth + 1,
                        );
                    }
                    if (node.rhs.tag == .node) {
                        try self.validateWalrusDominanceNode(
                            NodeIndex.fromInt(node.rhs.payload),
                            ast_start,
                            ast_end,
                            visited,
                            extra_ends,
                            can_bind_uncond,
                            false,
                            depth + 1,
                        );
                    }
                }
            },
            .unary_expr => {
                const op_kind = if (!node.main_token.isNone() and
                    node.main_token.asInt() < self.token_buffer.countTokens())
                    self.token_buffer.getToken(node.main_token).kind
                else
                    TokenKind.invalid_token;
                const child_can_bind = if (op_kind == .kw_not or op_kind == .bang) false else can_bind_uncond;
                if (node.lhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.lhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        child_can_bind,
                        false,
                        depth + 1,
                    );
                }
            },
            .is_expr => {
                const is_negated = !node.main_token.isNone() and
                    node.main_token.asInt() < self.token_buffer.countTokens() and
                    self.token_buffer.getToken(node.main_token).kind == .kw_not;
                if (node.lhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.lhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        if (is_negated) false else can_bind_uncond,
                        false,
                        depth + 1,
                    );
                }
                if (node.rhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.rhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                }
            },
            .cast_expr => {
                if (node.lhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.lhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        can_bind_uncond,
                        false,
                        depth + 1,
                    );
                }
                if (node.rhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.rhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                }
            },
            .try_expr, .await_expr, .deref_expr, .field_access => {
                if (node.lhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.lhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        can_bind_uncond,
                        false,
                        depth + 1,
                    );
                }
            },
            .index_expr, .range_expr, .pipe_expr => {
                if (node.lhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.lhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        can_bind_uncond,
                        false,
                        depth + 1,
                    );
                }
                if (node.rhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.rhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        can_bind_uncond,
                        false,
                        depth + 1,
                    );
                } else if (node.rhs.tag == .extra) {
                    for (self.getAstExtraSliceWithEnds(node_id, true, extra_ends)) |raw_idx_expr| {
                        try self.validateWalrusDominanceNode(
                            NodeIndex.fromInt(raw_idx_expr),
                            ast_start,
                            ast_end,
                            visited,
                            extra_ends,
                            can_bind_uncond,
                            false,
                            depth + 1,
                        );
                    }
                }
            },
            .named_arg => {
                if (node.lhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.lhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        can_bind_uncond,
                        allow_positive_and_tail,
                        depth + 1,
                    );
                }
            },
            .call_expr => {
                const has_call_args = node.rhs.tag == .node or
                    (node.rhs.tag == .extra and self.getAstExtraSliceWithEnds(node_id, true, extra_ends).len > 0);
                if (node.lhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.lhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        can_bind_uncond or has_call_args,
                        false,
                        depth + 1,
                    );
                }
                if (node.rhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.rhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        true,
                        false,
                        depth + 1,
                    );
                } else if (node.rhs.tag == .extra) {
                    for (self.getAstExtraSliceWithEnds(node_id, true, extra_ends)) |raw_arg| {
                        try self.validateWalrusDominanceNode(
                            NodeIndex.fromInt(raw_arg),
                            ast_start,
                            ast_end,
                            visited,
                            extra_ends,
                            true,
                            true,
                            depth + 1,
                        );
                    }
                }
            },
            .method_call, .generic_call, .incomplete_call => {
                if (node.lhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.lhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        can_bind_uncond,
                        false,
                        depth + 1,
                    );
                }
                const call_cst = self.ast.getCstOrigin(node_id);
                const call_cst_kind = if (!call_cst.isNone() and call_cst.asInt() < self.cst.countNodes())
                    self.cst.getNode(call_cst).kind
                else
                    CstNodeKind.invalid_parse_subtree;
                const has_leading_member_tok = node.tag == .method_call or
                    (node.tag == .incomplete_call and call_cst_kind == .field_or_method_expr);
                const items_slice = self.getAstExtraSliceWithEnds(node_id, true, extra_ends);
                const start_item: usize = if (has_leading_member_tok and items_slice.len > 0) 1 else 0;
                for (items_slice[start_item..]) |raw_item| {
                    const child_id = NodeIndex.fromInt(raw_item);
                    const is_type_arg = !child_id.isNone() and
                        child_id.asInt() < self.ast.ast_to_cst.items.len and
                        self.isCstOriginInsideCallTypeArgs(call_cst, self.ast.getCstOrigin(child_id));
                    try self.validateWalrusDominanceNode(
                        child_id,
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        !is_type_arg,
                        !is_type_arg,
                        depth + 1,
                    );
                }
            },
            .struct_lit => {
                if (node.lhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.lhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                }
                for (self.getAstExtraSliceWithEnds(node_id, true, extra_ends)) |raw_field| {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(raw_field),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        true,
                        true,
                        depth + 1,
                    );
                }
            },
            .contextual_variant => {
                for (self.getAstExtraSliceWithEnds(node_id, true, extra_ends)) |raw_arg| {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(raw_arg),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        true,
                        true,
                        depth + 1,
                    );
                }
            },
            .tuple_lit => {
                for (self.getAstExtraSliceWithEnds(node_id, false, extra_ends)) |raw_elem| {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(raw_elem),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        true,
                        true,
                        depth + 1,
                    );
                }
            },
            .array_lit => {
                const is_repeat = self.isRepeatArrayCst(self.ast.getCstOrigin(node_id));
                for (self.getAstExtraSliceWithEnds(node_id, false, extra_ends)) |raw_elem| {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(raw_elem),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        !is_repeat,
                        !is_repeat,
                        depth + 1,
                    );
                }
            },
            .closure_expr => {
                if (node.rhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.rhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                }
            },
            .struct_decl, .bit_field_decl => {
                if (node.rhs.tag == .token and node.lhs.tag == .extra) {
                    const tup_slice = self.getAstExtraSliceWithEnds(node_id, false, extra_ends);
                    if (tup_slice.len > 1) {
                        for (tup_slice[1..]) |raw_ty| {
                            try self.validateWalrusDominanceNode(
                                NodeIndex.fromInt(raw_ty),
                                ast_start,
                                ast_end,
                                visited,
                                extra_ends,
                                false,
                                false,
                                depth + 1,
                            );
                        }
                    }
                } else if (node.lhs.tag == .node and node.rhs.tag == .extra) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.lhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                    const bf_slice = self.getAstExtraSliceWithEnds(node_id, true, extra_ends);
                    if (bf_slice.len >= 1) {
                        const member_count: usize = bf_slice[0];
                        var m_idx: usize = 0;
                        while (m_idx < member_count and 1 + m_idx * 3 + 2 < bf_slice.len) : (m_idx += 1) {
                            const base = 1 + m_idx * 3;
                            try self.validateWalrusDominanceNode(
                                NodeIndex.fromInt(bf_slice[base + 1]),
                                ast_start,
                                ast_end,
                                visited,
                                extra_ends,
                                false,
                                false,
                                depth + 1,
                            );
                            try self.validateWalrusDominanceNode(
                                NodeIndex.fromInt(bf_slice[base + 2]),
                                ast_start,
                                ast_end,
                                visited,
                                extra_ends,
                                false,
                                false,
                                depth + 1,
                            );
                        }
                    }
                } else if (node.lhs.tag == .extra) {
                    for (self.getAstExtraSliceWithEnds(node_id, false, extra_ends)) |raw_field| {
                        try self.validateWalrusDominanceNode(
                            NodeIndex.fromInt(raw_field),
                            ast_start,
                            ast_end,
                            visited,
                            extra_ends,
                            false,
                            false,
                            depth + 1,
                        );
                    }
                }
            },
            .subscript_decl => {
                if (node.lhs.tag == .extra) {
                    for (self.getAstExtraSliceWithEnds(node_id, false, extra_ends)) |raw_sig| {
                        try self.validateWalrusDominanceNode(
                            NodeIndex.fromInt(raw_sig),
                            ast_start,
                            ast_end,
                            visited,
                            extra_ends,
                            false,
                            false,
                            depth + 1,
                        );
                    }
                }
                if (node.rhs.tag == .extra) {
                    const arm_slice = self.getAstExtraSliceWithEnds(node_id, true, extra_ends);
                    var arm_off: usize = 0;
                    while (arm_off < arm_slice.len) : (arm_off += 2) {
                        try self.validateWalrusDominanceNode(
                            NodeIndex.fromInt(arm_slice[arm_off]),
                            ast_start,
                            ast_end,
                            visited,
                            extra_ends,
                            false,
                            false,
                            depth + 1,
                        );
                    }
                }
            },
            .impl_decl => {
                const view = self.ast.getImplDeclView(node_id, extra_ends);
                if (!view.trait_node.isNone()) {
                    try self.validateWalrusDominanceNode(
                        view.trait_node,
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                }
                if (!view.single_target.isNone()) {
                    try self.validateWalrusDominanceNode(
                        view.single_target,
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                }
                for (view.extra_targets) |raw_target| {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(raw_target),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                }
                for (view.members) |raw_member| {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(raw_member),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                }
            },
            .extern_block_decl => {
                for (self.ast.getExternBlockItems(node_id)) |raw_ext_item| {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(raw_ext_item),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                }
            },
            .extern_static_decl => {
                if (node.lhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.lhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                }
            },
            .block,
            .fn_decl,
            .enum_decl,
            .union_decl,
            .trait_decl,
            .generic_type,
            .tuple_type,
            .fn_type,
            .closure_type,
            => {
                if (node.lhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.lhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                } else if (node.lhs.tag == .extra) {
                    for (self.getAstExtraSliceWithEnds(node_id, false, extra_ends)) |raw_child| {
                        try self.validateWalrusDominanceNode(
                            NodeIndex.fromInt(raw_child),
                            ast_start,
                            ast_end,
                            visited,
                            extra_ends,
                            false,
                            false,
                            depth + 1,
                        );
                    }
                }
                if (node.rhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.rhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                } else if (node.rhs.tag == .extra) {
                    for (self.getAstExtraSliceWithEnds(node_id, true, extra_ends)) |raw_child| {
                        try self.validateWalrusDominanceNode(
                            NodeIndex.fromInt(raw_child),
                            ast_start,
                            ast_end,
                            visited,
                            extra_ends,
                            false,
                            false,
                            depth + 1,
                        );
                    }
                }
            },
            else => {
                if (node.lhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.lhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                }
                if (node.rhs.tag == .node) {
                    try self.validateWalrusDominanceNode(
                        NodeIndex.fromInt(node.rhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        extra_ends,
                        false,
                        false,
                        depth + 1,
                    );
                }
            },
        }
    }

    /// Flattens a tree of `.kw_and` `binary_expr` nodes in left-to-right order, marking intermediate `and` nodes visited.
    fn collectFlatAndConjuncts(
        self: *Parser,
        node_id: NodeIndex,
        ast_start: usize,
        ast_end: usize,
        visited: []bool,
        out_list: *std.ArrayListUnmanaged(NodeIndex),
        depth: u32,
    ) anyerror!void {
        if (depth >= self.options.max_depth or node_id.isNone()) return;
        const idx: usize = node_id.asInt();
        if (idx >= ast_start and idx < ast_end) {
            const node = self.ast.getNode(node_id);
            if (node.tag == .binary_expr and
                !node.main_token.isNone() and
                node.main_token.asInt() < self.token_buffer.countTokens() and
                self.token_buffer.getToken(node.main_token).kind == .kw_and)
            {
                visited[idx - ast_start] = true;
                if (node.lhs.tag == .node) {
                    try self.collectFlatAndConjuncts(
                        NodeIndex.fromInt(node.lhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        out_list,
                        depth + 1,
                    );
                }
                if (node.rhs.tag == .node) {
                    try self.collectFlatAndConjuncts(
                        NodeIndex.fromInt(node.rhs.payload),
                        ast_start,
                        ast_end,
                        visited,
                        out_list,
                        depth + 1,
                    );
                }
                return;
            }
        }
        try out_list.append(self.ast.allocator, node_id);
    }

    /// Parses `LoopExpr = ["^" IDENT] "loop" Block` (`DR-32`).
    fn parseLoopExpr(
        self: *Parser,
        opt_existing_cst: ?CstNodeIndex,
        label_tok: TokenIndex,
    ) anyerror!NodeIndex {
        const loop_cst = opt_existing_cst orelse try self.startCstNode(.loop_expr);
        const loop_tok = try self.consumeLeaf(.loop_introducer, .{});
        const body_node = try self.parseBlock();
        self.cst.finishNode(loop_cst, .{});
        self.has_last_expr_block_body = true;
        return self.ast.appendNodeWithCst(.{
            .tag = .loop_expr,
            .main_token = loop_tok,
            .lhs = PackedOperand.initNode(body_node),
            .rhs = if (!label_tok.isNone()) PackedOperand.initToken(label_tok) else .NONE,
        }, loop_cst);
    }

    /// Parses `WithExpr = "with" ContextBinding { "," ContextBinding } [","] Block` (`SE-08`).
    fn parseWithExpr(self: *Parser) anyerror!NodeIndex {
        const with_cst = try self.startCstNode(.with_expr);
        self.pushState(.block_stmt_loop, with_cst) catch |err| switch (err) {
            error.ParseDepthExceeded => {
                return self.recoverDepthOverflow(with_cst, EXPR_SYNC_STOP_SET, .expr_hole);
            },
            else => return err,
        };
        defer self.popStates(1);

        const saved_cond_header = self.is_in_cond_header;
        self.is_in_cond_header = false;
        defer self.is_in_cond_header = saved_cond_header;

        var has_error = false;
        const with_tok = try self.consumeLeaf(.token_leaf, .{});

        var binding_words: std.ArrayList(u32) = .empty;
        defer binding_words.deinit(self.ast.allocator);
        try binding_words.append(self.ast.allocator, 0);
        var binding_count: u32 = 0;

        while (self.peekKind() != .lbrace and
            self.peekKind() != .rbrace and
            self.peekKind() != .semi and
            self.peekKind() != .eof)
        {
            const loop_start = self.cursor;
            const bind_cst = try self.startCstNode(.context_binding);
            var has_bind_err = false;

            _ = try self.expectToken(
                .kw_context,
                &has_bind_err,
                "expected `context.<slot> = expr` binding after `with`",
                "expected `context` here",
            );
            _ = try self.expectToken(
                .dot,
                &has_bind_err,
                "expected `.` after `context` in `with` binding",
                "expected `.` here",
            );
            const slot_tok = try self.expectIdentifierRefWithCasing(
                .ident,
                .snake_case,
                &has_bind_err,
                "expected `snake_case` context slot identifier after `context.`",
            );
            _ = try self.expectToken(
                .eq,
                &has_bind_err,
                "expected `=` after `context.<slot>`",
                "expected `=` here",
            );
            const saved_with_val = self.is_in_with_binding_val;
            self.is_in_with_binding_val = true;
            const val_expr = blk_with_val: {
                defer self.is_in_with_binding_val = saved_with_val;
                break :blk_with_val try self.parseExpr(false);
            };

            if (has_bind_err) has_error = true;
            self.cst.finishNode(bind_cst, .{ .has_error = has_bind_err });

            try binding_words.append(self.ast.allocator, slot_tok.asInt());
            try binding_words.append(self.ast.allocator, val_expr.asInt());
            binding_count += 1;

            if (self.peekKind() == .comma) {
                _ = try self.consumeLeaf(.token_leaf, .{});
            } else {
                break;
            }
            if (self.cursor == loop_start) break;
        }

        if (binding_count == 0) {
            has_error = true;
            try self.emitUnexpectedToken(
                self.peekTokenIndexNth(0),
                "expected `context.<slot> = expr` binding after `with`",
                "missing context binding",
            );
        }
        binding_words.items[0] = binding_count;

        const body_block = try self.parseBlock();
        self.cst.finishNode(with_cst, .{ .has_error = has_error });
        self.has_last_expr_block_body = true;

        const extra_idx = try self.ast.appendExtraSlice(binding_words.items);
        return self.ast.appendNodeWithCst(.{
            .tag = .with_expr,
            .main_token = with_tok,
            .lhs = PackedOperand.initExtra(extra_idx),
            .rhs = PackedOperand.initNode(body_block),
        }, with_cst);
    }

    /// Parses `^label (for | comptime for | while | loop | match)` (`DR-32` `ADR-32A`, emitting `E0260` on spaces or `{}`).
    fn parseCaretLabeledControlExpr(self: *Parser, is_struct_lit_allowed: bool) anyerror!NodeIndex {
        try self.flushCarrierTokens();
        const after_label_off: usize = if (isIdentifierKind(self.peekKindNth(1))) 2 else 1;
        const target_kw = self.peekKindNth(after_label_off);
        const is_valid_control = switch (target_kw) {
            .kw_for, .kw_while, .kw_loop, .kw_match => true,
            .kw_comptime => self.peekKindNth(after_label_off + 1) == .kw_for,
            else => false,
        };

        if (is_valid_control) {
            const loop_kind = switch (target_kw) {
                .kw_while => CstNodeKind.while_stmt,
                .kw_loop => CstNodeKind.loop_expr,
                .kw_match => CstNodeKind.match_expr,
                else => CstNodeKind.for_stmt,
            };
            const outer_cst = try self.startCstNode(loop_kind);
            const label_cst = try self.startCstNode(.loop_label);
            var has_label_err = false;
            const caret_tok = try self.consumeLeaf(.token_leaf, .{});
            const caret_span = self.getTokenSpan(caret_tok);
            const next_tok = self.peekTokenIndexNth(0);
            const next_span = self.getTokenSpan(next_tok);
            if (isIdentifierKind(self.peekKind()) and caret_span.end_byte != next_span.start_byte) {
                has_label_err = true;
                const full_span = Span.init(self.file_id, caret_span.start_byte, next_span.end_byte);
                const opt_fix = if (self.diagnostic_sink) |sink|
                    try std.fmt.allocPrint(sink.arena.asAllocator(), "^{s}", .{self.getTokenLexeme(next_tok)})
                else
                    null;
                try self.emitDiagnosticWithFix(
                    .e0260_invalid_or_retired_control_label,
                    full_span,
                    "whitespace is not allowed between `^` and control-flow label (`DR-32`); write `^label`",
                    "remove whitespace after `^`",
                    full_span,
                    opt_fix,
                    "attach `^` flush to control label",
                );
            }
            const label_tok = try self.expectIdentifierWithCasing(
                .ident,
                .snake_case,
                &has_label_err,
                "expected `snake_case` loop or `match` label after `^`",
            );
            self.cst.finishNode(label_cst, .{ .has_error = has_label_err });

            return switch (loop_kind) {
                .while_stmt => self.parseWhileExpr(outer_cst, label_tok),
                .loop_expr => self.parseLoopExpr(outer_cst, label_tok),
                .match_expr => self.parseMatchExpr(outer_cst),
                else => self.parseForExpr(outer_cst, label_tok),
            };
        }

        // Labeled `{ … }` block or non-control construct (`E0260`):
        const is_labeled_block = target_kw == .lbrace;
        const wrap_cst = try self.startCstNode(if (is_labeled_block) .block else .invalid_parse_subtree);
        const label_cst = try self.startCstNode(.loop_label);
        const caret_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
        var end_byte = self.getTokenSpan(caret_tok).end_byte;
        if (isIdentifierKind(self.peekKind())) {
            const bad_lbl = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            end_byte = self.getTokenSpan(bad_lbl).end_byte;
        }
        self.cst.finishNode(label_cst, .{ .has_error = true });
        const lbl_span = Span.init(self.file_id, self.getTokenSpan(caret_tok).start_byte, end_byte);
        try self.emitDiagnosticWithFix(
            .e0260_invalid_or_retired_control_label,
            lbl_span,
            if (is_labeled_block)
                "labeled `{ … }` blocks are not supported in CoreX (`DR-32`); attach `^label` only to `for`, `while`, `loop`, or `match`"
            else
                "`^label` can only attach to `for`, `while`, `loop`, or `match` (`DR-32`)",
            if (is_labeled_block) "labeled blocks are forbidden" else "invalid `^label` target",
            null,
            null,
            null,
        );
        if (self.peekKind() == .lbrace) {
            const blk_node = try self.parseBlock();
            self.cst.finishNode(wrap_cst, .{ .has_error = true });
            if (!blk_node.isNone() and blk_node.asInt() < self.ast.ast_to_cst.items.len) {
                self.ast.ast_to_cst.items[blk_node.asInt()] = wrap_cst;
            }
            return blk_node;
        }
        const recovered_expr = if (isExprStart(self.peekKind(), is_struct_lit_allowed))
            try self.parseExpr(is_struct_lit_allowed)
        else
            try self.ast.appendNodeWithCst(.{
                .tag = .expr_hole,
                .main_token = caret_tok,
            }, wrap_cst);
        self.cst.finishNode(wrap_cst, .{ .has_error = true });
        return recovered_expr;
    }

    /// Parses an identifier, type, primitive type, or retired colon-labeled loop/`match` primary expression.
    fn parsePathOrConstructExpr(self: *Parser, is_struct_lit_allowed: bool) anyerror!NodeIndex {
        _ = is_struct_lit_allowed;
        try self.flushCarrierTokens();

        // Recover retired colon-labeled loop, `match`, or `{ … }` block (`label: for …` -> `^label`, `E0260`):
        if (self.isLabeledLoopStart()) {
            if (self.peekKindNth(2) == .lbrace) {
                const blk_cst = try self.startCstNode(.block);
                const label_cst = try self.startCstNode(.loop_label);
                var dummy_err = true;
                const label_tok = try self.expectIdentifierWithCasing(
                    .ident,
                    .snake_case,
                    &dummy_err,
                    "expected `snake_case` label",
                );
                const colon_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                self.cst.finishNode(label_cst, .{ .has_error = true });
                try self.emitDiagnosticWithFix(
                    .e0260_invalid_or_retired_control_label,
                    Span.init(
                        self.file_id,
                        self.getTokenSpan(label_tok).start_byte,
                        self.getTokenSpan(colon_tok).end_byte,
                    ),
                    "labeled `{ … }` blocks are not supported in CoreX (`DR-32`); use tail-expression blocks or `^label` on loops/`match`",
                    "labeled blocks are forbidden",
                    null,
                    null,
                    null,
                );
                const inner_blk = try self.parseBlock();
                self.cst.finishNode(blk_cst, .{ .has_error = true });
                if (!inner_blk.isNone() and inner_blk.asInt() < self.ast.ast_to_cst.items.len) {
                    self.ast.ast_to_cst.items[inner_blk.asInt()] = blk_cst;
                }
                return inner_blk;
            }

            const loop_kind = switch (self.peekKindNth(2)) {
                .kw_while => CstNodeKind.while_stmt,
                .kw_loop => CstNodeKind.loop_expr,
                .kw_match => CstNodeKind.match_expr,
                else => CstNodeKind.for_stmt,
            };
            const outer_cst = try self.startCstNode(loop_kind);
            const label_cst = try self.startCstNode(.loop_label);
            var has_label_err = true;
            const label_tok = try self.expectIdentifierWithCasing(
                .ident,
                .snake_case,
                &has_label_err,
                "expected `snake_case` loop or `match` label",
            );
            const colon_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            self.cst.finishNode(label_cst, .{ .has_error = true });

            const full_span = Span.init(
                self.file_id,
                self.getTokenSpan(label_tok).start_byte,
                self.getTokenSpan(colon_tok).end_byte,
            );
            const opt_fix = if (self.diagnostic_sink) |sink|
                try std.fmt.allocPrint(sink.arena.asAllocator(), "^{s}", .{self.getTokenLexeme(label_tok)})
            else
                null;
            try self.emitDiagnosticWithFix(
                .e0260_invalid_or_retired_control_label,
                full_span,
                "`label:` control-flow prefix has been retired (`DR-32`); write symmetric `^label` instead",
                "retired `label:` prefix; write `^label`",
                full_span,
                opt_fix,
                "replace `label:` with `^label`",
            );

            return switch (loop_kind) {
                .while_stmt => self.parseWhileExpr(outer_cst, label_tok),
                .loop_expr => self.parseLoopExpr(outer_cst, label_tok),
                .match_expr => self.parseMatchExpr(outer_cst),
                else => self.parseForExpr(outer_cst, label_tok),
            };
        }

        const first_tok = try self.consumeLeaf(.ident_pat, .{});
        const first_leaf_cst = CstNodeIndex.fromInt(@intCast(self.cst.countNodes() - 1));
        return self.ast.appendNodeWithCst(.{
            .tag = .ident_expr,
            .main_token = first_tok,
        }, first_leaf_cst);
    }

    /// Parses `StructLiteral = "{" [ FieldInit { "," FieldInit } [ "," ] ] [ ".." [ ["own"] Expr ] [ "," ] ] "}" ;` (`SE-14`).
    fn parseStructLiteralBody(
        self: *Parser,
        field_nodes: *std.ArrayList(u32),
        has_error: *bool,
    ) anyerror!void {
        const saved_cond_header = self.is_in_cond_header;
        const saved_stmt_lhs = self.is_in_stmt_lhs;
        const saved_lhs_place = self.is_in_lhs_place;
        const saved_with_val = self.is_in_with_binding_val;
        self.is_in_cond_header = false;
        self.is_in_stmt_lhs = false;
        self.is_in_with_binding_val = false;
        defer {
            self.is_in_cond_header = saved_cond_header;
            self.is_in_stmt_lhs = saved_stmt_lhs;
            self.is_in_lhs_place = saved_lhs_place;
            self.is_in_with_binding_val = saved_with_val;
        }
        const open_brace = try self.consumeLeaf(.struct_lit_start, .{});
        self.pushState(.struct_lit_fields_loop, CstNodeIndex.fromInt(@intCast(self.cst.countNodes() - 1))) catch |err| switch (err) {
            error.ParseDepthExceeded => {
                const hole_cst = try self.startCstNode(.invalid_parse_subtree);
                _ = try self.recoverDepthOverflow(hole_cst, EXPR_SYNC_STOP_SET, .expr_hole);
                has_error.* = true;
                return;
            },
            else => return err,
        };
        defer self.popStates(1);

        while (self.peekKind() != .rbrace and self.peekKind() != .eof) {
            const loop_start = self.cursor;
            const field_cst = try self.startCstNode(.field_init);
            var has_field_err = false;

            if (self.peekKind() == .dotdot) {
                const dotdot_tok = try self.consumeLeaf(.token_leaf, .{});
                if (self.peekKind() != .rbrace and
                    self.peekKind() != .comma and
                    self.peekKind() != .eof)
                {
                    self.is_in_lhs_place = false;
                    defer self.is_in_lhs_place = saved_lhs_place;
                    try field_nodes.append(self.ast.allocator, (try self.parseExpr(true)).asInt());
                }
                self.cst.finishNode(field_cst, .{});
                if (self.peekKind() == .comma) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                }
                if (self.peekKind() != .rbrace and self.peekKind() != .eof) {
                    has_error.* = true;
                    try self.emitUnexpectedToken(
                        dotdot_tok,
                        "`..` struct spread/default rest must be the final entry in a struct literal",
                        "move `..` to the end of the struct literal",
                    );
                    continue;
                }
                break;
            }

            if (isIdentifierKind(self.peekKind())) {
                const field_tok = try self.expectIdentifierRefWithCasing(
                    .ident,
                    .snake_case,
                    &has_field_err,
                    "expected `snake_case` struct field initializer name",
                );
                if (self.peekKind() == .colon) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    const expr_cst_before = self.cst.countNodes();
                    const val_expr = try self.parseExpr(true);
                    try field_nodes.append(self.ast.allocator, val_expr.asInt());
                    if (!has_field_err and self.cst.countNodes() == expr_cst_before + 1 and !val_expr.isNone()) {
                        const val_node = self.ast.getNode(val_expr);
                        if (val_node.tag == .ident_expr and !val_node.main_token.isNone() and
                            self.token_buffer.getToken(val_node.main_token).kind != .at)
                        {
                            const field_lex = self.getTokenLexeme(field_tok);
                            const val_lex = self.getTokenLexeme(val_node.main_token);
                            if (field_lex.len > 0 and std.mem.eql(u8, field_lex, val_lex)) {
                                const field_span = self.getTokenSpan(field_tok);
                                const val_span = self.getTokenSpan(val_node.main_token);
                                const has_cmt = hasCommentMarkerInSlice(
                                    self.source,
                                    field_span.end_byte,
                                    val_span.end_byte,
                                );
                                try self.recordOrEmitParserLintCandidate(.{
                                    .rule_id = .non_idiomatic_syntax,
                                    .fix_kind = 12,
                                    .start_byte = field_span.start_byte,
                                    .end_byte = val_span.end_byte,
                                    .node_or_tok = field_cst.asInt(),
                                    .aux_payload = if (has_cmt) std.math.maxInt(u64) else field_span.end_byte,
                                });
                            }
                        }
                    }
                } else {
                    const shorthand_node = try self.ast.appendNodeWithCst(.{
                        .tag = .ident_expr,
                        .main_token = field_tok,
                    }, field_cst);
                    try field_nodes.append(self.ast.allocator, shorthand_node.asInt());
                }
            } else {
                has_field_err = true;
                has_error.* = true;
                try self.emitUnexpectedToken(
                    self.peekTokenIndexNth(0),
                    "expected field initializer inside struct literal",
                    "unexpected token in struct literal",
                );
                try self.skipToRecoveryAnchor(
                    STRUCT_FIELD_CONSUME_SET,
                    STRUCT_FIELD_STOP_SET,
                    false,
                );
            }

            if (has_field_err) has_error.* = true;
            self.cst.finishNode(field_cst, .{ .has_error = has_field_err });

            if (self.peekKind() == .comma) {
                _ = try self.consumeLeaf(.token_leaf, .{});
            } else {
                break;
            }
            if (self.cursor == loop_start) break;
        }
        try self.expectClosingDelimiter(
            .rbrace,
            open_brace,
            has_error,
            "expected `}` to close struct literal",
        );
    }

    /// Parses `ClosureExpr = { Attribute } ["own"] ["async"] ("||" | "|" … "|") (":" Type ("=>" Expr | Block) | Block | Expr)` (`DR-29`).
    fn parseClosureExpr(self: *Parser, is_struct_lit_allowed: bool) anyerror!NodeIndex {
        const saved_cond_header = self.is_in_cond_header;
        const saved_lhs_place = self.is_in_lhs_place;
        self.is_in_cond_header = false;
        self.is_in_lhs_place = false;
        defer {
            self.is_in_cond_header = saved_cond_header;
            self.is_in_lhs_place = saved_lhs_place;
        }

        const clos_cst = try self.startCstNode(.closure_expr);
        var has_error = false;
        if (self.peekKind() == .at) {
            try self.parseAttributes(&has_error);
        }
        if (self.peekKind() == .kw_own) {
            _ = try self.consumeLeaf(.token_leaf, .{});
        }
        if (self.peekKind() == .kw_async) {
            _ = try self.consumeLeaf(.token_leaf, .{});
        }
        const open_tok = try self.consumeLeaf(.closure_start, .{});

        var param_tokens: std.ArrayList(u32) = .empty;
        defer param_tokens.deinit(self.ast.allocator);

        if (self.token_buffer.getToken(open_tok).kind == .pipe) {
            while (self.peekKind() != .pipe and
                self.peekKind() != .rbrace and
                self.peekKind() != .rparen and
                self.peekKind() != .semi and
                self.peekKind() != .eof)
            {
                const loop_start = self.cursor;
                const param_cst = try self.startCstNode(.closure_param);
                var has_param_err = false;

                if (self.peekKind() == .kw_var or
                    self.peekKind() == .amp or
                    self.peekKind() == .kw_mut or
                    self.peekKind() == .kw_own or
                    self.isRetiredRefPatAt(0))
                {
                    _ = try self.consumePatternBindingModifier(&has_param_err);
                }
                const param_name_tok: TokenIndex = if (self.peekKind() == .underscore) blk_us: {
                    const us_tok = try self.consumeLeaf(.token_leaf, .{});
                    try param_tokens.append(self.ast.allocator, us_tok.asInt());
                    break :blk_us us_tok;
                } else blk_id: {
                    const param_tok = try self.expectIdentifierWithCasing(
                        .ident,
                        .snake_case,
                        &has_param_err,
                        "expected `snake_case` closure parameter name",
                    );
                    try param_tokens.append(self.ast.allocator, param_tok.asInt());
                    break :blk_id param_tok;
                };

                if (self.peekKind() == .colon) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    _ = try self.parseType();
                } else if (self.isUnambiguousMissingColonTypeStart(true)) {
                    has_param_err = true;
                    try self.emitMissingColonBeforeType(param_name_tok);
                    _ = try self.parseType();
                }
                if (has_param_err) has_error = true;
                self.cst.finishNode(param_cst, .{ .has_error = has_param_err });

                if (self.peekKind() == .comma) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                } else {
                    break;
                }
                if (self.cursor == loop_start) break;
            }
            _ = try self.expectToken(
                .pipe,
                &has_error,
                "expected closing `|` after closure parameters",
                "expected `|` here",
            );
        }

        var clos_ret_err = false;
        const prev_end_byte = self.prevNonCarrierTokenEndByte(self.getTokenSpan(open_tok).end_byte);
        const parsed_ret = try self.parseReturnTypeClause(
            prev_end_byte,
            true,
            .all,
            true,
            &clos_ret_err,
        );
        if (clos_ret_err) has_error = true;

        var is_block_closure = false;
        var body_node: NodeIndex = .none;

        if (parsed_ret.is_present) {
            if (parsed_ret.is_type_hole) {
                if (self.peekKind() == .lbrace) {
                    is_block_closure = true;
                    body_node = try self.parseBlock();
                } else if (self.peekKind() == .fat_arrow) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    body_node = try self.parseExpr(is_struct_lit_allowed);
                } else {
                    const hole_cst = try self.startCstNode(.invalid_parse_subtree);
                    self.cst.finishNode(hole_cst, .{ .has_error = true });
                    body_node = try self.ast.appendNodeWithCst(.{
                        .tag = .expr_hole,
                        .main_token = open_tok,
                    }, hole_cst);
                }
            } else if (self.peekKind() == .lbrace) {
                is_block_closure = true;
                body_node = try self.parseBlock();
            } else if (self.peekKind() == .fat_arrow) {
                const arrow_tok = try self.consumeLeaf(.token_leaf, .{});
                const arrow_span = self.getTokenSpan(arrow_tok);
                if (self.peekKind() == .lbrace) {
                    has_error = true;
                    is_block_closure = true;
                    var del_end = arrow_span.end_byte;
                    if (@as(usize, del_end) < self.source.len and self.source[del_end] == ' ') {
                        del_end += 1;
                    }
                    try self.emitDiagnosticWithFix(
                        .e0242_arrow_fn_with_block,
                        arrow_span,
                        "cannot combine `=>` with `{ … }` on a return-typed closure (`DR-29`); " ++
                            "write `|…|: Ret { … }` or `|…|: Ret => expr`",
                        "redundant `=>` before `{` block",
                        Span.init(self.file_id, arrow_span.start_byte, del_end),
                        "",
                        "remove `=>` before `{` block",
                    );
                    body_node = try self.parseBlock();
                } else {
                    body_node = try self.parseExpr(is_struct_lit_allowed);
                }
            } else {
                has_error = true;
                const ret_end = self.prevNonCarrierTokenEndByte(prev_end_byte);
                const next_tok = self.peekTokenIndexNth(0);
                const next_span = self.getTokenSpan(next_tok);
                const insert_text = if (next_span.start_byte == ret_end) " => " else " =>";
                try self.emitDiagnosticWithFix(
                    .e0245_malformed_closure_body_delimiter,
                    Span.init(self.file_id, ret_end, @max(ret_end, next_span.end_byte)),
                    "closure with explicit `: ReturnType` requires `=> expr` or `{ … }` block (`DR-29`)",
                    "insert `=>` before single-expression closure body",
                    Span.init(self.file_id, ret_end, ret_end),
                    insert_text,
                    "insert `=>` after closure return type",
                );
                if (isExprStart(self.peekKind(), is_struct_lit_allowed)) {
                    body_node = try self.parseExpr(is_struct_lit_allowed);
                } else {
                    const hole_cst = try self.startCstNode(.invalid_parse_subtree);
                    self.cst.finishNode(hole_cst, .{ .has_error = true });
                    body_node = try self.ast.appendNodeWithCst(.{
                        .tag = .expr_hole,
                        .main_token = open_tok,
                    }, hole_cst);
                }
            }
        } else if (self.peekKind() == .fat_arrow) {
            has_error = true;
            const arrow_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
            const arrow_span = self.getTokenSpan(arrow_tok);
            var del_end = arrow_span.end_byte;
            if (@as(usize, del_end) < self.source.len and self.source[del_end] == ' ') {
                del_end += 1;
            }
            try self.emitDiagnosticWithFix(
                .e0245_malformed_closure_body_delimiter,
                arrow_span,
                "redundant `=>` on closure without explicit `: ReturnType` (`DR-29`); write `|…| expr` directly or add `: ReturnType =>`",
                "remove redundant `=>` on unannotated closure",
                Span.init(self.file_id, arrow_span.start_byte, del_end),
                "",
                "remove redundant `=>`",
            );
            is_block_closure = (self.peekKind() == .lbrace);
            body_node = if (is_block_closure)
                try self.parseBlock()
            else
                try self.parseExpr(is_struct_lit_allowed);
        } else {
            is_block_closure = (self.peekKind() == .lbrace);
            body_node = if (is_block_closure)
                try self.parseBlock()
            else
                try self.parseExpr(is_struct_lit_allowed);
        }

        if (is_block_closure and !has_error) {
            for (param_tokens.items) |raw_param_tok| {
                try self.checkSingleCharBinding(TokenIndex.fromInt(raw_param_tok), 2);
            }
        }

        self.cst.finishNode(clos_cst, .{ .has_error = has_error });
        var lhs_op: PackedOperand = .NONE;
        if (param_tokens.items.len > 0) {
            lhs_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(param_tokens.items));
        }
        return self.ast.appendNodeWithCst(.{
            .tag = .closure_expr,
            .main_token = open_tok,
            .lhs = lhs_op,
            .rhs = PackedOperand.initNode(body_node),
        }, clos_cst);
    }

    /// Returns `true` if `peek(0)` is a foreign chained-conditional spelling (`elif`, `elsif`, `elseif`).
    fn isInvalidElifKeyword(self: *const Parser) bool {
        if (self.peekKind() != .ident) return false;
        return FOREIGN_ELIF_KEYWORD_MAP.has(self.peekLexemeNth(0));
    }

    /// Chaining mode propagated down `else if` arms to detect mixed `=>` and `{ … }` forms (`E0238`).
    const IfChainMode = enum(u8) {
        /// Outermost `if` expression (either `=>` or `{ … }` is permitted).
        top = 0,
        /// `else if` inside an `InlineIfExpr` (`=>` required; `{ … }` emits `E0238`).
        inline_chain = 1,
        /// `else if` inside a `BlockIfExpr` (`{ … }` required; `=>` emits `E0238`).
        block_chain = 2,
    };

    /// Returns the exclusive `end_byte` of the most recently consumed non-carrier token before `self.cursor`.
    fn prevNonCarrierTokenEndByte(self: *const Parser, fallback: u32) u32 {
        var raw_idx: usize = @min(@as(usize, self.cursor), self.token_buffer.countTokens());
        while (raw_idx > 0) {
            raw_idx -= 1;
            const tok_id = TokenIndex.fromInt(@intCast(raw_idx));
            if (!isCarrierToken(self.token_buffer.getToken(tok_id))) {
                return self.getTokenSpan(tok_id).end_byte;
            }
        }
        return fallback;
    }

    /// Returns `true` if `[cst_start .. cst_end)` contains an `.if_expr` CST node outside `(…)`, `[…]`, or `{…}`.
    fn hasUnparenthesizedNestedIfInCstRange(
        self: *const Parser,
        cst_start: usize,
        cst_end: usize,
    ) bool {
        const clamped_end = @min(cst_end, self.cst.countNodes());
        var delim_depth: u32 = 0;
        var idx: usize = cst_start;
        while (idx < clamped_end) : (idx += 1) {
            const cst_node = self.cst.getNode(CstNodeIndex.fromInt(@intCast(idx)));
            if (cst_node.kind == .if_expr and delim_depth == 0) {
                return true;
            }
            if (cst_node.subtree_size <= 1 and
                !cst_node.flags.is_missing_or_injected and
                !cst_node.token.isNone() and
                cst_node.token.asInt() < self.token_buffer.countTokens())
            {
                switch (self.token_buffer.getToken(cst_node.token).kind) {
                    .lparen, .lbracket, .lbrace => delim_depth += 1,
                    .rparen, .rbracket, .rbrace => delim_depth -|= 1,
                    else => {},
                }
            }
        }
        return false;
    }

    /// Emits `E0201` when a nested `.if_expr` appears inside an `=> <then_expr>` arm (`ADR-24D`).
    fn emitNestedIfInInlineBranchError(
        self: *Parser,
        arrow_start: u32,
        then_start: u32,
        then_end: u32,
        opt_else_expr_span: ?Span,
        can_emit_fix: bool,
    ) !void {
        const sink = self.diagnostic_sink orelse return;
        const err_span = Span.init(self.file_id, then_start, @max(then_end, then_start + 1));
        const arena_alloc = sink.arena.asAllocator();
        const labels = try arena_alloc.alloc(LabeledSpan, 1);
        labels[0] = .{
            .span = err_span,
            .label = "nested `if` cannot appear directly inside `=>`; wrap the outer `if` in `{ … }` blocks",
            .style = .primary,
        };
        const msg_text = "nested `if` is not allowed inside `=>` branch; use `{ … }` blocks on the outer `if`";

        if (can_emit_fix) {
            if (self.interner) |str_interner| {
                if (opt_else_expr_span) |else_span| {
                    if (then_start <= then_end and
                        @as(usize, then_end) <= self.source.len and
                        else_span.start_byte <= else_span.end_byte and
                        @as(usize, else_span.end_byte) <= self.source.len and
                        then_end <= else_span.start_byte and
                        !hasCommentMarkerInSlice(self.source, arrow_start, else_span.end_byte))
                    {
                        var then_buf: std.ArrayListUnmanaged(u8) = .empty;
                        try then_buf.appendSlice(arena_alloc, "{ ");
                        try then_buf.appendSlice(
                            arena_alloc,
                            self.source[@intCast(then_start)..@intCast(then_end)],
                        );
                        try then_buf.appendSlice(arena_alloc, " }");

                        var else_buf: std.ArrayListUnmanaged(u8) = .empty;
                        try else_buf.appendSlice(arena_alloc, "{ ");
                        try else_buf.appendSlice(
                            arena_alloc,
                            self.source[@intCast(else_span.start_byte)..@intCast(else_span.end_byte)],
                        );
                        try else_buf.appendSlice(arena_alloc, " }");

                        const edits = try arena_alloc.alloc(TextEdit, 2);
                        edits[0] = .{
                            .file_id = self.file_id,
                            .start_byte = arrow_start,
                            .end_byte = then_end,
                            .replacement_id = try str_interner.intern(then_buf.items),
                        };
                        edits[1] = .{
                            .file_id = self.file_id,
                            .start_byte = else_span.start_byte,
                            .end_byte = else_span.end_byte,
                            .replacement_id = try str_interner.intern(else_buf.items),
                        };
                        const fixes = try arena_alloc.alloc(SuggestedFix, 1);
                        fixes[0] = .{
                            .message = "rewrite outer `if` using `{ … } else { … }` blocks",
                            .applicability = .machine_applicable,
                            .priority = .syntax_canonicalization,
                            .edits = edits,
                        };
                        try sink.emit(.{
                            .code = .e0201_unexpected_token,
                            .severity = .err,
                            .primary_span = err_span,
                            .message = msg_text,
                            .labels = labels,
                            .suggestions = fixes,
                        });
                        return;
                    }
                }
            }
        }

        try sink.emit(.{
            .code = .e0201_unexpected_token,
            .severity = .err,
            .primary_span = err_span,
            .message = msg_text,
            .labels = labels,
        });
    }

    /// Returns `true` if `peek(0)` is `elif`/`elsif`/`elseif` followed by a condition header and `{` or `=>` (`E0233`).
    fn isRecoveredElifBranchStart(self: *const Parser) bool {
        if (!self.isInvalidElifKeyword()) return false;
        const next_kind = self.peekKindNth(1);
        if (next_kind == .kw_let) return true;
        if (!isExprStart(next_kind, false)) return false;

        var depth: u32 = 0;
        var step: usize = 1;
        while (step <= 64) : (step += 1) {
            const kind = self.peekKindNth(step);
            if (kind == .eof) return false;
            if (depth == 0) {
                if (kind == .lbrace or kind == .fat_arrow) return step > 1;
                if (kind == .semi or kind == .rbrace or kind == .comma or isAssignOp(kind)) return false;
            }
            switch (kind) {
                .lparen, .lbracket => depth += 1,
                .rparen, .rbracket => {
                    if (depth == 0) return false;
                    depth -= 1;
                },
                else => {},
            }
        }
        return false;
    }

    /// Parses the `=> … else …` (`InlineIfExpr`) or `{ … } [else …]` (`BlockIfExpr`) arms after `if <cond>`.
    fn parseIfBranchesAfterCond(
        self: *Parser,
        intro_tok: TokenIndex,
        is_struct_lit_allowed: bool,
        chain_mode: IfChainMode,
        has_error: *bool,
    ) anyerror!PackedOperand {
        if (self.peekKind() == .fat_arrow) {
            const arrow_tok = try self.consumeLeaf(.token_leaf, .{});
            const arrow_span = self.getTokenSpan(arrow_tok);

            // `if cond => { … }`: emit `E0238` deleting `=>` and recover as `BlockIfExpr`:
            if (self.peekKind() == .lbrace) {
                has_error.* = true;
                var del_end = arrow_span.end_byte;
                if (@as(usize, del_end) < self.source.len and self.source[del_end] == ' ') {
                    del_end += 1;
                }
                try self.emitDiagnosticWithFix(
                    .e0238_mixed_if_arrow_and_block,
                    arrow_span,
                    "cannot combine `=>` with a `{ … }` block in `if` (`ADR-24D`); use `if cond { … }` for blocks",
                    "remove `=>` before `{`",
                    Span.init(self.file_id, arrow_span.start_byte, del_end),
                    "",
                    "delete `=>` before `{`",
                );
            } else {
                if (chain_mode == .block_chain) {
                    has_error.* = true;
                    try self.emitDiagnosticWithFix(
                        .e0238_mixed_if_arrow_and_block,
                        arrow_span,
                        "cannot mix `{ … }` block `if` and `=>` inline `if` in the same `else if` chain (`ADR-24D`)",
                        "mixed `=>` arm inside block `if` chain",
                        arrow_span,
                        null,
                        "",
                    );
                }

                const then_first_tok = self.peekTokenIndexNth(0);
                const then_start_byte = self.getTokenSpan(then_first_tok).start_byte;
                const then_cst_start: usize = self.cst.countNodes();
                const saved_cond_header = self.is_in_cond_header;
                self.is_in_cond_header = false;
                const then_expr = blk_then: {
                    defer self.is_in_cond_header = saved_cond_header;
                    break :blk_then try self.parseExpr(true);
                };
                const then_cst_end: usize = self.cst.countNodes();
                const then_end_byte = self.prevNonCarrierTokenEndByte(then_start_byte);
                const is_nested_then_if = self.hasUnparenthesizedNestedIfInCstRange(then_cst_start, then_cst_end);

                if (self.peekKind() == .kw_else) {
                    const else_cst = try self.startCstNode(.else_branch);
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    const else_first_tok = self.peekTokenIndexNth(0);
                    const else_start_byte = self.getTokenSpan(else_first_tok).start_byte;
                    var is_else_block_mixed = false;

                    const else_expr: NodeIndex = if (self.peekKind() == .kw_if)
                        try self.parseIfExpr(is_struct_lit_allowed, .inline_chain)
                    else if (self.isRecoveredElifBranchStart()) blk_inline_elif: {
                        has_error.* = true;
                        break :blk_inline_elif try self.parseRecoveredElifExpr(is_struct_lit_allowed, .inline_chain);
                    } else if (self.peekKind() == .lbrace) blk_mixed_else: {
                        has_error.* = true;
                        is_else_block_mixed = true;
                        var opt_block_then: ?[]const u8 = null;
                        if (!is_nested_then_if and
                            self.diagnostic_sink != null and
                            then_start_byte <= then_end_byte and
                            @as(usize, then_end_byte) <= self.source.len and
                            !hasCommentMarkerInSlice(self.source, arrow_span.start_byte, then_end_byte))
                        {
                            const arena_alloc = self.diagnostic_sink.?.arena.asAllocator();
                            var wrap_buf: std.ArrayListUnmanaged(u8) = .empty;
                            try wrap_buf.appendSlice(arena_alloc, "{ ");
                            try wrap_buf.appendSlice(
                                arena_alloc,
                                self.source[@intCast(then_start_byte)..@intCast(then_end_byte)],
                            );
                            try wrap_buf.appendSlice(arena_alloc, " }");
                            opt_block_then = wrap_buf.items;
                        }
                        try self.emitDiagnosticWithFix(
                            .e0238_mixed_if_arrow_and_block,
                            Span.init(self.file_id, arrow_span.start_byte, self.getTokenSpan(else_first_tok).end_byte),
                            "cannot mix `=>` and `else { … }` in `if` (`ADR-24D`); use `if cond => a else b` or `if cond { … } else { … }`",
                            "mixed `=>` branch with `{ … }` `else` block",
                            Span.init(self.file_id, arrow_span.start_byte, then_end_byte),
                            opt_block_then,
                            "replace `=>` branch with `{ … }` block",
                        );
                        break :blk_mixed_else try self.parseBlock();
                    } else blk_inline_else: {
                        const saved_else_hdr = self.is_in_cond_header;
                        self.is_in_cond_header = false;
                        defer self.is_in_cond_header = saved_else_hdr;
                        break :blk_inline_else try self.parseExpr(is_struct_lit_allowed);
                    };
                    const else_end_byte = self.prevNonCarrierTokenEndByte(else_start_byte);
                    self.cst.finishNode(else_cst, .{ .has_error = has_error.* });

                    if (is_nested_then_if) {
                        has_error.* = true;
                        try self.emitNestedIfInInlineBranchError(
                            arrow_span.start_byte,
                            then_start_byte,
                            then_end_byte,
                            Span.init(self.file_id, else_start_byte, else_end_byte),
                            !is_else_block_mixed,
                        );
                    }

                    const branches = [_]u32{ then_expr.asInt(), else_expr.asInt() };
                    const extra_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(&branches));
                    self.has_last_expr_block_body = is_else_block_mixed;
                    return extra_op;
                }

                // Missing `else` on `InlineIfExpr` (`E0237`, or `elif` recovery):
                has_error.* = true;
                if (is_nested_then_if) {
                    try self.emitNestedIfInInlineBranchError(
                        arrow_span.start_byte,
                        then_start_byte,
                        then_end_byte,
                        null,
                        false,
                    );
                }
                if (self.isRecoveredElifBranchStart()) {
                    const else_cst = try self.startCstNode(.else_branch);
                    const else_expr = try self.parseRecoveredElifExpr(is_struct_lit_allowed, .inline_chain);
                    self.cst.finishNode(else_cst, .{ .has_error = true });
                    const branches = [_]u32{ then_expr.asInt(), else_expr.asInt() };
                    self.has_last_expr_block_body = false;
                    return PackedOperand.initExtra(try self.ast.appendExtraSlice(&branches));
                }

                const if_start_byte = self.getTokenSpan(intro_tok).start_byte;
                try self.emitDiagnosticWithFix(
                    .e0237_inline_if_missing_else,
                    Span.init(self.file_id, if_start_byte, @max(then_end_byte, arrow_span.end_byte)),
                    "inline `if cond => expr` requires an `else expr` branch (`ADR-24D`); use `if cond { … }` for statements without `else`",
                    "missing `else <expr>` branch after `=>`",
                    Span.init(self.file_id, arrow_span.start_byte, arrow_span.end_byte),
                    null,
                    "",
                );

                const hole_tok = self.peekTokenIndexNth(0);
                const hole_cst = try self.startCstNode(.invalid_parse_subtree);
                self.cst.finishNode(hole_cst, .{ .has_error = true });
                const missing_else_hole = try self.ast.appendNodeWithCst(.{
                    .tag = .expr_hole,
                    .main_token = hole_tok,
                }, hole_cst);
                const branches = [_]u32{ then_expr.asInt(), missing_else_hole.asInt() };
                self.has_last_expr_block_body = false;
                return PackedOperand.initExtra(try self.ast.appendExtraSlice(&branches));
            }
        } else if (chain_mode == .inline_chain and self.peekKind() == .lbrace) {
            has_error.* = true;
            const brace_span = self.getTokenSpan(self.peekTokenIndexNth(0));
            try self.emitDiagnosticWithFix(
                .e0238_mixed_if_arrow_and_block,
                brace_span,
                "cannot mix `=>` inline `if` and `{ … }` block `if` in the same `else if` chain (`ADR-24D`)",
                "mixed `{ … }` block inside `=>` inline `if` chain",
                brace_span,
                null,
                "",
            );
        }

        // `BlockIfExpr`: `if cond { … } [else (BlockIfExpr | Block)]`:
        const then_block = try self.parseBlock();
        var rhs_op = PackedOperand.initNode(then_block);

        if (self.peekKind() == .kw_else) {
            const else_cst = try self.startCstNode(.else_branch);
            _ = try self.consumeLeaf(.token_leaf, .{});
            const else_node: NodeIndex = if (self.peekKind() == .kw_if)
                try self.parseIfExpr(is_struct_lit_allowed, .block_chain)
            else if (self.isRecoveredElifBranchStart()) blk_else_elif: {
                has_error.* = true;
                break :blk_else_elif try self.parseRecoveredElifExpr(is_struct_lit_allowed, .block_chain);
            } else if (self.peekKind() == .fat_arrow) blk_else_arrow: {
                has_error.* = true;
                const else_arrow_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                const else_arrow_span = self.getTokenSpan(else_arrow_tok);
                if (self.peekKind() == .lbrace) {
                    var del_end = else_arrow_span.end_byte;
                    if (@as(usize, del_end) < self.source.len and self.source[del_end] == ' ') {
                        del_end += 1;
                    }
                    try self.emitDiagnosticWithFix(
                        .e0238_mixed_if_arrow_and_block,
                        else_arrow_span,
                        "cannot combine `else` with `=> { … }` (`ADR-24D`); write `else { … }`",
                        "remove `=>` after `else`",
                        Span.init(self.file_id, else_arrow_span.start_byte, del_end),
                        "",
                        "delete `=>` after `else`",
                    );
                    break :blk_else_arrow try self.parseBlock();
                }
                const else_expr_first = self.peekTokenIndexNth(0);
                const else_expr_start = self.getTokenSpan(else_expr_first).start_byte;
                const saved_else_hdr = self.is_in_cond_header;
                self.is_in_cond_header = false;
                const parsed_else = blk_pe: {
                    defer self.is_in_cond_header = saved_else_hdr;
                    break :blk_pe try self.parseExpr(is_struct_lit_allowed);
                };
                const else_expr_end = self.prevNonCarrierTokenEndByte(else_expr_start);
                var opt_wrapped_else: ?[]const u8 = null;
                if (self.diagnostic_sink != null and
                    else_expr_start <= else_expr_end and
                    @as(usize, else_expr_end) <= self.source.len and
                    !hasCommentMarkerInSlice(self.source, else_arrow_span.start_byte, else_expr_end))
                {
                    const arena_alloc = self.diagnostic_sink.?.arena.asAllocator();
                    var wrap_buf: std.ArrayListUnmanaged(u8) = .empty;
                    try wrap_buf.appendSlice(arena_alloc, "{ ");
                    try wrap_buf.appendSlice(
                        arena_alloc,
                        self.source[@intCast(else_expr_start)..@intCast(else_expr_end)],
                    );
                    try wrap_buf.appendSlice(arena_alloc, " }");
                    opt_wrapped_else = wrap_buf.items;
                }
                const err_span = Span.init(self.file_id, else_arrow_span.start_byte, @max(else_expr_end, else_arrow_span.end_byte));
                try self.emitDiagnosticWithFix(
                    .e0238_mixed_if_arrow_and_block,
                    err_span,
                    "cannot mix `{ … }` `if` block with `else => expr` (`ADR-24D`); use `else { … }` or `if cond => a else b`",
                    "mixed `else =>` after `{ … }` block",
                    err_span,
                    opt_wrapped_else,
                    "replace `=> expr` with `{ expr }`",
                );
                break :blk_else_arrow parsed_else;
            } else try self.parseBlock();
            self.cst.finishNode(else_cst, .{ .has_error = has_error.* });

            const branches = [_]u32{ then_block.asInt(), else_node.asInt() };
            rhs_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(&branches));
        } else if (self.isRecoveredElifBranchStart()) {
            has_error.* = true;
            const else_cst = try self.startCstNode(.else_branch);
            const else_node = try self.parseRecoveredElifExpr(is_struct_lit_allowed, .block_chain);
            self.cst.finishNode(else_cst, .{ .has_error = true });

            const branches = [_]u32{ then_block.asInt(), else_node.asInt() };
            rhs_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(&branches));
        }

        self.has_last_expr_block_body = true;
        return rhs_op;
    }

    /// Emits `E0233` (`-> "else if"`) on `elif` / `elsif` / `elseif` and parses the chained `IfExpr` cleanly.
    fn parseRecoveredElifExpr(
        self: *Parser,
        is_struct_lit_allowed: bool,
        chain_mode: IfChainMode,
    ) anyerror!NodeIndex {
        const if_cst = try self.startCstNode(.if_expr);
        self.pushState(.if_after_cond, if_cst) catch |err| switch (err) {
            error.ParseDepthExceeded => {
                return self.recoverDepthOverflow(if_cst, EXPR_SYNC_STOP_SET, .expr_hole);
            },
            else => return err,
        };
        defer self.popStates(1);

        const saved_lhs_place = self.is_in_lhs_place;
        self.is_in_lhs_place = false;
        defer self.is_in_lhs_place = saved_lhs_place;

        const elif_tok = try self.consumeLeaf(.if_introducer, .{ .has_error = true });
        const elif_span = self.getTokenSpan(elif_tok);
        const elif_lex = self.getTokenLexeme(elif_tok);
        if (self.diagnostic_sink) |sink| {
            const msg = try std.fmt.allocPrint(
                sink.arena.asAllocator(),
                "`{s}` is not a valid CoreX keyword (`ADR-23C`); write `else if` instead",
                .{elif_lex},
            );
            try self.emitDiagnosticWithFix(
                .e0233_invalid_elif_keyword,
                elif_span,
                msg,
                "invalid keyword; replace with `else if`",
                elif_span,
                "else if",
                "replace with `else if`",
            );
        }

        const cond_cst = try self.startCstNode(.if_cond);
        var has_cond_err = false;
        const cond_node: NodeIndex = if (self.peekKind() == .kw_let)
            try self.parseRetiredIfWhileLet(cond_cst, "if", &has_cond_err)
        else blk_cond: {
            const saved_cond_header = self.is_in_cond_header;
            self.is_in_cond_header = true;
            defer self.is_in_cond_header = saved_cond_header;
            break :blk_cond try self.parseExpr(false);
        };
        self.cst.finishNode(cond_cst, .{ .has_error = has_cond_err });

        var branch_err = true;
        const rhs_op = try self.parseIfBranchesAfterCond(
            elif_tok,
            is_struct_lit_allowed,
            chain_mode,
            &branch_err,
        );
        self.cst.finishNode(if_cst, .{ .has_error = true });
        return self.ast.appendNodeWithCst(.{
            .tag = .if_expr,
            .main_token = elif_tok,
            .lhs = PackedOperand.initNode(cond_node),
            .rhs = rhs_op,
        }, if_cst);
    }

    /// Parses `IfExpr = "if" CondExpr ( "=>" Expr "else" Expr | Block ["else" (BlockIfExpr | Block)] )` (`ADR-24D`).
    fn parseIfExpr(
        self: *Parser,
        is_struct_lit_allowed: bool,
        chain_mode: IfChainMode,
    ) anyerror!NodeIndex {
        const if_cst = try self.startCstNode(.if_expr);
        self.pushState(.if_after_cond, if_cst) catch |err| switch (err) {
            error.ParseDepthExceeded => {
                return self.recoverDepthOverflow(if_cst, EXPR_SYNC_STOP_SET, .expr_hole);
            },
            else => return err,
        };
        defer self.popStates(1);

        const saved_lhs_place = self.is_in_lhs_place;
        self.is_in_lhs_place = false;
        defer self.is_in_lhs_place = saved_lhs_place;

        var has_error = false;
        const if_tok = try self.consumeLeaf(.if_introducer, .{});

        const cond_cst = try self.startCstNode(.if_cond);
        var cond_node: NodeIndex = .none;
        if (self.peekKind() == .kw_let) {
            cond_node = try self.parseRetiredIfWhileLet(cond_cst, "if", &has_error);
        } else {
            const saved_cond_header = self.is_in_cond_header;
            self.is_in_cond_header = true;
            cond_node = blk_cond: {
                defer self.is_in_cond_header = saved_cond_header;
                break :blk_cond try self.parseExpr(false);
            };
        }
        self.cst.finishNode(cond_cst, .{ .has_error = has_error });

        const rhs_op = try self.parseIfBranchesAfterCond(
            if_tok,
            is_struct_lit_allowed,
            chain_mode,
            &has_error,
        );
        self.cst.finishNode(if_cst, .{ .has_error = has_error });
        return self.ast.appendNodeWithCst(.{
            .tag = .if_expr,
            .main_token = if_tok,
            .lhs = PackedOperand.initNode(cond_node),
            .rhs = rhs_op,
        }, if_cst);
    }

    /// Parses `MatchExpr = ["^" IDENT] "match" ExprNoStruct "{" { MatchArm } "}" ;` (`SE-23`, `DR-32`).
    fn parseMatchExpr(self: *Parser, opt_existing_cst: ?CstNodeIndex) anyerror!NodeIndex {
        const match_cst = opt_existing_cst orelse try self.startCstNode(.match_expr);
        self.pushState(.match_arms_loop, match_cst) catch |err| switch (err) {
            error.ParseDepthExceeded => {
                return self.recoverDepthOverflow(match_cst, EXPR_SYNC_STOP_SET, .expr_hole);
            },
            else => return err,
        };
        defer self.popStates(1);

        const saved_lhs_place = self.is_in_lhs_place;
        self.is_in_lhs_place = false;
        defer self.is_in_lhs_place = saved_lhs_place;

        var has_error = false;
        const match_tok = try self.consumeLeaf(.match_introducer, .{});
        const scrutinee = try self.parseExpr(false);

        var arm_entries: std.ArrayList(u32) = .empty;
        defer arm_entries.deinit(self.ast.allocator);

        if (self.peekKind() == .lbrace) {
            const open_brace = try self.consumeLeaf(.token_leaf, .{});
            while (self.peekKind() != .rbrace and self.peekKind() != .eof) {
                const loop_start = self.cursor;
                const arm_cst = try self.startCstNode(.match_arm);
                var has_arm_err = false;
                if (self.peekKind() == .at) {
                    try self.parseAttributes(&has_arm_err);
                }
                const saved_allow_arm = self.is_allowing_non_canonical_case;
                if (self.hasAllowNonCanonicalCaseAttr(arm_cst)) {
                    self.is_allowing_non_canonical_case = true;
                }
                defer self.is_allowing_non_canonical_case = saved_allow_arm;

                const pat_node = try self.parsePattern(false);
                if (self.peekKind() == .kw_where) {
                    const guard_cst = try self.startCstNode(.match_guard);
                    _ = try self.consumeLeaf(.token_leaf, .{});
                    const saved_cond = self.is_in_cond_header;
                    self.is_in_cond_header = true;
                    _ = blk_guard: {
                        defer self.is_in_cond_header = saved_cond;
                        break :blk_guard try self.parseExpr(false);
                    };
                    self.cst.finishNode(guard_cst, .{});
                } else if (self.peekKind() == .kw_if) {
                    has_arm_err = true;
                    has_error = true;
                    const guard_cst = try self.startCstNode(.match_guard);
                    const if_tok = try self.consumeLeaf(.token_leaf, .{ .has_error = true });
                    const if_span = self.getTokenSpan(if_tok);
                    try self.emitDiagnosticWithFix(
                        .e0262_retired_if_match_guard,
                        if_span,
                        "`if` match arm guards have been retired (`DR-32`); write `where` instead",
                        "retired `if` match guard; write `where`",
                        if_span,
                        "where",
                        "replace `if` with `where`",
                    );
                    const saved_cond = self.is_in_cond_header;
                    self.is_in_cond_header = true;
                    _ = blk_if_guard: {
                        defer self.is_in_cond_header = saved_cond;
                        break :blk_if_guard try self.parseExpr(false);
                    };
                    self.cst.finishNode(guard_cst, .{ .has_error = true });
                }

                if (self.peekKind() == .fat_arrow) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                } else {
                    has_arm_err = true;
                    has_error = true;
                    try self.emitUnexpectedToken(
                        self.peekTokenIndexNth(0),
                        "expected `=>` after `match` arm pattern",
                        "expected `=>` here",
                    );
                    try self.skipToRecoveryAnchor(
                        MATCH_ARM_CONSUME_SET,
                        MATCH_ARM_STOP_SET,
                        false,
                    );
                    if (self.peekKind() == .fat_arrow) {
                        _ = try self.consumeLeaf(.token_leaf, .{});
                    }
                }

                const body_node = if (self.peekKind() == .lbrace)
                    try self.parseBlock()
                else
                    try self.parseExpr(true);

                try arm_entries.append(self.ast.allocator, pat_node.asInt());
                try arm_entries.append(self.ast.allocator, body_node.asInt());

                if (self.peekKind() == .comma) {
                    _ = try self.consumeLeaf(.token_leaf, .{});
                }
                if (has_arm_err) has_error = true;
                self.cst.finishNode(arm_cst, .{ .has_error = has_arm_err });

                if (self.cursor == loop_start) {
                    _ = try self.consumeLeaf(.invalid_parse_leaf, .{ .has_error = true });
                }
            }
            try self.expectClosingDelimiter(
                .rbrace,
                open_brace,
                &has_error,
                "expected `}` to close `match` expression",
            );
        } else {
            has_error = true;
            try self.emitUnexpectedToken(
                self.peekTokenIndexNth(0),
                "expected `{` to open `match` arms",
                "expected `{` here",
            );
        }

        self.cst.finishNode(match_cst, .{ .has_error = has_error });
        self.has_last_expr_block_body = true;

        var rhs_op: PackedOperand = .NONE;
        if (arm_entries.items.len > 0) {
            rhs_op = PackedOperand.initExtra(try self.ast.appendExtraSlice(arm_entries.items));
        }
        return self.ast.appendNodeWithCst(.{
            .tag = .match_expr,
            .main_token = match_tok,
            .lhs = PackedOperand.initNode(scrutinee),
            .rhs = rhs_op,
        }, match_cst);
    }
};

// ------------------ Standalone Entry Points -------------------

/// Parses an already-tokenized `token_buffer` into `cst_arena` and `ast_arena`, returning `NodeIndex.root`.
pub fn parseTokens(
    source: []const u8,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *LosslessCstArena,
    ast_arena: *AstArena,
    diagnostic_sink: ?*DiagnosticSink,
    interner: ?*StringInterner,
) !NodeIndex {
    return parseTokensWithOptions(
        source,
        file_id,
        token_buffer,
        cst_arena,
        ast_arena,
        diagnostic_sink,
        interner,
        .{},
    );
}

/// Parses an already-tokenized `token_buffer` with explicit `ParserOptions`.
pub fn parseTokensWithOptions(
    source: []const u8,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *LosslessCstArena,
    ast_arena: *AstArena,
    diagnostic_sink: ?*DiagnosticSink,
    interner: ?*StringInterner,
    options: ParserOptions,
) !NodeIndex {
    var parser_instance = Parser.initWithOptions(
        source,
        file_id,
        token_buffer,
        cst_arena,
        ast_arena,
        diagnostic_sink,
        interner,
        options,
    );
    return parser_instance.parse();
}

/// Tokenizes `source` into `token_buffer` and parses into `cst_arena` and `ast_arena`.
pub fn parseSource(
    source: []const u8,
    file_id: FileId,
    token_buffer: *TokenBuffer,
    cst_arena: *LosslessCstArena,
    ast_arena: *AstArena,
    diagnostic_sink: ?*DiagnosticSink,
    interner: ?*StringInterner,
) !NodeIndex {
    return parseSourceWithOptions(
        source,
        file_id,
        token_buffer,
        cst_arena,
        ast_arena,
        diagnostic_sink,
        interner,
        .{},
    );
}

/// Skips whitespace, line comments (`//`, `/#`, `/|`), and nested `/* … */` block comments up to `limit`.
fn skipCfgScannerTrivia(source: []const u8, start_pos: usize, limit: usize) usize {
    var pos = start_pos;
    while (pos < limit) {
        const cur = source[pos];
        if (cur == ' ' or cur == '\t' or cur == '\r' or cur == '\n') {
            pos += 1;
        } else if (cur == '/' and pos + 1 < limit and
            (source[pos + 1] == '/' or source[pos + 1] == '#' or source[pos + 1] == '|'))
        {
            pos += 2;
            while (pos < limit and source[pos] != '\n' and source[pos] != '\r') : (pos += 1) {}
        } else if (cur == '/' and pos + 1 < limit and source[pos + 1] == '*') {
            var dummy_nl = false;
            pos = Parser.skipNestedBlockCommentInSource(source, pos, limit, &dummy_nl);
        } else {
            break;
        }
    }
    return pos;
}

/// Returns `true` if `source[start_pos..limit]` starts with at least `hash_count` `'#'` bytes.
fn hasCfgScannerHashesAt(source: []const u8, start_pos: usize, limit: usize, hash_count: usize) bool {
    if (start_pos + hash_count > limit) return false;
    var idx: usize = 0;
    while (idx < hash_count) : (idx += 1) {
        if (source[start_pos + idx] != '#') return false;
    }
    return true;
}

/// Skips a raw/guarded/format string (`r#"…"#`, `br#"…"#`, `f#"…"#`, `"…"`, `'…'`) inside `findFileTopCfgDirectiveEndByte`.
fn skipCfgScannerQuotedOrRawString(
    source: []const u8,
    after_prefix_pos: usize,
    limit: usize,
    quote_byte: u8,
    allow_escapes: bool,
) usize {
    var pos = after_prefix_pos;
    var hash_count: usize = 0;
    if (quote_byte == '"') {
        while (pos < limit and source[pos] == '#') : (pos += 1) {
            hash_count += 1;
        }
    }
    if (pos >= limit or source[pos] != quote_byte) return pos;
    const is_triple = quote_byte == '"' and
        pos + 2 < limit and
        source[pos + 1] == '"' and
        source[pos + 2] == '"' and
        (pos + 3 >= limit or source[pos + 3] != '"' or hash_count > 0);
    pos += if (is_triple) @as(usize, 3) else 1;

    while (pos < limit) {
        const cur = source[pos];
        if (cur == quote_byte) {
            if (is_triple) {
                if (pos + 2 < limit and
                    source[pos + 1] == '"' and
                    source[pos + 2] == '"' and
                    hasCfgScannerHashesAt(source, pos + 3, limit, hash_count))
                {
                    return pos + 3 + hash_count;
                }
                pos += 1;
                continue;
            }
            if (hasCfgScannerHashesAt(source, pos + 1, limit, hash_count)) {
                return pos + 1 + hash_count;
            }
        }
        if (allow_escapes and cur == '\\') {
            pos = @min(pos + 2, limit);
            continue;
        }
        pos += 1;
    }
    return limit;
}

/// Scans leading trivia in `source` for a file-top `@cfg(expr);` directive, returning the byte offset right after `;`.
fn findFileTopCfgDirectiveEndByte(source: []const u8) ?usize {
    var pos: usize = 0;
    if (source.len >= 3 and source[0] == 0xEF and source[1] == 0xBB and source[2] == 0xBF) {
        pos = 3;
    }
    if (pos + 1 < source.len and source[pos] == '#' and source[pos + 1] == '!') {
        pos += 2;
        while (pos < source.len and source[pos] != '\n' and source[pos] != '\r') : (pos += 1) {}
        if (pos < source.len and source[pos] == '\r') pos += 1;
        if (pos < source.len and source[pos] == '\n') pos += 1;
    }
    if (lexer.matchScriptFrontmatterEnd(source, pos)) |fm_end| {
        pos = fm_end;
        if (pos < source.len and source[pos] == '\r') pos += 1;
        if (pos < source.len and source[pos] == '\n') pos += 1;
    }

    pos = skipCfgScannerTrivia(source, pos, source.len);
    if (pos >= source.len or source[pos] != '@') return null;
    pos = skipCfgScannerTrivia(source, pos + 1, source.len);
    if (pos + 3 > source.len or !std.mem.eql(u8, source[pos .. pos + 3], "cfg")) return null;
    pos += 3;
    if (pos < source.len and isAsciiIdentContinue(source[pos])) return null;
    pos = skipCfgScannerTrivia(source, pos, source.len);
    if (pos >= source.len or source[pos] != '(') return null;
    pos += 1;

    var paren_depth: u32 = 1;
    const scan_limit = @min(source.len, pos + 4096);
    while (pos < scan_limit and paren_depth > 0) {
        const cur = source[pos];
        if (cur == '/' and pos + 1 < scan_limit) {
            const next_byte = source[pos + 1];
            if (next_byte == '/' or next_byte == '#' or next_byte == '|') {
                pos += 2;
                while (pos < scan_limit and source[pos] != '\n' and source[pos] != '\r') : (pos += 1) {}
                continue;
            }
            if (next_byte == '*') {
                var dummy_nl = false;
                pos = Parser.skipNestedBlockCommentInSource(source, pos, scan_limit, &dummy_nl);
                continue;
            }
        }
        if ((cur == 'r' or cur == 'f') and
            (pos == 0 or !isAsciiIdentContinue(source[pos - 1])) and
            pos + 1 < scan_limit and
            (source[pos + 1] == '"' or source[pos + 1] == '#'))
        {
            pos = skipCfgScannerQuotedOrRawString(source, pos + 1, scan_limit, '"', cur == 'f');
            continue;
        }
        if (cur == 'b' and
            (pos == 0 or !isAsciiIdentContinue(source[pos - 1])) and
            pos + 1 < scan_limit)
        {
            if (source[pos + 1] == 'r' and pos + 2 < scan_limit and
                (source[pos + 2] == '"' or source[pos + 2] == '#'))
            {
                pos = skipCfgScannerQuotedOrRawString(source, pos + 2, scan_limit, '"', false);
                continue;
            }
            if (source[pos + 1] == '"' or source[pos + 1] == '\'') {
                pos = skipCfgScannerQuotedOrRawString(source, pos + 1, scan_limit, source[pos + 1], true);
                continue;
            }
        }
        if (cur == '"' or cur == '\'') {
            pos = skipCfgScannerQuotedOrRawString(source, pos, scan_limit, cur, true);
            continue;
        }
        if (cur == '(') {
            paren_depth += 1;
        } else if (cur == ')') {
            paren_depth -= 1;
        }
        pos += 1;
    }
    if (paren_depth != 0) return null;
    pos = skipCfgScannerTrivia(source, pos, scan_limit);
    if (pos < scan_limit and source[pos] == ';') return pos + 1;
    return null;
}

/// Tokenizes and parses `source` with explicit `ParserOptions` (`CompilerDb` `RawLintCandidate` routing).
pub fn parseSourceWithOptions(
    source: []const u8,
    file_id: FileId,
    token_buffer: *TokenBuffer,
    cst_arena: *LosslessCstArena,
    ast_arena: *AstArena,
    diagnostic_sink: ?*DiagnosticSink,
    interner: ?*StringInterner,
    options: ParserOptions,
) !NodeIndex {
    token_buffer.tokens.shrinkRetainingCapacity(0);
    token_buffer.trivia.clearRetainingCapacity();
    cst_arena.nodes.shrinkRetainingCapacity(0);
    cst_arena.parse_stack.clearRetainingCapacity();
    cst_arena.has_parse_errors = false;
    ast_arena.nodes.shrinkRetainingCapacity(0);
    ast_arena.extra_data.clearRetainingCapacity();
    ast_arena.ast_to_cst.clearRetainingCapacity();

    // `DR-30` `O(1)` (`<= 11`-token) Early Cutoff for file-top `@cfg(expr);` directives:
    if (options.stop_after_file_cfg or options.file_cfg_eval_fn != null) {
        if (findFileTopCfgDirectiveEndByte(source)) |cfg_end_byte| {
            const prefix_src = source[0..cfg_end_byte];
            const saved_raw_len: usize = if (options.raw_lint_candidates_out) |raw_out| raw_out.items.len else 0;
            const saved_diag_len: usize = if (diagnostic_sink) |ds| ds.diagnostics.items.len else 0;
            const saved_err_count: u32 = if (diagnostic_sink) |ds| ds.error_count else 0;
            const saved_warn_count: u32 = if (diagnostic_sink) |ds| ds.warning_count else 0;
            const saved_limit: bool = if (diagnostic_sink) |ds| ds.has_reached_limit else false;
            try lexer.tokenizeWithOptions(
                prefix_src,
                file_id,
                token_buffer,
                diagnostic_sink,
                interner,
                .{
                    .is_casing_warning_enabled = options.is_casing_warning_enabled and !options.is_c_import_virtual,
                    .is_escape_warning_enabled = !options.is_c_import_virtual,
                    .lint_settings = options.lint_settings,
                    .raw_lint_candidates_out = options.raw_lint_candidates_out,
                },
            );
            var prefix_opts = options;
            prefix_opts.stop_after_file_cfg = true;
            const prefix_root = try parseTokensWithOptions(
                prefix_src,
                file_id,
                token_buffer,
                cst_arena,
                ast_arena,
                diagnostic_sink,
                interner,
                prefix_opts,
            );
            if (options.stop_after_file_cfg) {
                return prefix_root;
            }
            const root_node = ast_arena.getNode(prefix_root);
            if (root_node.rhs.tag == .extra and root_node.rhs.payload == 1) {
                const item0 = NodeIndex.fromInt(ast_arena.extra_data.items[root_node.lhs.payload]);
                const item0_node = ast_arena.getNode(item0);
                if (item0_node.tag == .file_cfg_decl and item0_node.lhs.tag == .node) {
                    const pred_id = NodeIndex.fromInt(item0_node.lhs.payload);
                    if (!options.file_cfg_eval_fn.?(
                        options.file_cfg_eval_ctx,
                        ast_arena,
                        token_buffer,
                        prefix_src,
                        pred_id,
                    )) {
                        return prefix_root;
                    }
                }
            }
            // Active `@cfg(expr);`: reset the 11-token prefix buffers and proceed with full parse:
            if (options.raw_lint_candidates_out) |raw_out| {
                raw_out.items.len = saved_raw_len;
            }
            if (diagnostic_sink) |ds| {
                ds.diagnostics.items.len = saved_diag_len;
                ds.error_count = saved_err_count;
                ds.warning_count = saved_warn_count;
                ds.has_reached_limit = saved_limit;
            }
            token_buffer.tokens.shrinkRetainingCapacity(0);
            token_buffer.trivia.clearRetainingCapacity();
            cst_arena.nodes.shrinkRetainingCapacity(0);
            cst_arena.parse_stack.clearRetainingCapacity();
            cst_arena.has_parse_errors = false;
            ast_arena.nodes.shrinkRetainingCapacity(0);
            ast_arena.extra_data.clearRetainingCapacity();
            ast_arena.ast_to_cst.clearRetainingCapacity();
        }
    }

    if (!options.is_c_import_virtual) {
        try lexer.tokenizeWithOptions(
            source,
            file_id,
            token_buffer,
            diagnostic_sink,
            interner,
            .{
                .is_casing_warning_enabled = options.is_casing_warning_enabled,
                .lint_settings = options.lint_settings,
                .raw_lint_candidates_out = options.raw_lint_candidates_out,
            },
        );
    } else {
        try lexer.tokenizeWithOptions(
            source,
            file_id,
            token_buffer,
            diagnostic_sink,
            interner,
            .{
                .is_casing_warning_enabled = false,
                .is_escape_warning_enabled = false,
            },
        );
    }
    return parseTokensWithOptions(
        source,
        file_id,
        token_buffer,
        cst_arena,
        ast_arena,
        diagnostic_sink,
        interner,
        options,
    );
}

/// Canonical alias for `parseSource` matching `lexFile`.
pub const parseFile = parseSource;

/// Returns `true` if `lit_slice` (`f"…"` / `f#"…"#`) contains at least one unescaped `{…}` interpolation hole.
fn hasUnescapedInterpBrace(lit_slice: []const u8) bool {
    var cursor: usize = 0;
    if (cursor < lit_slice.len and lit_slice[cursor] == 'f') cursor += 1;
    var hash_count: usize = 0;
    while (cursor < lit_slice.len and lit_slice[cursor] == '#') : (cursor += 1) {
        hash_count += 1;
    }
    if (cursor >= lit_slice.len or lit_slice[cursor] != '"') return false;
    cursor += 1;
    const end_limit = if (lit_slice.len >= 1 + hash_count) lit_slice.len - (1 + hash_count) else lit_slice.len;
    while (cursor < end_limit) {
        const cur_byte = lit_slice[cursor];
        if (cur_byte == '\\' and cursor + 1 < end_limit) {
            cursor += 2;
            continue;
        }
        if (cur_byte == '{') {
            if (cursor + 1 < end_limit and lit_slice[cursor + 1] == '{') {
                cursor += 2;
                continue;
            }
            return true;
        }
        cursor += 1;
    }
    return false;
}

/// Splices `replacement` into `candidates` over `[old_start_byte, old_end_byte)`, shifting trailing byte spans.
fn spliceRawLintCandidatesInPlace(
    alloc: std.mem.Allocator,
    candidates: *std.ArrayListUnmanaged(RawLintCandidate),
    old_start_byte: u32,
    old_end_byte: u32,
    byte_delta: i64,
    replacement: []const RawLintCandidate,
) !void {
    var updated: std.ArrayListUnmanaged(RawLintCandidate) = .empty;
    errdefer updated.deinit(alloc);
    try updated.ensureTotalCapacity(alloc, candidates.items.len + replacement.len);

    var has_inserted_replacement = false;
    for (candidates.items) |cand_item| {
        if (cand_item.end_byte <= old_start_byte) {
            updated.appendAssumeCapacity(cand_item);
            continue;
        }
        if (!has_inserted_replacement) {
            updated.appendSliceAssumeCapacity(replacement);
            has_inserted_replacement = true;
        }
        if (cand_item.start_byte >= old_end_byte) {
            var shifted = cand_item;
            shifted.start_byte = @intCast(@max(0, @as(i64, cand_item.start_byte) + byte_delta));
            shifted.end_byte = @intCast(@max(0, @as(i64, cand_item.end_byte) + byte_delta));
            if (cand_item.rule_id == .ungrouped_numeric_literal) {
                const old_int_start: u32 = @intCast(cand_item.aux_payload >> 32);
                const old_int_end: u32 = @intCast(cand_item.aux_payload & 0xFFFF_FFFF);
                const new_int_start: u32 = @intCast(@max(0, @as(i64, old_int_start) + byte_delta));
                const new_int_end: u32 = @intCast(@max(0, @as(i64, old_int_end) + byte_delta));
                shifted.aux_payload = (@as(u64, new_int_start) << 32) | new_int_end;
            } else if (cand_item.rule_id == .non_upper_hex_literal) {
                const old_m_end: u32 = @intCast(cand_item.aux_payload >> 32);
                const new_m_end: u32 = @intCast(@max(0, @as(i64, old_m_end) + byte_delta));
                shifted.aux_payload = (@as(u64, new_m_end) << 32);
            } else if (cand_item.rule_id == .unicode_trojan_control and cand_item.fix_kind == 3) {
                shifted.node_or_tok = @intCast(@max(0, @as(i64, cand_item.node_or_tok) + byte_delta));
                const old_lit_end: u32 = @intCast(cand_item.aux_payload >> 32);
                const codepoint_lo: u32 = @intCast(cand_item.aux_payload & 0xFFFF_FFFF);
                const new_lit_end: u32 = @intCast(@max(0, @as(i64, old_lit_end) + byte_delta));
                shifted.aux_payload = (@as(u64, new_lit_end) << 32) | codepoint_lo;
            }
            updated.appendAssumeCapacity(shifted);
        }
    }
    if (!has_inserted_replacement) {
        updated.appendSliceAssumeCapacity(replacement);
    }
    candidates.deinit(alloc);
    candidates.* = updated;
}

/// Incrementally re-lexes and re-parses `new_source` across `edit` in $O(K + \text{window})$ time.
pub fn reparseIncremental(
    new_source: []const u8,
    file_id: FileId,
    edit: EditRange,
    token_buffer: *TokenBuffer,
    cst_arena: *LosslessCstArena,
    ast_arena: *AstArena,
    diagnostic_sink: ?*DiagnosticSink,
    interner: ?*StringInterner,
) !IncrementalReparseStats {
    return reparseIncrementalWithOptions(
        new_source,
        file_id,
        edit,
        token_buffer,
        cst_arena,
        ast_arena,
        diagnostic_sink,
        interner,
        .{},
    );
}

/// Incrementally re-lexes and re-parses `new_source` across `edit` with explicit `ParserOptions`.
pub fn reparseIncrementalWithOptions(
    new_source: []const u8,
    file_id: FileId,
    edit: EditRange,
    token_buffer: *TokenBuffer,
    cst_arena: *LosslessCstArena,
    ast_arena: *AstArena,
    diagnostic_sink: ?*DiagnosticSink,
    interner: ?*StringInterner,
    options: ParserOptions,
) !IncrementalReparseStats {
    // [1] Verify that the prior token buffer and CST are error-free and structurally eligible:
    if (!options.stop_after_file_cfg and
        options.file_cfg_eval_fn == null and
        edit.start_byte <= edit.old_end_byte and
        edit.start_byte <= edit.new_end_byte and
        edit.new_end_byte <= new_source.len and
        hasCleanTokensAndCst(token_buffer, cst_arena))
    {
        const old_eof_tok = TokenIndex.fromInt(@intCast(token_buffer.countTokens() - 1));
        const old_eof_offset = token_buffer.getToken(old_eof_tok).byte_offset;
        const byte_delta: i64 = @as(i64, edit.new_end_byte) - @as(i64, edit.old_end_byte);

        if (@as(i64, old_eof_offset) + byte_delta == @as(i64, @intCast(new_source.len))) {
            const windows = try extractTopLevelItemWindows(
                cst_arena.allocator,
                token_buffer,
                cst_arena,
            );
            defer cst_arena.allocator.free(windows);

            const total_items: u32 = @intCast(windows.len);
            // Identify untouched prefix items `[0 .. prefix_count)` where `end_byte(m) < edit.start_byte`:
            var prefix_count: u32 = 0;
            while (prefix_count < total_items and
                windows[prefix_count].end_byte < edit.start_byte) : (prefix_count += 1)
            {}

            // Identify untouched suffix items `[suffix_start .. total_items)` where `start_byte(m) > edit.old_end_byte`:
            var suffix_start: u32 = total_items;
            while (suffix_start > prefix_count and
                windows[suffix_start - 1].start_byte > edit.old_end_byte) : (suffix_start -= 1)
            {}

            var has_potential_lexer_warn_in_reused = false;
            if (options.raw_lint_candidates_out == null and diagnostic_sink != null and
                (prefix_count > 0 or suffix_start < total_items))
            {
                const prefix_tok_limit: usize = if (prefix_count < total_items)
                    windows[prefix_count].first_token
                else
                    old_eof_tok.asInt();
                const suffix_tok_begin: usize = if (suffix_start < total_items)
                    windows[suffix_start].first_token
                else
                    old_eof_tok.asInt();
                const tok_kinds = token_buffer.tokens.items(.kind);
                const tok_offsets = token_buffer.tokens.items(.byte_offset);
                const tok_lens = token_buffer.tokens.items(.byte_len);
                var tok_idx: usize = 0;
                while (tok_idx < old_eof_tok.asInt()) : (tok_idx += 1) {
                    if (tok_idx >= prefix_tok_limit and tok_idx < suffix_tok_begin) {
                        tok_idx = suffix_tok_begin - 1;
                        continue;
                    }
                    const tok_kind = tok_kinds[tok_idx];
                    if (tok_kind == .string_lit or tok_kind == .char_lit or
                        tok_kind == .byte_lit or tok_kind == .byte_string_lit or
                        tok_kind == .fmt_string_lit)
                    {
                        const t_start: usize = @min(@as(usize, tok_offsets[tok_idx]), new_source.len);
                        const t_end: usize = @min(t_start + @as(usize, tok_lens[tok_idx]), new_source.len);
                        const t_slice = if (tok_idx < prefix_tok_limit)
                            new_source[t_start..t_end]
                        else blk_suf: {
                            const s_start: usize = @intCast(@max(0, @as(i64, tok_offsets[tok_idx]) + byte_delta));
                            const s_clamped = @min(s_start, new_source.len);
                            const s_end = @min(s_clamped + @as(usize, tok_lens[tok_idx]), new_source.len);
                            break :blk_suf new_source[s_clamped..s_end];
                        };
                        var has_high_byte = false;
                        for (t_slice) |ch| {
                            if (ch >= 0x80) {
                                has_high_byte = true;
                                break;
                            }
                        }
                        if (has_high_byte or
                            tok_kind == .fmt_string_lit or
                            std.mem.indexOfScalar(u8, t_slice, '\\') != null)
                        {
                            has_potential_lexer_warn_in_reused = true;
                            break;
                        }
                    }
                }
            }

            if (total_items > 0 and prefix_count == 0 and
                cst_arena.getNode(CstNodeIndex.fromInt(windows[0].cst_start)).kind == .file_cfg_directive)
            {
                has_potential_lexer_warn_in_reused = true;
            }

            if (!has_potential_lexer_warn_in_reused and (prefix_count > 0 or suffix_start < total_items)) {
                const reparse_start_byte: u32 = if (prefix_count < total_items)
                    windows[prefix_count].start_byte
                else
                    getTokenEarliestByte(token_buffer, old_eof_tok);

                const reparse_old_end_byte: u32 = if (suffix_start < total_items)
                    windows[suffix_start].start_byte
                else
                    old_eof_offset;

                const reparse_new_end_byte: u32 = @intCast(
                    @as(i64, reparse_old_end_byte) + byte_delta,
                );

                // [2] Re-lex the modified byte window `[reparse_start_byte .. reparse_new_end_byte]`:
                var window_tokens = TokenBuffer.init(token_buffer.allocator);
                defer window_tokens.deinit();
                var window_sink = DiagnosticSink.init(token_buffer.allocator);
                defer window_sink.deinit();
                var win_lex_lints: std.ArrayListUnmanaged(RawLintCandidate) = .empty;
                defer win_lex_lints.deinit(token_buffer.allocator);

                var win_lexer = lexer.Lexer.initWithOptions(
                    new_source[0..reparse_new_end_byte],
                    file_id,
                    &window_tokens,
                    &window_sink,
                    interner,
                    .{
                        .is_casing_warning_enabled = options.is_casing_warning_enabled,
                        .lint_settings = options.lint_settings,
                        .raw_lint_candidates_out = if (options.raw_lint_candidates_out != null)
                            &win_lex_lints
                        else
                            null,
                    },
                );
                win_lexer.cursor = reparse_start_byte;
                try win_lexer.tokenize();

                const win_eof_tok = TokenIndex.fromInt(@intCast(window_tokens.countTokens() - 1));
                const is_suffix_reused = suffix_start < total_items;
                const has_stray_eof_trivia = is_suffix_reused and
                    window_tokens.getLeadingTrivia(win_eof_tok).len > 0;

                var has_win_lex_err = has_stray_eof_trivia;
                if (!has_win_lex_err) {
                    for (window_sink.asSlice()) |diag_item| {
                        if (diag_item.code != .w0201_non_canonical_identifier_case) {
                            has_win_lex_err = true;
                            break;
                        }
                    }
                }
                if (!has_win_lex_err) {
                    const win_kinds = window_tokens.tokens.items(.kind);
                    for (window_tokens.tokens.items(.flags), 0..) |flag_item, win_i| {
                        if ((flag_item.has_lexer_error and !isIdentifierKind(win_kinds[win_i])) or
                            flag_item.is_synthesized)
                        {
                            has_win_lex_err = true;
                            break;
                        }
                    }
                }

                if (!has_win_lex_err) {
                    const win_slice = new_source[reparse_start_byte..reparse_new_end_byte];
                    if (hasRetiredCommentMarker(win_slice)) {
                        has_win_lex_err = true;
                    } else if (prefix_count == 0 and token_buffer.countTokens() > 0) {
                        const tok0_end: usize = @min(
                            @as(usize, token_buffer.getToken(TokenIndex.fromInt(0)).byte_offset),
                            new_source.len,
                        );
                        if (hasRetiredCommentMarker(new_source[0..tok0_end])) {
                            has_win_lex_err = true;
                        }
                    }
                    if (!has_win_lex_err and is_suffix_reused) {
                        const suf_tok = TokenIndex.fromInt(@intCast(windows[suffix_start].first_token));
                        for (token_buffer.getLeadingTrivia(suf_tok)) |triv_piece| {
                            if (triv_piece.flags != 0) {
                                has_win_lex_err = true;
                                break;
                            }
                        }
                    }
                }

                if (!has_win_lex_err) {
                    const tok_start: usize = if (prefix_count < total_items)
                        windows[prefix_count].first_token
                    else
                        old_eof_tok.asInt();
                    const tok_old_end: usize = if (is_suffix_reused)
                        windows[suffix_start].first_token
                    else
                        token_buffer.countTokens();

                    const win_tok_count: usize = if (is_suffix_reused)
                        window_tokens.countTokens() - 1
                    else
                        window_tokens.countTokens();

                    // Save a backup of `token_buffer` in case window parsing fails:
                    var saved_tokens = try token_buffer.tokens.clone(token_buffer.allocator);
                    defer saved_tokens.deinit(token_buffer.allocator);
                    var saved_trivia = try token_buffer.trivia.clone(token_buffer.allocator);
                    defer saved_trivia.deinit(token_buffer.allocator);

                    try spliceTokenBufferWindow(
                        token_buffer,
                        tok_start,
                        tok_old_end,
                        &window_tokens,
                        !is_suffix_reused,
                        byte_delta,
                    );

                    // [3] Parse the spliced token window `[tok_start .. tok_new_end)`:
                    const tok_new_end: u32 = @intCast(
                        tok_start + (if (is_suffix_reused) win_tok_count else win_tok_count - 1),
                    );
                    var window_cst = LosslessCstArena.init(cst_arena.allocator);
                    defer window_cst.deinit();
                    var dummy_ast = AstArena.init(ast_arena.allocator);
                    defer dummy_ast.deinit();

                    var win_parser = Parser.initWithOptions(
                        new_source,
                        file_id,
                        token_buffer,
                        &window_cst,
                        &dummy_ast,
                        &window_sink,
                        interner,
                        .{
                            .max_depth = options.max_depth,
                            .is_casing_warning_enabled = false,
                            .is_including_tests = options.is_including_tests,
                            .is_c_import_virtual = true,
                        },
                    );
                    defer win_parser.clearAllowedNonCanonicalNames();
                    try win_parser.precollectAllowedNonCanonicalNames();
                    win_parser.cursor = @intCast(tok_start);
                    var p_idx: u32 = 0;
                    while (p_idx < prefix_count) : (p_idx += 1) {
                        const pk = cst_arena.getNode(CstNodeIndex.fromInt(windows[p_idx].cst_start)).kind;
                        if (pk != .use_item and pk != .file_cfg_directive) {
                            win_parser.has_seen_non_use_item = true;
                            break;
                        }
                    }

                    var has_header_zone_violation = false;
                    var reparsed_items: u32 = 0;
                    while (win_parser.cursor < tok_new_end and win_parser.peekKind() != .eof) {
                        const before_cur = win_parser.cursor;
                        if (win_parser.isFileTopCfgDirective()) {
                            has_header_zone_violation = true;
                            break;
                        }
                        const parsed_win_item = try win_parser.parseItem();
                        const parsed_win_tag = dummy_ast.getNode(parsed_win_item).tag;
                        if (parsed_win_tag != .use_decl and parsed_win_tag != .file_cfg_decl) {
                            win_parser.has_seen_non_use_item = true;
                        }
                        reparsed_items += 1;
                        if (win_parser.cursor == before_cur) break;
                    }
                    if (!has_header_zone_violation and win_parser.has_seen_non_use_item and is_suffix_reused) {
                        var s_idx: u32 = suffix_start;
                        while (s_idx < total_items) : (s_idx += 1) {
                            const sk = cst_arena.getNode(CstNodeIndex.fromInt(windows[s_idx].cst_start)).kind;
                            if (sk == .use_item or sk == .file_cfg_directive) {
                                has_header_zone_violation = true;
                                break;
                            }
                        }
                    }

                    if (!is_suffix_reused and win_parser.cursor < token_buffer.countTokens()) {
                        _ = try window_cst.appendLeafNode(.token_leaf, TokenIndex.fromInt(win_parser.cursor), .{});
                        win_parser.cursor += 1;
                    }

                    const expected_end_cursor: u32 = if (is_suffix_reused)
                        tok_new_end
                    else
                        @intCast(token_buffer.countTokens());

                    if (!has_header_zone_violation and
                        !window_cst.has_parse_errors and
                        window_sink.error_count == 0 and
                        win_parser.cursor == expected_end_cursor)
                    {
                        const cst_start: usize = if (prefix_count < total_items)
                            windows[prefix_count].cst_start
                        else
                            cst_arena.countNodes() - 1;
                        const cst_old_end: usize = if (is_suffix_reused)
                            windows[suffix_start].cst_start
                        else
                            cst_arena.countNodes();

                        const token_delta: i64 = @as(i64, @intCast(win_tok_count)) -
                            @as(i64, @intCast(tok_old_end - tok_start));

                        try spliceCstArenaWindow(
                            cst_arena,
                            cst_start,
                            cst_old_end,
                            &window_cst,
                            token_delta,
                        );

                        // [4] Rebuild `ast_arena` from spliced `token_buffer` for bit-for-bit parity with scratch parse:
                        ast_arena.nodes.shrinkRetainingCapacity(0);
                        ast_arena.extra_data.clearRetainingCapacity();
                        ast_arena.ast_to_cst.clearRetainingCapacity();

                        if (options.raw_lint_candidates_out) |raw_out| {
                            var keep_len: usize = 0;
                            for (raw_out.items) |cand_item| {
                                const is_parser_rule = cand_item.rule_id == .non_canonical_case or
                                    cand_item.rule_id == .non_idiomatic_syntax or
                                    cand_item.rule_id == .single_char_ident;
                                if (!is_parser_rule) {
                                    raw_out.items[keep_len] = cand_item;
                                    keep_len += 1;
                                }
                            }
                            raw_out.items.len = keep_len;
                            try spliceRawLintCandidatesInPlace(
                                token_buffer.allocator,
                                raw_out,
                                reparse_start_byte,
                                reparse_old_end_byte,
                                byte_delta,
                                win_lex_lints.items,
                            );
                        } else if (options.is_casing_warning_enabled) {
                            try replayLexerCasingWarnings(
                                new_source,
                                file_id,
                                token_buffer,
                                diagnostic_sink,
                                interner,
                            );
                        }

                        var verify_cst = LosslessCstArena.init(cst_arena.allocator);
                        defer verify_cst.deinit();
                        _ = try parseTokensWithOptions(
                            new_source,
                            file_id,
                            token_buffer,
                            &verify_cst,
                            ast_arena,
                            diagnostic_sink,
                            interner,
                            options,
                        );
                        if (options.raw_lint_candidates_out) |raw_out| {
                            std.mem.sort(RawLintCandidate, raw_out.items, {}, struct {
                                /// Orders `RawLintCandidate`s deterministically by `(start_byte, end_byte, rule_id)`.
                                fn lessThan(_: void, lhs: RawLintCandidate, rhs: RawLintCandidate) bool {
                                    if (lhs.start_byte != rhs.start_byte) return lhs.start_byte < rhs.start_byte;
                                    if (lhs.end_byte != rhs.end_byte) return lhs.end_byte < rhs.end_byte;
                                    return @backingInt(lhs.rule_id) < @backingInt(rhs.rule_id);
                                }
                            }.lessThan);
                        }

                        return .{
                            .reused_prefix_items = prefix_count,
                            .reparsed_items = reparsed_items,
                            .reused_suffix_items = total_items - suffix_start,
                            .is_fast_splice = true,
                        };
                    }

                    // Restore `token_buffer` before falling back to full scratch parse:
                    token_buffer.tokens.deinit(token_buffer.allocator);
                    token_buffer.tokens = try saved_tokens.clone(token_buffer.allocator);
                    token_buffer.trivia.deinit(token_buffer.allocator);
                    token_buffer.trivia = try saved_trivia.clone(token_buffer.allocator);
                }
            }
        }
    }

    // Fallback to full scratch tokenize and parse:
    if (options.raw_lint_candidates_out) |raw_out| {
        raw_out.clearRetainingCapacity();
    }
    const root_id = try parseSourceWithOptions(
        new_source,
        file_id,
        token_buffer,
        cst_arena,
        ast_arena,
        diagnostic_sink,
        interner,
        options,
    );
    const root_node = ast_arena.getNode(root_id);
    const total_reparsed: u32 = if (root_node.rhs.tag == .extra) root_node.rhs.payload else 0;
    return .{
        .reused_prefix_items = 0,
        .reparsed_items = total_reparsed,
        .reused_suffix_items = 0,
        .is_fast_splice = false,
    };
}

/// Extracts an `InlineUseDeclView` from a `.use_item` CST subtree when its `.use_module_spec` begins with `.string_lit`.
pub fn extractInlineUseDeclView(
    source: []const u8,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    item_cst: CstNodeIndex,
    ast_node: NodeIndex,
) ?InlineUseDeclView {
    if (item_cst.isNone() or item_cst.asInt() >= cst_arena.countNodes()) return null;
    const item_rec = cst_arena.getNode(item_cst);
    if (item_rec.kind != .use_item) return null;

    const item_start: usize = item_cst.asInt();
    const item_end: usize = @min(item_start + @max(@as(usize, item_rec.subtree_size), 1), cst_arena.countNodes());
    var is_pub = false;
    var spec_cst: CstNodeIndex = .none;
    var alias_tok: TokenIndex = .none;
    var has_seen_mod_as = false;
    var has_entered_sym_tree = false;
    var first_tok: TokenIndex = .none;
    var last_tok: TokenIndex = .none;

    var cursor: usize = item_start + 1;
    while (cursor < item_end) {
        const child_idx = CstNodeIndex.fromInt(@intCast(cursor));
        const child = cst_arena.getNode(child_idx);
        const child_end = @min(cursor + @max(@as(usize, child.subtree_size), 1), item_end);

        var tok_scan = cursor;
        while (tok_scan < child_end) : (tok_scan += 1) {
            const sub_rec = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(tok_scan)));
            if (!sub_rec.token.isNone() and sub_rec.token.asInt() < token_buffer.countTokens()) {
                const tok_rec = token_buffer.getToken(sub_rec.token);
                if (!tok_rec.flags.is_synthesized) {
                    if (first_tok.isNone()) first_tok = sub_rec.token;
                    last_tok = sub_rec.token;
                }
            }
        }

        if (child.kind == .attribute) {
            cursor = child_end;
            continue;
        }
        if (child.kind == .visibility_modifier) {
            is_pub = true;
            cursor = child_end;
            continue;
        }
        if (child.kind == .use_symbol_tree) {
            has_entered_sym_tree = true;
            cursor = child_end;
            continue;
        }
        if ((child.kind == .use_module_spec or child.kind == .use_tree) and spec_cst.isNone()) {
            spec_cst = child_idx;
            cursor = child_end;
            continue;
        }
        if (child.subtree_size <= 1 and !child.flags.is_bracketed and !child.token.isNone() and
            child.token.asInt() < token_buffer.countTokens())
        {
            const tok_rec = token_buffer.getToken(child.token);
            if (!tok_rec.flags.is_synthesized) {
                if (tok_rec.kind == .kw_pub) is_pub = true;
                if (!spec_cst.isNone() and !has_entered_sym_tree) {
                    if (tok_rec.kind == .kw_as) {
                        has_seen_mod_as = true;
                    } else if (has_seen_mod_as and alias_tok.isNone() and tok_rec.kind != .semi) {
                        alias_tok = child.token;
                    }
                }
            }
        }
        cursor = child_end;
    }

    if (spec_cst.isNone()) return null;
    const spec_cst_rec = cst_arena.getNode(spec_cst);
    const tree_start: usize = spec_cst.asInt();
    const tree_end: usize = @min(tree_start + @max(@as(usize, spec_cst_rec.subtree_size), 1), cst_arena.countNodes());

    var spec_tok: TokenIndex = .none;
    var has_seen_inner_as = false;
    var tree_cur: usize = tree_start + 1;
    while (tree_cur < tree_end) : (tree_cur += 1) {
        const leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(tree_cur)));
        if (leaf.kind == .use_tree and leaf.subtree_size > 1) return null;
        if (leaf.subtree_size <= 1 and !leaf.flags.is_bracketed and !leaf.token.isNone() and
            leaf.token.asInt() < token_buffer.countTokens())
        {
            const tok_rec = token_buffer.getToken(leaf.token);
            if (tok_rec.flags.is_synthesized) continue;
            if (spec_tok.isNone()) {
                if (tok_rec.kind != .string_lit and
                    tok_rec.kind != .byte_string_lit and
                    tok_rec.kind != .fmt_string_lit)
                {
                    return null;
                }
                spec_tok = leaf.token;
                continue;
            }
            if (tok_rec.kind == .kw_as) {
                has_seen_inner_as = true;
                continue;
            }
            if (has_seen_inner_as and alias_tok.isNone()) {
                alias_tok = leaf.token;
            }
        }
    }
    if (spec_tok.isNone()) return null;

    const spec_rec = token_buffer.getToken(spec_tok);
    const spec_start: usize = spec_rec.byte_offset;
    const spec_end: usize = @min(spec_start + @as(usize, spec_rec.byte_len), source.len);
    const spec_lexeme = if (spec_start < spec_end) source[spec_start..spec_end] else "";
    const unquoted_spec = if (spec_rec.kind == .string_lit)
        (extractSingleLineUnquotedSpec(spec_lexeme) orelse "")
    else
        "";
    const spec_span = Span.init(file_id, @intCast(spec_start), @intCast(spec_end));

    var alias_slice: []const u8 = "";
    var alias_span = spec_span;
    if (!alias_tok.isNone() and alias_tok.asInt() < token_buffer.countTokens()) {
        const alias_rec = token_buffer.getToken(alias_tok);
        const alias_start: usize = alias_rec.byte_offset;
        const alias_end: usize = @min(alias_start + @as(usize, alias_rec.byte_len), source.len);
        if (alias_start < alias_end) alias_slice = source[alias_start..alias_end];
        alias_span = Span.init(file_id, @intCast(alias_start), @intCast(alias_end));
    }

    const decl_start: u32 = if (!first_tok.isNone()) token_buffer.getToken(first_tok).byte_offset else spec_span.start_byte;
    const decl_end: u32 = if (!last_tok.isNone()) blk: {
        const end_rec = token_buffer.getToken(last_tok);
        break :blk end_rec.byte_offset + end_rec.byte_len;
    } else alias_span.end_byte;

    return .{
        .ast_node = ast_node,
        .item_cst = item_cst,
        .spec_token = spec_tok,
        .unquoted_spec = unquoted_spec,
        .alias_token = alias_tok,
        .alias_slice = alias_slice,
        .spec_span = spec_span,
        .alias_span = alias_span,
        .decl_span = Span.init(file_id, decl_start, decl_end),
        .is_pub = is_pub,
    };
}

/// Scans `cst_arena` in source order and collects all inline string `use "<spec>" as <alias>;` views.
pub fn extractInlineStringUseSpecs(
    allocator: std.mem.Allocator,
    source: []const u8,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
) ![]InlineUseDeclView {
    var results: std.ArrayListUnmanaged(InlineUseDeclView) = .empty;
    errdefer results.deinit(allocator);

    const total_nodes = cst_arena.countNodes();
    var cursor: usize = 0;
    while (cursor < total_nodes) : (cursor += 1) {
        const node_idx = CstNodeIndex.fromInt(@intCast(cursor));
        if (cst_arena.getNode(node_idx).kind == .use_item) {
            if (extractInlineUseDeclView(source, file_id, token_buffer, cst_arena, node_idx, .none)) |view| {
                try results.append(allocator, view);
            }
        }
    }
    return results.toOwnedSlice(allocator);
}

// ------------------------- Unit Tests -------------------------

/// Verifies pre-order CST subtree partitioning, monotonic token coverage, and lossless round-tripping.
fn verifyCstAndAstInvariants(
    allocator: std.mem.Allocator,
    source: []const u8,
    token_buf: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    ast_arena: *const AstArena,
) !void {
    try std.testing.expect(cst_arena.countNodes() >= 2);
    const root_cst = cst_arena.getNode(CstNodeIndex.fromInt(0));
    try std.testing.expectEqual(CstNodeKind.source_file, root_cst.kind);
    try std.testing.expectEqual(@as(u32, @intCast(cst_arena.countNodes())), root_cst.subtree_size);

    // [1] Every composite CST node's children must partition `[idx + 1 .. idx + subtree_size)`:
    var i: usize = 0;
    while (i < cst_arena.countNodes()) : (i += 1) {
        const rec = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(i)));
        try std.testing.expect(rec.subtree_size >= 1);
        try std.testing.expect(i + @as(usize, rec.subtree_size) <= cst_arena.countNodes());
        if (rec.subtree_size > 1) {
            var child_idx: usize = i + 1;
            const end_idx: usize = i + @as(usize, rec.subtree_size);
            while (child_idx < end_idx) {
                const child_rec = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(child_idx)));
                try std.testing.expect(child_rec.subtree_size >= 1);
                child_idx += @as(usize, child_rec.subtree_size);
            }
            try std.testing.expectEqual(end_idx, child_idx);
        }
    }

    // [2] Every `ast_to_cst` origin must point to a valid CST node index:
    try std.testing.expectEqual(ast_arena.countNodes(), ast_arena.ast_to_cst.items.len);
    for (ast_arena.ast_to_cst.items) |origin| {
        if (!origin.isNone()) {
            try std.testing.expect(origin.asInt() < cst_arena.countNodes());
        }
    }

    // [3] Every `extra_data` slice boundary must resolve cleanly via `computeAstNodeExtraEnds`:
    const extra_ends = try syntax_arenas.computeAstNodeExtraEnds(allocator, ast_arena);
    defer allocator.free(extra_ends);
    try std.testing.expectEqual(ast_arena.countNodes(), extra_ends.len);

    // [4] Lossless source reconstruction must be 100% byte-for-byte identical to `source`:
    const reconstructed = try cst_arena.reconstructSource(allocator, source, token_buf);
    defer allocator.free(reconstructed);
    try std.testing.expectEqualSlices(u8, source, reconstructed);
}

test "test_parser_all_four_dr21_domain_showcases_zero_errors" {
    const showcase_1_cli =
        \\use cx/env;
        \\use cx/fs.{BufReader, File};
        \\use cx/io.{IoError, Stdout};
        \\use cx/mem.Arena;
        \\const DEFAULT_BUF_CAP: usize = 65_536;
        \\@cli_command(name: "cx-scan", version: "1.0.0")
        \\pub struct ScanOptions {
        \\    @arg(short: 'p', long: "pattern")
        \\    pub pattern: str,
        \\    @arg(short: 'f', long: "file")
        \\    pub file_path: str,
        \\    @flag(short: 'i', long: "ignore-case")
        \\    pub ignore_case: bool = false,
        \\    @arg(short: 'm', long: "max-matches")
        \\    pub max_matches: usize = 1_000,
        \\}
        \\pub struct ScanStats {
        \\    pub lines_scanned: u64,
        \\    pub matches_found: u64,
        \\    pub bytes_processed: u64,
        \\}
        \\pub fn scan_file(arena: &mut Arena, opts: &ScanOptions, out: &mut Stdout): ScanStats ! IoError {
        \\    let file = File.open(opts.file_path)?;
        \\    defer file.close();
        \\    var reader = BufReader.with_capacity(arena, file, DEFAULT_BUF_CAP);
        \\    var stats = ScanStats { lines_scanned: 0, matches_found: 0, bytes_processed: 0 };
        \\    while reader.next_line()? is .Some(line) {
        \\        stats.lines_scanned += 1;
        \\        stats.bytes_processed += line.len() as u64;
        \\        let matched = if opts.ignore_case => line.contains_ascii_ignore_case(opts.pattern) else line.contains(opts.pattern);
        \\        if matched {
        \\            stats.matches_found += 1;
        \\            out.write_fmt(f"{opts.file_path}:{stats.lines_scanned}: {line}\n")?;
        \\            if stats.matches_found >= (opts.max_matches as u64) {
        \\                break;
        \\            }
        \\        }
        \\    }
        \\    .Ok(stats)
        \\}
        \\pub fn main(): i32 {
        \\    var arena = Arena.with_capacity(1_048_576);
        \\    defer arena.release();
        \\    let opts = env.parse_args[ScanOptions](&mut arena) catch |err| {
        \\        cx.io.stderr().write_fmt(f"argument error: {err}\n");
        \\        return 2;
        \\    };
        \\    var stdout = Stdout.locked();
        \\    match scan_file(&mut arena, &opts, &mut stdout) {
        \\        .Ok(stats) => {
        \\            stdout.write_fmt(f"Scanned {stats.lines_scanned} lines\n");
        \\            0
        \\        }
        \\        .Err(err) => {
        \\            cx.io.stderr().write_fmt(f"I/O failure: {err}\n");
        \\            1
        \\        }
        \\    }
        \\}
    ;

    const showcase_2_api =
        \\use net/http.{Json, Request, Response, StatusCode};
        \\use db/pg.{PgPool, TxIsolation};
        \\use crypto/argon2;
        \\use serde.{Deserialize, Serialize};
        \\const MAX_BODY_BYTES: usize = 16_384;
        \\@derive(Deserialize)
        \\pub struct CreateUserReq {
        \\    pub username: str,
        \\    pub email: str,
        \\    pub password_raw: str,
        \\    pub role: UserRole?,
        \\}
        \\@derive(Serialize, Deserialize)
        \\pub enum UserRole {
        \\    Admin,
        \\    Member,
        \\    Auditor { department_id: u32 },
        \\}
        \\@derive(Serialize)
        \\pub struct CreateUserResp {
        \\    pub user_id: u64,
        \\    pub username: str,
        \\    pub created_at_unix: i64,
        \\}
        \\pub enum ApiError {
        \\    PayloadTooLarge,
        \\    InvalidJson(str),
        \\    ValidationFailed(str),
        \\    ConflictEmail(str),
        \\    DatabaseError(str),
        \\}
        \\impl ApiError {
        \\    pub fn into_response(self): Response => match self {
        \\        .PayloadTooLarge => Response.status(StatusCode.PayloadTooLarge),
        \\        .InvalidJson(msg) => Response.json(StatusCode.BadRequest, msg),
        \\        .ValidationFailed(reason) => Response.json(StatusCode.UnprocessableEntity, reason),
        \\        .ConflictEmail(email) => Response.json(StatusCode.Conflict, f"Email: {email}"),
        \\        .DatabaseError(_) => Response.status(StatusCode.InternalServerError),
        \\    };
        \\}
        \\@route(method: "POST", path: "/v1/users")
        \\pub async fn create_user(req: &mut Request, pool: &PgPool): Json[CreateUserResp] ! ApiError {
        \\    let body_bytes = req.read_body_bounded(MAX_BODY_BYTES).await?;
        \\    let payload = Json.parse[CreateUserReq](body_bytes)
        \\        catch |err| return .Err(ApiError.InvalidJson(err.message()));
        \\    if payload.username.len() < 3 or not payload.email.contains("@") {
        \\        return .Err(ApiError.ValidationFailed("invalid username or email"));
        \\    }
        \\    let password_hash = argon2.hash_password(payload.password_raw).await?;
        \\    let assigned_role = payload.role orelse .Member;
        \\    var tx = pool.begin_tx(TxIsolation.Serializable).await?;
        \\    defer tx.rollback_if_uncommitted();
        \\    let exists = tx.query_scalar[bool](
        \\        "SELECT EXISTS(SELECT 1 FROM users WHERE email = $1)",
        \\        [payload.email],
        \\    ).await?;
        \\    if exists {
        \\        return .Err(ApiError.ConflictEmail(payload.email));
        \\    }
        \\    let (user_id, created_at_unix) = tx.query_one[(u64, i64)](
        \\        "INSERT INTO users VALUES ($1, $2, $3, $4) RETURNING id, created_at",
        \\        [payload.username, payload.email, password_hash, assigned_role.as_str()],
        \\    ).await?;
        \\    tx.commit().await?;
        \\    .Ok(Json.from(CreateUserResp {
        \\        user_id,
        \\        username: payload.username,
        \\        created_at_unix,
        \\    }))
        \\}
    ;

    const showcase_3_avl =
        \\use cx/cmp.{Comparable, Ordering};
        \\use cx/mem.{OwnPtr, PoolAllocator};
        \\pub struct AvlNode[K: Comparable, V] {
        \\    pub key: K,
        \\    pub value: V,
        \\    pub height: i32,
        \\    pub left: OwnPtr[AvlNode[K, V]]?,
        \\    pub right: OwnPtr[AvlNode[K, V]]?,
        \\}
        \\pub struct AvlTree[K: Comparable, V] {
        \\    root: OwnPtr[AvlNode[K, V]]?,
        \\    pool: PoolAllocator[AvlNode[K, V]],
        \\    len: usize,
        \\}
        \\impl[K: Comparable, V] AvlTree[K, V] {
        \\    pub fn with_capacity(cap: usize): Self => Self {
        \\        root: .None,
        \\        pool: PoolAllocator.new[AvlNode[K, V]](cap),
        \\        len: 0,
        \\    };
        \\    fn rotate_right(var right_root: own OwnPtr[AvlNode[K, V]]): OwnPtr[AvlNode[K, V]] {
        \\        var pivot = right_root.left.take() orelse return right_root;
        \\        right_root.left = pivot.right.take();
        \\        Self.update_height(&mut right_root);
        \\        pivot.right = .Some(own right_root);
        \\        Self.update_height(&mut pivot);
        \\        pivot
        \\    }
        \\    fn rebalance(var node: own OwnPtr[AvlNode[K, V]]): OwnPtr[AvlNode[K, V]] {
        \\        let bf = Self.balance_factor(&node);
        \\        if bf > 1 {
        \\            if node.left is .Some(&left_child) and Self.balance_factor(left_child) < 0 {
        \\                let left_owned = node.left.take() orelse unreachable;
        \\                node.left = .Some(Self.rotate_left(own left_owned));
        \\            }
        \\            return Self.rotate_right(own node);
        \\        }
        \\        node
        \\    }
        \\}
    ;

    const showcase_4_ui =
        \\use cx/ui/core.{Color, Computed, Signal, Theme, View};
        \\use cx/ui/widgets.{Badge, Button, Card, Column, ProgressBar, Row, Text};
        \\pub struct MetricSample {
        \\    pub timestamp_ms: u64,
        \\    pub cpu_load: f32,
        \\    pub mem_used_mb: u32,
        \\}
        \\@component
        \\pub fn telemetry_dashboard(node_name: str, samples: &Signal[Vec[MetricSample]], theme: &Theme): View {
        \\    @state var is_paused: bool = false;
        \\    @state var threshold_pct: f32 = 80.0;
        \\    let latest_cpu = Computed.new(||: f32 {
        \\        match samples.get().last() {
        \\            .Some(sample) => sample.cpu_load,
        \\            .None => 0.0,
        \\        }
        \\    });
        \\    let is_critical = Computed.new(|| latest_cpu.get() >= threshold_pct);
        \\    Card(padding: 16, border_color: theme.border_subtle) {
        \\        Row(justify: .SpaceBetween, align: .Center) {
        \\            Text(value: f"Node: {node_name}", weight: .Bold, size: 18);
        \\            if is_critical.get() {
        \\                Badge(label: "CRITICAL", color: Color.Red);
        \\            } else {
        \\                Badge(label: "HEALTHY", color: Color.Emerald);
        \\            }
        \\        }
        \\        Column(gap: 12) {
        \\            ProgressBar(
        \\                value: latest_cpu.get(),
        \\                max: 100.0,
        \\                tint: if is_critical.get() => Color.Red else Color.Cyan,
        \\            );
        \\            Row(gap: 8) {
        \\                Button(
        \\                    label: if is_paused => "Resume Stream" else "Pause Stream",
        \\                    on_click: || { is_paused = not is_paused; },
        \\                );
        \\                Button(
        \\                    label: "Reset Alert (+5%)",
        \\                    on_click: || { threshold_pct += 5.0; },
        \\                );
        \\            }
        \\        }
        \\    }
        \\}
    ;

    const showcases = [_][]const u8{
        showcase_1_cli,
        showcase_2_api,
        showcase_3_avl,
        showcase_4_ui,
    };

    for (showcases, 0..) |showcase_src, idx| {
        var token_buf = TokenBuffer.init(std.testing.allocator);
        defer token_buf.deinit();
        var cst_arena = LosslessCstArena.init(std.testing.allocator);
        defer cst_arena.deinit();
        var ast_arena = AstArena.init(std.testing.allocator);
        defer ast_arena.deinit();
        var sink = DiagnosticSink.init(std.testing.allocator);
        defer sink.deinit();
        var interner = try StringInterner.init(std.testing.allocator);
        defer interner.deinit();

        const root_id = try parseSource(
            showcase_src,
            FileId.fromInt(@intCast(idx)),
            &token_buf,
            &cst_arena,
            &ast_arena,
            &sink,
            &interner,
        );
        try std.testing.expectEqual(NodeIndex.root, root_id);
        try std.testing.expectEqual(@as(usize, 0), sink.countDiagnostics());
        try std.testing.expect(!cst_arena.has_parse_errors);
        try verifyCstAndAstInvariants(
            std.testing.allocator,
            showcase_src,
            &token_buf,
            &cst_arena,
            &ast_arena,
        );
    }
}

test "test_parser_mid_keystroke_ide_recovery_and_casing_autofix_dedup" {
    // [1] `user.` trailing dot -> `incomplete_member_access`, `repo.find(id, ` -> `incomplete_call`:
    const incomplete_src =
        \\fn test_ide() {
        \\    let name = user.
        \\    let rec = repo.find(user_id, )
        \\}
    ;
    var token_buf = TokenBuffer.init(std.testing.allocator);
    defer token_buf.deinit();
    var cst_arena = LosslessCstArena.init(std.testing.allocator);
    defer cst_arena.deinit();
    var ast_arena = AstArena.init(std.testing.allocator);
    defer ast_arena.deinit();
    var sink = DiagnosticSink.init(std.testing.allocator);
    defer sink.deinit();

    _ = try parseSource(
        incomplete_src,
        FileId.fromInt(0),
        &token_buf,
        &cst_arena,
        &ast_arena,
        &sink,
        null,
    );
    try verifyCstAndAstInvariants(
        std.testing.allocator,
        incomplete_src,
        &token_buf,
        &cst_arena,
        &ast_arena,
    );

    var has_incomplete_member = false;
    var has_incomplete_call = false;
    for (ast_arena.nodes.items(.tag)) |tag_val| {
        if (tag_val == .incomplete_member_access) has_incomplete_member = true;
        if (tag_val == .incomplete_call) has_incomplete_call = true;
    }
    try std.testing.expect(has_incomplete_member);
    try std.testing.expect(has_incomplete_call);

    // [2] Hybrid typo `struct bad_Camel {}` must emit exactly ONE `W0201` with `BadCamel` autofix:
    const casing_src = "struct bad_Camel { pub BadField: i32 }\n";
    var case_sink = DiagnosticSink.init(std.testing.allocator);
    defer case_sink.deinit();
    var interner = try StringInterner.init(std.testing.allocator);
    defer interner.deinit();

    _ = try parseSource(
        casing_src,
        FileId.fromInt(1),
        &token_buf,
        &cst_arena,
        &ast_arena,
        &case_sink,
        &interner,
    );
    try std.testing.expectEqual(@as(u32, 0), case_sink.error_count);
    try std.testing.expectEqual(@as(u32, 2), case_sink.warning_count);
    const diags = case_sink.asSlice();
    try std.testing.expectEqualStrings(
        "BadCamel",
        interner.get(diags[0].suggestions[0].edits[0].replacement_id),
    );
    try std.testing.expectEqualStrings(
        "bad_field",
        interner.get(diags[1].suggestions[0].edits[0].replacement_id),
    );
}

test "test_parser_non_associative_ops_unclosed_delimiters_and_depth_cap" {
    // [1] Non-associative relational (`a < b < c`) and range (`1..2..3`) operators emit `E0201`:
    const non_assoc_src = "fn check() { let a = 1 < 2 < 3; let r = 1..2..3; }\n";
    var token_buf = TokenBuffer.init(std.testing.allocator);
    defer token_buf.deinit();
    var cst_arena = LosslessCstArena.init(std.testing.allocator);
    defer cst_arena.deinit();
    var ast_arena = AstArena.init(std.testing.allocator);
    defer ast_arena.deinit();
    var sink = DiagnosticSink.init(std.testing.allocator);
    defer sink.deinit();

    _ = try parseSource(
        non_assoc_src,
        FileId.fromInt(0),
        &token_buf,
        &cst_arena,
        &ast_arena,
        &sink,
        null,
    );
    try std.testing.expect(sink.error_count >= 2);
    try verifyCstAndAstInvariants(
        std.testing.allocator,
        non_assoc_src,
        &token_buf,
        &cst_arena,
        &ast_arena,
    );

    // [2] Unclosed delimiter (`E0202`) carries secondary label `"unclosed delimiter opened here"`:
    const unclosed_src = "fn broken(a: i32 {\n    return a;\n}\n";
    var unclosed_sink = DiagnosticSink.init(std.testing.allocator);
    defer unclosed_sink.deinit();
    _ = try parseSource(
        unclosed_src,
        FileId.fromInt(1),
        &token_buf,
        &cst_arena,
        &ast_arena,
        &unclosed_sink,
        null,
    );
    try std.testing.expect(unclosed_sink.error_count >= 1);
    try std.testing.expectEqual(
        DiagnosticCode.e0202_unclosed_delimiter,
        unclosed_sink.asSlice()[0].code,
    );
    try std.testing.expectEqual(@as(usize, 2), unclosed_sink.asSlice()[0].labels.len);
    try std.testing.expectEqualStrings(
        "unclosed delimiter opened here",
        unclosed_sink.asSlice()[0].labels[1].label,
    );

    // [3] Left-associative chaining (`1 + 1 + 1 + …`) exceeding `max_depth` emits `E0203`:
    const chain_src = "fn deep(): i32 { return 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1; }\n";
    var depth_sink = DiagnosticSink.init(std.testing.allocator);
    defer depth_sink.deinit();
    token_buf.tokens.shrinkRetainingCapacity(0);
    token_buf.trivia.clearRetainingCapacity();
    cst_arena.nodes.shrinkRetainingCapacity(0);
    cst_arena.parse_stack.clearRetainingCapacity();
    cst_arena.has_parse_errors = false;
    ast_arena.nodes.shrinkRetainingCapacity(0);
    ast_arena.extra_data.clearRetainingCapacity();
    ast_arena.ast_to_cst.clearRetainingCapacity();

    try lexer.tokenize(chain_src, FileId.fromInt(2), &token_buf, &depth_sink, null);
    var capped_parser = Parser.initWithOptions(
        chain_src,
        FileId.fromInt(2),
        &token_buf,
        &cst_arena,
        &ast_arena,
        &depth_sink,
        null,
        .{ .max_depth = 8 },
    );
    _ = try capped_parser.parse();
    try std.testing.expectEqual(@as(u32, 1), depth_sink.error_count);
    try std.testing.expectEqual(
        DiagnosticCode.e0203_parse_depth_exceeded,
        depth_sink.asSlice()[0].code,
    );
    try verifyCstAndAstInvariants(
        std.testing.allocator,
        chain_src,
        &token_buf,
        &cst_arena,
        &ast_arena,
    );
}

test "test_parser_incremental_reparse_matches_scratch_parse_bit_for_bit" {
    const old_source =
        \\const FIRST_CONST: u32 = 10;
        \\
        \\pub fn middle_fn(val: u32): u32 {
        \\    return val + 1;
        \\}
        \\
        \\pub fn suffix_fn(other: u32): u32 {
        \\    return other * 2;
        \\}
    ;
    const new_source =
        \\const FIRST_CONST: u32 = 10;
        \\
        \\pub fn middle_fn(val: u32): u32 {
        \\    return val + 42_000;
        \\}
        \\
        \\pub fn suffix_fn(other: u32): u32 {
        \\    return other * 2;
        \\}
    ;

    const edit_pos: u32 = @intCast(std.mem.indexOf(u8, old_source, "val + 1").?);
    const edit = EditRange{
        .start_byte = edit_pos,
        .old_end_byte = edit_pos + 7,
        .new_end_byte = edit_pos + 12,
    };

    var inc_tokens = TokenBuffer.init(std.testing.allocator);
    defer inc_tokens.deinit();
    var inc_cst = LosslessCstArena.init(std.testing.allocator);
    defer inc_cst.deinit();
    var inc_ast = AstArena.init(std.testing.allocator);
    defer inc_ast.deinit();

    _ = try parseSource(
        old_source,
        FileId.fromInt(0),
        &inc_tokens,
        &inc_cst,
        &inc_ast,
        null,
        null,
    );

    const stats = try reparseIncremental(
        new_source,
        FileId.fromInt(0),
        edit,
        &inc_tokens,
        &inc_cst,
        &inc_ast,
        null,
        null,
    );
    try std.testing.expect(stats.is_fast_splice);
    try std.testing.expectEqual(@as(u32, 1), stats.reused_prefix_items);
    try std.testing.expectEqual(@as(u32, 1), stats.reparsed_items);
    try std.testing.expectEqual(@as(u32, 1), stats.reused_suffix_items);

    // Compare against a fresh full scratch parse of `new_source`:
    var scratch_tokens = TokenBuffer.init(std.testing.allocator);
    defer scratch_tokens.deinit();
    var scratch_cst = LosslessCstArena.init(std.testing.allocator);
    defer scratch_cst.deinit();
    var scratch_ast = AstArena.init(std.testing.allocator);
    defer scratch_ast.deinit();

    _ = try parseSource(
        new_source,
        FileId.fromInt(0),
        &scratch_tokens,
        &scratch_cst,
        &scratch_ast,
        null,
        null,
    );

    try std.testing.expectEqual(scratch_tokens.countTokens(), inc_tokens.countTokens());
    var i: usize = 0;
    while (i < scratch_tokens.countTokens()) : (i += 1) {
        const tok_id = TokenIndex.fromInt(@intCast(i));
        try std.testing.expectEqual(
            scratch_tokens.getToken(tok_id),
            inc_tokens.getToken(tok_id),
        );
    }
    try std.testing.expectEqualSlices(
        TriviaPiece,
        scratch_tokens.trivia.items,
        inc_tokens.trivia.items,
    );

    try std.testing.expectEqual(scratch_cst.countNodes(), inc_cst.countNodes());
    i = 0;
    while (i < scratch_cst.countNodes()) : (i += 1) {
        const cst_id = CstNodeIndex.fromInt(@intCast(i));
        try std.testing.expectEqual(scratch_cst.getNode(cst_id), inc_cst.getNode(cst_id));
    }

    try std.testing.expectEqual(scratch_ast.countNodes(), inc_ast.countNodes());
    i = 0;
    while (i < scratch_ast.countNodes()) : (i += 1) {
        const ast_id = NodeIndex.fromInt(@intCast(i));
        try std.testing.expectEqual(scratch_ast.getNode(ast_id), inc_ast.getNode(ast_id));
        try std.testing.expectEqual(scratch_ast.getCstOrigin(ast_id), inc_ast.getCstOrigin(ast_id));
    }
    try std.testing.expectEqualSlices(
        u32,
        scratch_ast.extra_data.items,
        inc_ast.extra_data.items,
    );
}

test "test_parser_red_team_adversarial_regressions_rt01_to_rt07" {
    var token_buf = TokenBuffer.init(std.testing.allocator);
    defer token_buf.deinit();
    var cst_arena = LosslessCstArena.init(std.testing.allocator);
    defer cst_arena.deinit();
    var ast_arena = AstArena.init(std.testing.allocator);
    defer ast_arena.deinit();
    var sink = DiagnosticSink.init(std.testing.allocator);
    defer sink.deinit();

    // [1] `RT-01` – Malformed member projections (`foo.;` and `bar.;`) recover cleanly:
    const rt01_src = "fn test_rt01() { let first = foo.; let second = bar.; }\n";
    _ = try parseSource(rt01_src, FileId.fromInt(0), &token_buf, &cst_arena, &ast_arena, &sink, null);
    try std.testing.expect(sink.error_count >= 2);
    try verifyCstAndAstInvariants(
        std.testing.allocator,
        rt01_src,
        &token_buf,
        &cst_arena,
        &ast_arena,
    );

    // [2] `RT-02` – Empty `TokenBuffer` and non-`.eof`-terminated `TokenBuffer` terminate cleanly:
    var empty_tokens = TokenBuffer.init(std.testing.allocator);
    defer empty_tokens.deinit();
    cst_arena.nodes.shrinkRetainingCapacity(0);
    cst_arena.parse_stack.clearRetainingCapacity();
    cst_arena.has_parse_errors = false;
    ast_arena.nodes.shrinkRetainingCapacity(0);
    ast_arena.extra_data.clearRetainingCapacity();
    ast_arena.ast_to_cst.clearRetainingCapacity();
    _ = try parseTokens("", FileId.fromInt(1), &empty_tokens, &cst_arena, &ast_arena, null, null);
    try std.testing.expectEqual(@as(usize, 1), cst_arena.countNodes());

    _ = try empty_tokens.appendToken(.kw_fn, .{}, 0, 2, &.{}, &.{});
    cst_arena.nodes.shrinkRetainingCapacity(0);
    cst_arena.parse_stack.clearRetainingCapacity();
    cst_arena.has_parse_errors = false;
    ast_arena.nodes.shrinkRetainingCapacity(0);
    ast_arena.extra_data.clearRetainingCapacity();
    ast_arena.ast_to_cst.clearRetainingCapacity();
    _ = try parseTokens("fn", FileId.fromInt(1), &empty_tokens, &cst_arena, &ast_arena, null, null);
    try std.testing.expect(cst_arena.countNodes() >= 2);

    // [3] `RT-03` & `RT-04` – Bounded lookahead and `recoverDepthOverflow` on `stop_set` token:
    const rt04_src = "mod outer { fn deep(val: ((((((((((i32))))))))))) -> i32 { return ((((((((((1)))))))))); } }\n";
    sink.diagnostics.clearRetainingCapacity();
    sink.error_count = 0;
    sink.warning_count = 0;
    token_buf.tokens.shrinkRetainingCapacity(0);
    token_buf.trivia.clearRetainingCapacity();
    cst_arena.nodes.shrinkRetainingCapacity(0);
    cst_arena.parse_stack.clearRetainingCapacity();
    cst_arena.has_parse_errors = false;
    ast_arena.nodes.shrinkRetainingCapacity(0);
    ast_arena.extra_data.clearRetainingCapacity();
    ast_arena.ast_to_cst.clearRetainingCapacity();

    try lexer.tokenize(rt04_src, FileId.fromInt(2), &token_buf, &sink, null);
    var capped_parser = Parser.initWithOptions(
        rt04_src,
        FileId.fromInt(2),
        &token_buf,
        &cst_arena,
        &ast_arena,
        &sink,
        null,
        .{ .max_depth = 5 },
    );
    _ = try capped_parser.parse();
    try std.testing.expect(sink.error_count >= 1);
    try verifyCstAndAstInvariants(
        std.testing.allocator,
        rt04_src,
        &token_buf,
        &cst_arena,
        &ast_arena,
    );

    // [4] `RT-05` – `reparseIncremental` malformed `EditRange` guard:
    const fallback_stats = try reparseIncremental(
        rt04_src,
        FileId.fromInt(2),
        .{ .start_byte = 10, .old_end_byte = 12, .new_end_byte = 5 },
        &token_buf,
        &cst_arena,
        &ast_arena,
        null,
        null,
    );
    try std.testing.expect(!fallback_stats.is_fast_splice);

    // [5] `RT-06` – Malformed patterns (`-true`, `1..`, `Foo.`) emit syntax errors:
    const rt06_src = "fn pat_err(val: i32): i32 { return match val { -true => 1, 1.. => 2, Foo. => 3 }; }\n";
    sink.diagnostics.clearRetainingCapacity();
    sink.error_count = 0;
    sink.warning_count = 0;
    _ = try parseSource(rt06_src, FileId.fromInt(3), &token_buf, &cst_arena, &ast_arena, &sink, null);
    try std.testing.expect(sink.error_count >= 3);
    try verifyCstAndAstInvariants(
        std.testing.allocator,
        rt06_src,
        &token_buf,
        &cst_arena,
        &ast_arena,
    );

    // [6] `RT-07` – Generic & standard call with empty trailing view block `Card[u32](padding: 16) {}`:
    const rt07_src = "fn render() { Card[u32](padding: 16) {} Row(gap: 8) {} }\n";
    sink.diagnostics.clearRetainingCapacity();
    sink.error_count = 0;
    sink.warning_count = 0;
    _ = try parseSource(rt07_src, FileId.fromInt(4), &token_buf, &cst_arena, &ast_arena, &sink, null);
    try std.testing.expectEqual(@as(u32, 0), sink.error_count);
    try verifyCstAndAstInvariants(
        std.testing.allocator,
        rt07_src,
        &token_buf,
        &cst_arena,
        &ast_arena,
    );
    var view_block_count: usize = 0;
    for (cst_arena.nodes.items(.kind)) |cst_kind| {
        if (cst_kind == .view_block_expr) view_block_count += 1;
    }
    try std.testing.expectEqual(@as(usize, 2), view_block_count);
}

test "test_parse_phase5_intrinsics_comptime_and_is_pattern" {
    var token_buf = TokenBuffer.init(std.testing.allocator);
    defer token_buf.deinit();
    var cst_arena = LosslessCstArena.init(std.testing.allocator);
    defer cst_arena.deinit();
    var ast_arena = AstArena.init(std.testing.allocator);
    defer ast_arena.deinit();
    var sink = diagnostic.DiagnosticSink.init(std.testing.allocator);
    defer sink.deinit();

    const valid_src =
        "fn check_phase5[T](comptime msg: str, status: Status): usize {\n" ++
        "    @allow_unused let local_val = @size_of[T]();\n" ++
        "    @compile_assert(local_val > 0, msg);\n" ++
        "    comptime {\n" ++
        "        @compile_assert(@implements[T, Equatable](), msg);\n" ++
        "    }\n" ++
        "    comptime for idx in 0..2 {\n" ++
        "        let step = idx;\n" ++
        "    }\n" ++
        "    if status is Ready {\n" ++
        "        return comptime @align_of[T]();\n" ++
        "    }\n" ++
        "    if status is .Pending(code) {\n" ++
        "        return code;\n" ++
        "    }\n" ++
        "    return local_val;\n" ++
        "}\n";

    _ = try parseSource(valid_src, FileId.fromInt(0), &token_buf, &cst_arena, &ast_arena, &sink, null);
    try std.testing.expectEqual(@as(u32, 0), sink.error_count);
    try verifyCstAndAstInvariants(
        std.testing.allocator,
        valid_src,
        &token_buf,
        &cst_arena,
        &ast_arena,
    );

    // Chained `a is B is C` is non-associative and must emit `E0201`:
    const non_assoc_src = "fn chained_is(val: Status): bool { return val is Ready is Ready; }\n";
    sink.diagnostics.clearRetainingCapacity();
    sink.error_count = 0;
    sink.warning_count = 0;
    _ = try parseSource(non_assoc_src, FileId.fromInt(1), &token_buf, &cst_arena, &ast_arena, &sink, null);
    try std.testing.expect(sink.error_count >= 1);
    try verifyCstAndAstInvariants(
        std.testing.allocator,
        non_assoc_src,
        &token_buf,
        &cst_arena,
        &ast_arena,
    );
}

test "test_parse_leading_stmt_attribute_before_comptime_constructs" {
    var token_buf = TokenBuffer.init(std.testing.allocator);
    defer token_buf.deinit();
    var cst_arena = LosslessCstArena.init(std.testing.allocator);
    defer cst_arena.deinit();
    var ast_arena = AstArena.init(std.testing.allocator);
    defer ast_arena.deinit();
    var sink = diagnostic.DiagnosticSink.init(std.testing.allocator);
    defer sink.deinit();

    const source =
        "fn annotated_comptime_stmts(slot: &mut i32): i32 {\n" ++
        "    @must_use comptime fn helper(): i32 { return 7; }\n" ++
        "    @unroll comptime for idx in 0..2 {\n" ++
        "        let step = idx;\n" ++
        "    }\n" ++
        "    @check_block comptime {\n" ++
        "        @compile_assert(helper() == 7, \"ok\");\n" ++
        "    };\n" ++
        "    slot.* = 20;\n" ++
        "    let local_cb = @local |delta: i32| delta + slot.*;\n" ++
        "    return local_cb(helper());\n" ++
        "}\n";

    _ = try parseSource(source, FileId.fromInt(2), &token_buf, &cst_arena, &ast_arena, &sink, null);
    try std.testing.expectEqual(@as(u32, 0), sink.error_count);
    try verifyCstAndAstInvariants(
        std.testing.allocator,
        source,
        &token_buf,
        &cst_arena,
        &ast_arena,
    );
}

test "test_parser_dr21_surface_elevations_contracts_and_diagnostics" {
    var token_buf = TokenBuffer.init(std.testing.allocator);
    defer token_buf.deinit();
    var cst_arena = LosslessCstArena.init(std.testing.allocator);
    defer cst_arena.deinit();
    var ast_arena = AstArena.init(std.testing.allocator);
    defer ast_arena.deinit();
    var sink = DiagnosticSink.init(std.testing.allocator);
    defer sink.deinit();
    var interner = try StringInterner.init(std.testing.allocator);
    defer interner.deinit();

    // [1] Valid `DR-21` / `11.4a` surface elevations (`/` module paths, ranges, `$`, `with`, `^label`, `:=`):
    const valid_dr21_src =
        \\use cx/io as io_mod.{BufReader as Br, Read, Write};
        \\use cx/prelude.default_allocator;
        \\fn add_scaled(val: i32, scale: i32 = 2, pred: |i32|: bool): i32 => val * scale;
        \\fn exercise_dr21(items: &[i32], opt: i32?, table: &[fn(i32): i32; 4]): i32 {
        \\    if (count: usize := items.len) > 0 and opt is not .None {
        \\        let tail = items[1..$-1];
        \\        let head = items[..2];
        \\        let incl = items[..=1];
        \\        let rest = items[1..];
        \\        let full = items[..];
        \\        let dyn_call = table[ColumnKey.Primary](tail[$-1]);
        \\        let piped = add_scaled(items[0], scale: 3, pred: |val| val > 0);
        \\        let found = ^search for &item, idx in items {
        \\            if item.* == piped {
        \\                break ^search idx as i32;
        \\            }
        \\            continue ^search;
        \\        } orelse -1;
        \\        with context.allocator = cx.mem.default_allocator() {
        \\            let alloc_ref = context.allocator;
        \\            match items {
        \\                [first, ..middle, last] => {
        \\                    if opt is wrapped := .Some(inner) {
        \\                        return first + last + inner + found + dyn_call + (alloc_ref.id as i32);
        \\                    }
        \\                }
        \\                _ => unreachable,
        \\            }
        \\        }
        \\    }
        \\    return 0;
        \\}
    ;

    _ = try parseSource(
        valid_dr21_src,
        FileId.fromInt(0),
        &token_buf,
        &cst_arena,
        &ast_arena,
        &sink,
        &interner,
    );
    try std.testing.expectEqual(@as(usize, 0), sink.countDiagnostics());
    try verifyCstAndAstInvariants(
        std.testing.allocator,
        valid_dr21_src,
        &token_buf,
        &cst_arena,
        &ast_arena,
    );

    // [2] `E0215` outside `if`/`while` condition header and bare `:=` statement:
    const invalid_walrus_src =
        \\fn bad_walrus() {
        \\    let bad_a = (val := 10);
        \\    bare := 20;
        \\}
    ;
    sink.diagnostics.clearRetainingCapacity();
    sink.error_count = 0;
    sink.warning_count = 0;
    _ = try parseSource(
        invalid_walrus_src,
        FileId.fromInt(1),
        &token_buf,
        &cst_arena,
        &ast_arena,
        &sink,
        &interner,
    );
    try std.testing.expectEqual(@as(u32, 2), sink.error_count);
    try std.testing.expectEqual(
        DiagnosticCode.e0215_invalid_walrus_position,
        sink.asSlice()[0].code,
    );
    try std.testing.expectEqual(
        DiagnosticCode.e0215_invalid_walrus_position,
        sink.asSlice()[1].code,
    );
    try verifyCstAndAstInvariants(
        std.testing.allocator,
        invalid_walrus_src,
        &token_buf,
        &cst_arena,
        &ast_arena,
    );

    // [3] `E0216` retired `if let` emits `.machine_applicable` `SuggestedFix` + `.is_expr` recovery:
    const retired_if_let_src =
        "fn old_style(opt: i32?): i32 { if let .Some(val) = opt { return val; } return 0; }\n";
    sink.diagnostics.clearRetainingCapacity();
    sink.error_count = 0;
    sink.warning_count = 0;
    _ = try parseSource(
        retired_if_let_src,
        FileId.fromInt(2),
        &token_buf,
        &cst_arena,
        &ast_arena,
        &sink,
        &interner,
    );
    try std.testing.expectEqual(@as(u32, 1), sink.error_count);
    try std.testing.expectEqual(
        DiagnosticCode.e0216_retired_if_while_let,
        sink.asSlice()[0].code,
    );
    try std.testing.expectEqual(@as(usize, 1), sink.asSlice()[0].suggestions.len);
    try std.testing.expectEqualStrings(
        "opt is .Some(val)",
        interner.get(sink.asSlice()[0].suggestions[0].edits[0].replacement_id),
    );
    try verifyCstAndAstInvariants(
        std.testing.allocator,
        retired_if_let_src,
        &token_buf,
        &cst_arena,
        &ast_arena,
    );
}

test "test_parser_dr22_canonical_showcases_types_elevations_and_autofixes" {
    var token_buf = TokenBuffer.init(std.testing.allocator);
    defer token_buf.deinit();
    var cst_arena = LosslessCstArena.init(std.testing.allocator);
    defer cst_arena.deinit();
    var ast_arena = AstArena.init(std.testing.allocator);
    defer ast_arena.deinit();
    var sink = DiagnosticSink.init(std.testing.allocator);
    defer sink.deinit();
    var interner = try StringInterner.init(std.testing.allocator);
    defer interner.deinit();

    // [1] Valid `DR-22` canonical constructs (`ADR-22A`–`ADR-22F` & `SE-09`–`SE-23`):
    const valid_dr22_src =
        \\pub(pkg) use cx/mem.{Bencher, UiScope};
        \\
        \\@derive(Copy, Equatable)
        \\pub enum MemoryOrder: u8 {
        \\    Relaxed = 0,
        \\    Consume = 1,
        \\    Acquire = 2,
        \\    Release = 3,
        \\    AcqRel = 4,
        \\    SeqCst = 5,
        \\}
        \\
        \\pub(super) bit_field ControlReg: u32 {
        \\    pub(pkg) is_enabled: bool,
        \\    mode_bits: u8[3],
        \\    _: 28,
        \\}
        \\
        \\pub type NumericOrComparable = Copy & Send | Comparable;
        \\
        \\pub struct Matrix[T: Copy | Send & Sync = f32, const N: usize = 4] {
        \\    pub(pkg) cells: [T; N],
        \\    pub(super) raw_ptr: *mut u8?,
        \\    pub slice_opt: &[u8]?,
        \\    pub borrowed_opt: &MemoryOrder?,
        \\}
        \\
        \\extern "C" fn printf(fmt: *u8, ...): i32;
        \\
        \\impl[T: Copy, const N: usize] Matrix[T, N] {
        \\    @inline @no_alloc @no_panic
        \\    pub fn swap_ptrs(left: *mut T, right: *mut T, /, *, var count: usize = 1, dst: &out T) {
        \\        (left.*, right.*, _) = (right.*, left.*, count);
        \\        let raw_addr = &raw left.*;
        \\        let raw_mut_addr = &raw mut right.*;
        \\        unsafe {
        \\            dst.* = left.*;
        \\        }
        \\        _ = (raw_addr, raw_mut_addr);
        \\    }
        \\
        \\    pub subscript(row: usize, col: usize): &T {
        \\        & {
        \\            yield &self.cells[row + col];
        \\        }
        \\        &mut {
        \\            yield &mut self.cells[row + col];
        \\        }
        \\    }
        \\}
        \\
        \\pub fn check_contextual_out_raw(
        \\    out: &mut ControlReg,
        \\    raw: &[u8],
        \\    mod_buf: &out_mod.Buffer,
        \\    ui_children: @builder |&mut UiScope|,
        \\    escaping_cb: own |i32|: i32 ! MemoryOrder,
        \\): i32 ! MemoryOrder {
        \\    let borrow_out = &out;
        \\    let borrow_field = &out.is_enabled;
        \\    let borrow_raw_elem = &raw[0];
        \\    let header_byte = b'\n';
        \\    let magic_bytes = b"CX22";
        \\    let inverted = ~0x0f_u32;
        \\    let merged = Matrix { cells: [0.0_f32; 4], .. };
        \\    let moved_spread = Matrix { ..own merged };
        \\    let Matrix { var cells, &slice_opt, raw_ptr: renamed_ptr, .. } = moved_spread;
        \\    _ = (borrow_out, borrow_field, borrow_raw_elem, mod_buf, ui_children, escaping_cb);
        \\    _ = (header_byte, magic_bytes, inverted, cells, slice_opt, renamed_ptr);
        \\    let final_code = ^fsm match MemoryOrder.Relaxed {
        \\        .Relaxed => continue ^fsm .Acquire,
        \\        .Acquire => 42_i32,
        \\        _ => 0_i32,
        \\    };
        \\    .Ok(final_code)
        \\}
        \\
        \\test "matrix multi-index and async closure" {
        \\    let mat = Matrix { cells: [1.0_f32; 4], raw_ptr: .None, slice_opt: .None, borrowed_opt: .None };
        \\    let elem = &mat[0, 1];
        \\    let worker = own async |step: i32| step + 1;
        \\    _ = (elem, worker);
        \\}
        \\
        \\bench "matrix swap throughput" (bencher: &mut Bencher) {
        \\    _ = bencher;
        \\}
    ;

    _ = try parseSource(
        valid_dr22_src,
        FileId.fromInt(0),
        &token_buf,
        &cst_arena,
        &ast_arena,
        &sink,
        &interner,
    );
    try std.testing.expectEqual(@as(usize, 0), sink.countDiagnostics());
    try std.testing.expect(!cst_arena.has_parse_errors);
    try verifyCstAndAstInvariants(
        std.testing.allocator,
        valid_dr22_src,
        &token_buf,
        &cst_arena,
        &ast_arena,
    );

    // Verify `[P0-B]` `unsafe { … }` CST origin carries `.kw_unsafe` token leaf:
    var has_unsafe_origin = false;
    var has_result_type = false;
    var has_subscript_decl = false;
    var has_yield_stmt = false;
    var has_test_decl = false;
    var has_bench_decl = false;
    var has_byte_lit = false;
    var has_byte_string_lit = false;
    for (0..ast_arena.countNodes()) |node_i| {
        const node_id = NodeIndex.fromInt(@intCast(node_i));
        const node = ast_arena.getNode(node_id);
        switch (node.tag) {
            .result_type => has_result_type = true,
            .subscript_decl => has_subscript_decl = true,
            .yield_stmt => has_yield_stmt = true,
            .test_decl => has_test_decl = true,
            .bench_decl => has_bench_decl = true,
            .byte_lit => has_byte_lit = true,
            .byte_string_lit => has_byte_string_lit = true,
            .block => {
                const origin_cst = ast_arena.getCstOrigin(node_id);
                if (!origin_cst.isNone()) {
                    const cst_rec = cst_arena.getNode(origin_cst);
                    if (!cst_rec.token.isNone() and
                        token_buf.getToken(cst_rec.token).kind == .kw_unsafe)
                    {
                        has_unsafe_origin = true;
                    }
                }
            },
            else => {},
        }
    }
    try std.testing.expect(has_unsafe_origin);
    try std.testing.expect(has_result_type);
    try std.testing.expect(has_subscript_decl);
    try std.testing.expect(has_yield_stmt);
    try std.testing.expect(has_test_decl);
    try std.testing.expect(has_bench_decl);
    try std.testing.expect(has_byte_lit);
    try std.testing.expect(has_byte_string_lit);

    // Verify `is_including_tests = false` omits `.test_decl` / `.bench_decl` from AST root while keeping CST lossless:
    cst_arena.nodes.shrinkRetainingCapacity(0);
    cst_arena.parse_stack.clearRetainingCapacity();
    cst_arena.has_parse_errors = false;
    ast_arena.nodes.shrinkRetainingCapacity(0);
    ast_arena.extra_data.clearRetainingCapacity();
    ast_arena.ast_to_cst.clearRetainingCapacity();
    var prod_parser = Parser.initWithOptions(
        valid_dr22_src,
        FileId.fromInt(0),
        &token_buf,
        &cst_arena,
        &ast_arena,
        &sink,
        &interner,
        .{ .is_including_tests = false },
    );
    const prod_root = try prod_parser.parse();
    const prod_root_node = ast_arena.getNode(prod_root);
    const prod_items = ast_arena.extra_data.items[prod_root_node.lhs.payload .. prod_root_node.lhs.payload + prod_root_node.rhs.payload];
    for (prod_items) |item_raw_id| {
        const tag_val = ast_arena.getNode(NodeIndex.fromInt(item_raw_id)).tag;
        try std.testing.expect(tag_val != .test_decl and tag_val != .bench_decl);
    }
    try verifyCstAndAstInvariants(
        std.testing.allocator,
        valid_dr22_src,
        &token_buf,
        &cst_arena,
        &ast_arena,
    );

    // [2] Verify all 10 `DR-22` retired-syntax diagnostics (`E0219`–`E0228`) + autofixes:
    const retired_src =
        \\@noalloc
        \\@cfg(os = "linux")
        \\struct LegacyStruct {
        \\    first: *const u8;
        \\    second: i32 ! u32 ! bool,
        \\}
        \\fn legacy_fn(mut self, /, *, a: inout i32, *) {
        \\    let mut flag = !true || false;
        \\    let val = *a;
        \\    _ = (flag, val);
        \\}
    ;
    sink.diagnostics.clearRetainingCapacity();
    sink.error_count = 0;
    sink.warning_count = 0;
    _ = try parseSource(
        retired_src,
        FileId.fromInt(1),
        &token_buf,
        &cst_arena,
        &ast_arena,
        &sink,
        &interner,
    );
    try verifyCstAndAstInvariants(
        std.testing.allocator,
        retired_src,
        &token_buf,
        &cst_arena,
        &ast_arena,
    );

    var seen_codes: [10]bool = @splat(false);
    for (sink.asSlice()) |diag| {
        switch (diag.code) {
            .e0219_retired_logical_or => seen_codes[0] = true,
            .e0220_retired_bang_prefix => seen_codes[1] = true,
            .e0221_retired_mutability_or_param_mode => seen_codes[2] = true,
            .e0222_chained_result_type => seen_codes[3] = true,
            .e0223_retired_attribute_eq => seen_codes[4] = true,
            .e0224_retired_semicolon_member_sep => seen_codes[5] = true,
            .e0225_retired_noalloc_attribute => seen_codes[6] = true,
            .e0226_retired_const_raw_ptr => seen_codes[7] = true,
            .e0227_retired_prefix_deref => seen_codes[8] = true,
            .e0228_invalid_param_zone_separator => seen_codes[9] = true,
            else => {},
        }
    }
    for (seen_codes) |was_seen| {
        try std.testing.expect(was_seen);
    }

    // [3] Verify `[P1 Trap B]` `reparseIncremental` falls back on invalid `.byte_lit` (`E0117`) to preserve lexer diagnostics:
    const byte_src_ok = "fn check_byte(): u8 { b'a' }\n";
    const byte_src_bad = "fn check_byte(): u8 { b'\\u{100}' }\n";
    const byte_edit_off: u32 = @intCast(std.mem.indexOf(u8, byte_src_ok, "a'").?);
    sink.diagnostics.clearRetainingCapacity();
    sink.error_count = 0;
    sink.warning_count = 0;
    _ = try parseSource(
        byte_src_ok,
        FileId.fromInt(2),
        &token_buf,
        &cst_arena,
        &ast_arena,
        &sink,
        &interner,
    );
    try std.testing.expectEqual(@as(usize, 0), sink.countDiagnostics());
    _ = try reparseIncremental(
        byte_src_bad,
        FileId.fromInt(2),
        .{ .start_byte = byte_edit_off, .old_end_byte = byte_edit_off + 1, .new_end_byte = byte_edit_off + 7 },
        &token_buf,
        &cst_arena,
        &ast_arena,
        &sink,
        &interner,
    );
    var has_e0117 = false;
    for (sink.asSlice()) |diag| {
        if (diag.code == .e0117_non_ascii_byte_literal) has_e0117 = true;
    }
    try std.testing.expect(has_e0117);
}

test "test_parser_extern_blocks_extern_static_and_c_casing_exemption" {
    const extern_src =
        \\@cfg(target.os == "windows")
        \\pub extern "C" {
        \\    @link(name: "CreateFileW")
        \\    pub fn CreateFileW(path: *u16, access: u32): *mut opaque;
        \\    pub(pkg) fn sqlite3_open_v2(filename: *u8, pp_db: *mut *mut opaque, flags: i32, vfs: *u8): i32;
        \\    fn EVP_DigestInit_ex(ctx: *mut opaque, md_type: *opaque, impl_ptr: *mut opaque): i32;
        \\    pub var _errno: i32;
        \\    let SQLITE_VERSION_NUMBER: i32;
        \\    pub const INVALID_HANDLE_VALUE: usize = 0xFFFF_FFFF_FFFF_FFFF;
        \\}
        \\
        \\extern {
        \\    fn free(ptr: *mut opaque);
        \\}
        \\
        \\@link(section: ".bss")
        \\pub(super) extern "C" var __errno_location_cache: *mut i32;
        \\extern "C" fn WSAStartup(version_req: u16, data_out: *mut opaque): i32;
    ;

    var token_buf = TokenBuffer.init(std.testing.allocator);
    defer token_buf.deinit();
    var cst_arena = LosslessCstArena.init(std.testing.allocator);
    defer cst_arena.deinit();
    var ast_arena = AstArena.init(std.testing.allocator);
    defer ast_arena.deinit();
    var sink = DiagnosticSink.init(std.testing.allocator);
    defer sink.deinit();
    var interner = try StringInterner.init(std.testing.allocator);
    defer interner.deinit();

    const root_id = try parseSource(
        extern_src,
        FileId.fromInt(0),
        &token_buf,
        &cst_arena,
        &ast_arena,
        &sink,
        &interner,
    );
    try std.testing.expectEqual(@as(usize, 0), sink.countDiagnostics());
    try std.testing.expectEqual(@as(u32, 0), sink.warning_count);
    try std.testing.expect(!cst_arena.has_parse_errors);
    try verifyCstAndAstInvariants(
        std.testing.allocator,
        extern_src,
        &token_buf,
        &cst_arena,
        &ast_arena,
    );

    const root_node = ast_arena.getNode(root_id);
    const top_items = ast_arena.getExtraSlice(ExtraIndex.fromInt(root_node.lhs.payload), root_node.rhs.payload);
    try std.testing.expectEqual(@as(usize, 4), top_items.len);

    // [1] First item: `@cfg(…) pub extern "C" { … }` with 6 members:
    const block1_id = NodeIndex.fromInt(top_items[0]);
    try std.testing.expectEqual(AstTag.extern_block_decl, ast_arena.getNode(block1_id).tag);
    try std.testing.expectEqual(CstNodeKind.extern_block_item, cst_arena.getNode(ast_arena.getCstOrigin(block1_id)).kind);
    const header1 = ast_arena.getExternBlockHeader(block1_id);
    try std.testing.expect(!header1.abi_tok.isNone());
    try std.testing.expectEqual(ExternVisibility.public, header1.flags.visibility);
    try std.testing.expectEqual(@as(u32, 1), header1.attr_len);
    const members1 = ast_arena.getExternBlockItems(block1_id);
    try std.testing.expectEqual(@as(usize, 6), members1.len);
    try std.testing.expectEqual(AstTag.fn_decl, ast_arena.getNode(NodeIndex.fromInt(members1[0])).tag);
    try std.testing.expectEqual(AstTag.fn_decl, ast_arena.getNode(NodeIndex.fromInt(members1[1])).tag);
    try std.testing.expectEqual(AstTag.fn_decl, ast_arena.getNode(NodeIndex.fromInt(members1[2])).tag);
    try std.testing.expectEqual(AstTag.extern_static_decl, ast_arena.getNode(NodeIndex.fromInt(members1[3])).tag);
    try std.testing.expectEqual(AstTag.extern_static_decl, ast_arena.getNode(NodeIndex.fromInt(members1[4])).tag);
    try std.testing.expectEqual(AstTag.const_decl, ast_arena.getNode(NodeIndex.fromInt(members1[5])).tag);

    const static_mut_info = ast_arena.getExternStaticExtra(NodeIndex.fromInt(members1[3]));
    try std.testing.expect(static_mut_info.flags.is_mut);
    try std.testing.expect(static_mut_info.flags.has_extern);
    try std.testing.expectEqual(ExternVisibility.public, static_mut_info.flags.visibility);

    // [2] Second item: bare `extern { fn free(…); }` with omitted ABI token (`TokenIndex.none`):
    const block2_id = NodeIndex.fromInt(top_items[1]);
    const header2 = ast_arena.getExternBlockHeader(block2_id);
    try std.testing.expect(header2.abi_tok.isNone());
    try std.testing.expectEqual(@as(usize, 1), ast_arena.getExternBlockItems(block2_id).len);

    // [3] Third item: standalone `pub(super) extern "C" static mut`:
    const standalone_static_id = NodeIndex.fromInt(top_items[2]);
    try std.testing.expectEqual(AstTag.extern_static_decl, ast_arena.getNode(standalone_static_id).tag);
    const standalone_info = ast_arena.getExternStaticExtra(standalone_static_id);
    try std.testing.expectEqual(ExternVisibility.pub_super, standalone_info.flags.visibility);
    try std.testing.expect(standalone_info.flags.is_mut);
    try std.testing.expectEqual(@as(u32, 1), standalone_info.attr_len);

    // [4] Error recovery inside `extern "C" { … }` produces `item_hole` and parses subsequent members:
    const bad_extern_src =
        \\extern "C" {
        \\    let invalid_local = 1;
        \\    fn valid_after_hole(code: i32): i32;
        \\}
    ;
    sink.diagnostics.clearRetainingCapacity();
    sink.error_count = 0;
    sink.warning_count = 0;
    const bad_root = try parseSource(
        bad_extern_src,
        FileId.fromInt(1),
        &token_buf,
        &cst_arena,
        &ast_arena,
        &sink,
        &interner,
    );
    try std.testing.expect(sink.error_count >= 1);
    try verifyCstAndAstInvariants(
        std.testing.allocator,
        bad_extern_src,
        &token_buf,
        &cst_arena,
        &ast_arena,
    );
    const bad_top = ast_arena.getExtraSlice(
        ExtraIndex.fromInt(ast_arena.getNode(bad_root).lhs.payload),
        ast_arena.getNode(bad_root).rhs.payload,
    );
    const bad_members = ast_arena.getExternBlockItems(NodeIndex.fromInt(bad_top[0]));
    try std.testing.expectEqual(@as(usize, 2), bad_members.len);
    try std.testing.expectEqual(AstTag.item_hole, ast_arena.getNode(NodeIndex.fromInt(bad_members[0])).tag);
    try std.testing.expectEqual(AstTag.fn_decl, ast_arena.getNode(NodeIndex.fromInt(bad_members[1])).tag);
}

test "test_parser_kw_async_module_path_segments_zero_diagnostics" {
    const async_mod_src =
        \\use cx/async;
        \\use cx/async.{TaskGroup, TaskHandle, sleep};
        \\use core/async.TaskHeader;
        \\
        \\pub async fn run_tasks(
        \\    grp: &mut cx.async.TaskGroup[IoError],
        \\    local_grp: &async.TaskGroup[IoError],
        \\    hdr: core.async.TaskHeader,
        \\): unit ! IoError {
        \\    async.yield_now().await;
        \\    let fut = async {
        \\        cx.async.sleep(10).await
        \\    };
        \\    fut.await;
        \\    cx.async.task_group[IoError](async |sub_group| {
        \\        match cx.async.Poll.Ready(hdr.state) {
        \\            cx.async.Poll.Ready(val) => val,
        \\            async.Poll.Pending => 0,
        \\        }
        \\    }).await
        \\}
    ;

    var token_buf = TokenBuffer.init(std.testing.allocator);
    defer token_buf.deinit();
    var cst_arena = LosslessCstArena.init(std.testing.allocator);
    defer cst_arena.deinit();
    var ast_arena = AstArena.init(std.testing.allocator);
    defer ast_arena.deinit();
    var sink = DiagnosticSink.init(std.testing.allocator);
    defer sink.deinit();
    var interner = try StringInterner.init(std.testing.allocator);
    defer interner.deinit();

    _ = try parseSource(
        async_mod_src,
        FileId.fromInt(0),
        &token_buf,
        &cst_arena,
        &ast_arena,
        &sink,
        &interner,
    );
    try std.testing.expectEqual(@as(usize, 0), sink.countDiagnostics());
    try std.testing.expect(!cst_arena.has_parse_errors);
    try verifyCstAndAstInvariants(
        std.testing.allocator,
        async_mod_src,
        &token_buf,
        &cst_arena,
        &ast_arena,
    );
}

test "test_parser_depth_caps_precede_extern_attrs_and_incremental_w0201_parity" {
    const allocator = std.testing.allocator;
    var token_buf = TokenBuffer.init(allocator);
    defer token_buf.deinit();
    var cst_arena = LosslessCstArena.init(allocator);
    defer cst_arena.deinit();
    var ast_arena = AstArena.init(allocator);
    defer ast_arena.deinit();
    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();
    var interner = try StringInterner.init(allocator);
    defer interner.deinit();

    // [1] Deep `:=` / `@` subpatterns, `~` / `@soa` / `#soa` types, `dyn` / `any`, and retired `ref` cap at `E0203`:
    const deep_cases = [_][]const u8{
        "fn deep_bind(val: i32) { match val { a := b := c := d := e := f := g := h := _ => {} } }\n",
        "fn deep_at(val: i32) { match val { a @ b @ c @ d @ e @ f @ g @ h @ _ => {} } }\n",
        "fn deep_tilde(val: ~ ~ ~ ~ ~ ~ ~ ~ ~ i32) {}\n",
        "fn deep_soa(val: @soa @soa @soa @soa @soa @soa @soa @soa Vec[i32]) {}\n",
        "fn deep_hash_soa(val: #soa #soa #soa #soa #soa #soa #soa #soa Vec[i32]) {}\n",
        "fn deep_dyn(val: dyn any dyn any dyn any dyn any TraitName) {}\n",
        "fn deep_ref(val: ref ref ref ref ref ref ref ref i32) {}\n",
    };
    for (deep_cases, 0..) |case_src, idx| {
        token_buf.tokens.shrinkRetainingCapacity(0);
        token_buf.trivia.clearRetainingCapacity();
        cst_arena.nodes.shrinkRetainingCapacity(0);
        cst_arena.parse_stack.clearRetainingCapacity();
        cst_arena.has_parse_errors = false;
        ast_arena.nodes.shrinkRetainingCapacity(0);
        ast_arena.extra_data.clearRetainingCapacity();
        ast_arena.ast_to_cst.clearRetainingCapacity();
        sink.diagnostics.clearRetainingCapacity();
        sink.error_count = 0;
        sink.warning_count = 0;

        try lexer.tokenize(case_src, FileId.fromInt(@intCast(idx)), &token_buf, &sink, &interner);
        var capped = Parser.initWithOptions(
            case_src,
            FileId.fromInt(@intCast(idx)),
            &token_buf,
            &cst_arena,
            &ast_arena,
            &sink,
            &interner,
            .{ .max_depth = 6 },
        );
        _ = try capped.parse();
        var has_e0203 = false;
        for (sink.asSlice()) |diag_item| {
            if (diag_item.code == .e0203_parse_depth_exceeded) has_e0203 = true;
        }
        try std.testing.expect(has_e0203);
        try verifyCstAndAstInvariants(allocator, case_src, &token_buf, &cst_arena, &ast_arena);
    }

    // [2] `precedeNode` shifts `attr_start` on `.extern_block_decl` and `.extern_static_decl`:
    const precede_extern_src =
        "fn check_expr(): i32 {\n" ++
        "    return {\n" ++
        "        @link(name: \"cos\") extern \"C\" { fn c_cos(val: f64): f64; }\n" ++
        "        @link(name: \"errno\") extern \"C\" var c_errno: i32;\n" ++
        "        1\n" ++
        "    } + 2;\n" ++
        "}\n";
    sink.diagnostics.clearRetainingCapacity();
    sink.error_count = 0;
    sink.warning_count = 0;
    _ = try parseSource(
        precede_extern_src,
        FileId.fromInt(10),
        &token_buf,
        &cst_arena,
        &ast_arena,
        &sink,
        &interner,
    );
    try std.testing.expectEqual(@as(u32, 0), sink.error_count);
    try verifyCstAndAstInvariants(allocator, precede_extern_src, &token_buf, &cst_arena, &ast_arena);

    var has_checked_block_attr = false;
    var has_checked_static_attr = false;
    var node_i: usize = 0;
    while (node_i < ast_arena.countNodes()) : (node_i += 1) {
        const nid = NodeIndex.fromInt(@intCast(node_i));
        const tag = ast_arena.getNode(nid).tag;
        if (tag == .extern_block_decl) {
            const hdr = ast_arena.getExternBlockHeader(nid);
            try std.testing.expectEqual(@as(u32, 1), hdr.attr_len);
            try std.testing.expectEqual(
                CstNodeKind.attribute,
                cst_arena.getNode(CstNodeIndex.fromInt(hdr.attr_start)).kind,
            );
            has_checked_block_attr = true;
        } else if (tag == .extern_static_decl) {
            const ext_info = ast_arena.getExternStaticExtra(nid);
            try std.testing.expectEqual(@as(u32, 1), ext_info.attr_len);
            try std.testing.expectEqual(
                CstNodeKind.attribute,
                cst_arena.getNode(CstNodeIndex.fromInt(ext_info.attr_start)).kind,
            );
            has_checked_static_attr = true;
        }
    }
    try std.testing.expect(has_checked_block_attr and has_checked_static_attr);

    // [3] `reparseIncremental` preserves `W0201` warnings in untouched items identically to `parseSource`:
    const old_w0201_src =
        "struct Bad_Struct {}\n\n" ++
        "const BAD_const: i32 = 1;\n\n" ++
        "pub fn middle_target(val: i32): i32 {\n    return val + 1;\n}\n\n" ++
        "pub fn suffix_holder(): i32 {\n    let bad_Camel = 1;\n    return bad_Camel;\n}\n";
    const new_w0201_src =
        "struct Bad_Struct {}\n\n" ++
        "const BAD_const: i32 = 1;\n\n" ++
        "pub fn middle_target(val: i32): i32 {\n    return val + 999;\n}\n\n" ++
        "pub fn suffix_holder(): i32 {\n    let bad_Camel = 1;\n    return bad_Camel;\n}\n";

    const edit_off: u32 = @intCast(std.mem.indexOf(u8, old_w0201_src, "val + 1").?);
    var inc_tokens = TokenBuffer.init(allocator);
    defer inc_tokens.deinit();
    var inc_cst = LosslessCstArena.init(allocator);
    defer inc_cst.deinit();
    var inc_ast = AstArena.init(allocator);
    defer inc_ast.deinit();
    var init_sink = DiagnosticSink.init(allocator);
    defer init_sink.deinit();

    _ = try parseSource(old_w0201_src, FileId.fromInt(20), &inc_tokens, &inc_cst, &inc_ast, &init_sink, &interner);

    var inc_sink = DiagnosticSink.init(allocator);
    defer inc_sink.deinit();
    const inc_stats = try reparseIncremental(
        new_w0201_src,
        FileId.fromInt(20),
        .{ .start_byte = edit_off, .old_end_byte = edit_off + 7, .new_end_byte = edit_off + 9 },
        &inc_tokens,
        &inc_cst,
        &inc_ast,
        &inc_sink,
        &interner,
    );
    try std.testing.expect(inc_stats.is_fast_splice);

    var scratch_tokens = TokenBuffer.init(allocator);
    defer scratch_tokens.deinit();
    var scratch_cst = LosslessCstArena.init(allocator);
    defer scratch_cst.deinit();
    var scratch_ast = AstArena.init(allocator);
    defer scratch_ast.deinit();
    var scratch_sink = DiagnosticSink.init(allocator);
    defer scratch_sink.deinit();
    _ = try parseSource(
        new_w0201_src,
        FileId.fromInt(20),
        &scratch_tokens,
        &scratch_cst,
        &scratch_ast,
        &scratch_sink,
        &interner,
    );

    try std.testing.expectEqual(scratch_sink.warning_count, inc_sink.warning_count);
    try std.testing.expectEqual(@as(u32, 4), inc_sink.warning_count);
    for (scratch_sink.asSlice(), inc_sink.asSlice()) |expected_d, actual_d| {
        try std.testing.expectEqual(expected_d.code, actual_d.code);
        try std.testing.expectEqual(expected_d.primary_span, actual_d.primary_span);
        try std.testing.expectEqualStrings(expected_d.labels[0].label, actual_d.labels[0].label);
        try std.testing.expectEqual(
            expected_d.suggestions[0].edits[0].replacement_id,
            actual_d.suggestions[0].edits[0].replacement_id,
        );
    }
}

test "test_parser_allow_non_canonical_case_and_c_scalar_aliases_suppress_w0201" {
    const allocator = std.testing.allocator;
    var interner = try StringInterner.init(allocator);
    defer interner.deinit();

    const old_ffi_src =
        "pub type c_char = i8;\n" ++
        "pub type c_ulonglong = u64;\n" ++
        "pub type c_void = opaque;\n\n" ++
        "@allow(non-canonical-case, reason: \"C FFI binding\")\n" ++
        "@repr(C)\n" ++
        "pub struct sqlite3_stmt {\n" ++
        "    pub pVm: i32,\n" ++
        "}\n\n" ++
        "pub struct SqliteRow {\n" ++
        "    @allow(non-canonical-case, reason: \"C FFI binding\")\n" ++
        "    pub nCol: c_char,\n" ++
        "}\n\n" ++
        "impl sqlite3_stmt {\n" ++
        "    @allow(non-canonical-case, reason: \"C FFI binding\")\n" ++
        "    pub fn isReady(&self): bool {\n" ++
        "        return self.pVm == 1;\n" ++
        "    }\n" ++
        "}\n\n" ++
        "pub fn probe_ffi(stmt: *sqlite3_stmt, row: &SqliteRow): i32 {\n" ++
        "    if stmt != @default_init[*sqlite3_stmt]() {\n" ++
        "        return (row.nCol as i32) + 1;\n" ++
        "    }\n" ++
        "    return 0;\n" ++
        "}\n";

    const new_ffi_src =
        "pub type c_char = i8;\n" ++
        "pub type c_ulonglong = u64;\n" ++
        "pub type c_void = opaque;\n\n" ++
        "@allow(non-canonical-case, reason: \"C FFI binding\")\n" ++
        "@repr(C)\n" ++
        "pub struct sqlite3_stmt {\n" ++
        "    pub pVm: i32,\n" ++
        "}\n\n" ++
        "pub struct SqliteRow {\n" ++
        "    @allow(non-canonical-case, reason: \"C FFI binding\")\n" ++
        "    pub nCol: c_char,\n" ++
        "}\n\n" ++
        "impl sqlite3_stmt {\n" ++
        "    @allow(non-canonical-case, reason: \"C FFI binding\")\n" ++
        "    pub fn isReady(&self): bool {\n" ++
        "        return self.pVm == 1;\n" ++
        "    }\n" ++
        "}\n\n" ++
        "pub fn probe_ffi(stmt: *sqlite3_stmt, row: &SqliteRow): i32 {\n" ++
        "    if stmt != @default_init[*sqlite3_stmt]() {\n" ++
        "        return (row.nCol as i32) + 42;\n" ++
        "    }\n" ++
        "    return 0;\n" ++
        "}\n";

    // [1] Full scratch `parseSource` emits `0` errors and `0` `W0201` warnings:
    var inc_tokens = TokenBuffer.init(allocator);
    defer inc_tokens.deinit();
    var inc_cst = LosslessCstArena.init(allocator);
    defer inc_cst.deinit();
    var inc_ast = AstArena.init(allocator);
    defer inc_ast.deinit();
    var scratch_sink = DiagnosticSink.init(allocator);
    defer scratch_sink.deinit();

    _ = try parseSource(
        old_ffi_src,
        FileId.fromInt(42),
        &inc_tokens,
        &inc_cst,
        &inc_ast,
        &scratch_sink,
        &interner,
    );
    try std.testing.expectEqual(@as(u32, 0), scratch_sink.error_count);
    try std.testing.expectEqual(@as(u32, 0), scratch_sink.warning_count);
    try std.testing.expectEqual(@as(usize, 0), scratch_sink.countDiagnostics());
    try verifyCstAndAstInvariants(allocator, old_ffi_src, &inc_tokens, &inc_cst, &inc_ast);

    // [2] Incremental `reparseIncremental` fast-splices with `0` `W0201` warnings (matching scratch parse):
    const edit_off: u32 = @intCast(std.mem.indexOf(u8, old_ffi_src, "+ 1;").?);
    var inc_sink = DiagnosticSink.init(allocator);
    defer inc_sink.deinit();
    const inc_stats = try reparseIncremental(
        new_ffi_src,
        FileId.fromInt(42),
        .{ .start_byte = edit_off, .old_end_byte = edit_off + 4, .new_end_byte = edit_off + 5 },
        &inc_tokens,
        &inc_cst,
        &inc_ast,
        &inc_sink,
        &interner,
    );
    try std.testing.expect(inc_stats.is_fast_splice);
    try std.testing.expect(inc_stats.reused_prefix_items >= 5);
    try std.testing.expectEqual(@as(u32, 0), inc_sink.error_count);
    try std.testing.expectEqual(@as(u32, 0), inc_sink.warning_count);
    try std.testing.expectEqual(@as(usize, 0), inc_sink.countDiagnostics());
    try verifyCstAndAstInvariants(allocator, new_ffi_src, &inc_tokens, &inc_cst, &inc_ast);

    // [3] Verify `core/ffi.cx` parses from disk with `0` errors and `0` `W0201` warnings:
    const raw_core_ffi = try std.Io.Dir.cwd().readFileAlloc(
        std.testing.io,
        "core/ffi.cx",
        allocator,
        .limited(256 * 1024),
    );
    defer allocator.free(raw_core_ffi);
    var lf_core_ffi: std.ArrayListUnmanaged(u8) = .empty;
    defer lf_core_ffi.deinit(allocator);
    for (raw_core_ffi) |byte_val| {
        if (byte_val != '\r') try lf_core_ffi.append(allocator, byte_val);
    }

    var core_ffi_sink = DiagnosticSink.init(allocator);
    defer core_ffi_sink.deinit();
    _ = try parseSource(
        lf_core_ffi.items,
        FileId.fromInt(43),
        &inc_tokens,
        &inc_cst,
        &inc_ast,
        &core_ffi_sink,
        &interner,
    );
    try std.testing.expectEqual(@as(u32, 0), core_ffi_sink.warning_count);
    if (core_ffi_sink.error_count > 0) {
        // Pre-migration `core/ffi.cx` has retired `->` return types (`E0244`) or doc prefixes (`E0118`); verify autofix yields 0 errors:
        var doc_fixes = try allocator.alloc(SuggestedFix, core_ffi_sink.asSlice().len);
        defer allocator.free(doc_fixes);
        for (core_ffi_sink.asSlice(), 0..) |diag_item, idx| {
            try std.testing.expect(
                diag_item.code == .e0244_retired_arrow_return_type or
                    diag_item.code == .e0118_block_doc_comment_forbidden,
            );
            doc_fixes[idx] = diag_item.suggestions[0];
        }
        const patched_ffi = try diagnostic.TransactionalPatcher.apply(
            allocator,
            lf_core_ffi.items,
            FileId.fromInt(43),
            doc_fixes,
            &interner,
        );
        defer allocator.free(patched_ffi.patched_source);
        var clean_ffi_sink = DiagnosticSink.init(allocator);
        defer clean_ffi_sink.deinit();
        _ = try parseSource(
            patched_ffi.patched_source,
            FileId.fromInt(43),
            &inc_tokens,
            &inc_cst,
            &inc_ast,
            &clean_ffi_sink,
            &interner,
        );
        try std.testing.expectEqual(@as(u32, 0), clean_ffi_sink.error_count);
        try std.testing.expectEqual(@as(u32, 0), clean_ffi_sink.warning_count);
        try verifyCstAndAstInvariants(allocator, patched_ffi.patched_source, &inc_tokens, &inc_cst, &inc_ast);
    } else {
        try verifyCstAndAstInvariants(allocator, lf_core_ffi.items, &inc_tokens, &inc_cst, &inc_ast);
    }
}

test "test_parser_inline_string_use_decl_and_diagnostics" {
    const allocator = std.testing.allocator;
    var interner = try StringInterner.init(allocator);
    defer interner.deinit();

    const valid_src =
        "use \"corex-http@^2.1.0\" as http;\n" ++
        "pub use \"https://github.com/org/repo.git#v1.2.0\" as repo_client;\n" ++
        "use \"./vendor/local-codec\" as local_codec;\n";

    var tokens = TokenBuffer.init(allocator);
    defer tokens.deinit();
    var cst = LosslessCstArena.init(allocator);
    defer cst.deinit();
    var ast = AstArena.init(allocator);
    defer ast.deinit();
    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();

    _ = try parseSource(valid_src, FileId.fromInt(90), &tokens, &cst, &ast, &sink, &interner);
    try std.testing.expectEqual(@as(u32, 0), sink.error_count);
    try std.testing.expectEqual(@as(u32, 0), sink.warning_count);
    try verifyCstAndAstInvariants(allocator, valid_src, &tokens, &cst, &ast);

    const specs = try extractInlineStringUseSpecs(allocator, valid_src, FileId.fromInt(90), &tokens, &cst);
    defer allocator.free(specs);
    try std.testing.expectEqual(@as(usize, 3), specs.len);
    try std.testing.expectEqualStrings("corex-http@^2.1.0", specs[0].unquoted_spec);
    try std.testing.expectEqualStrings("http", specs[0].alias_slice);
    try std.testing.expect(!specs[0].is_pub);
    try std.testing.expect(specs[1].is_pub);
    try std.testing.expectEqualStrings("repo_client", specs[1].alias_slice);

    const bad_src =
        "use \"corex-http@\" as http;\n" ++
        "use \"corex-http@^2.0\" as pkg;\n" ++
        "use \"corex-http@^2.0\" as Http;\n";
    var bad_sink = DiagnosticSink.init(allocator);
    defer bad_sink.deinit();
    _ = try parseSource(bad_src, FileId.fromInt(91), &tokens, &cst, &ast, &bad_sink, &interner);
    try std.testing.expectEqual(@as(u32, 3), bad_sink.error_count);
    try std.testing.expectEqual(@as(u32, 0), bad_sink.warning_count);

    try std.testing.expect(isValidInlineUseSpec("github.com/corex-labs/http-router@v1.2.0"));
    try std.testing.expect(isValidInlineUseSpec("github.com/corex-labs/http-router@v1.2.0/middleware/cors"));
    try std.testing.expect(isValidInlineUseSpec("gitlab.com/corex-labs/http-router"));
    try std.testing.expect(isValidInlineUseSpec("registry:serde-json@1.4.2"));
    try std.testing.expect(isValidInlineUseSpec("registry:serde-json@1.4.2/tape/dom"));
    try std.testing.expect(isValidInlineUseSpec("../shared/local-codec"));
    try std.testing.expect(!isValidInlineUseSpec("serde_json@1.4.2"));
    try std.testing.expect(!isValidInlineUseSpec("serde-json"));
    try std.testing.expect(!isValidInlineUseSpec("registry:serde-json"));
    try std.testing.expect(!isValidInlineUseSpec("serde--json@1.0.0"));
    try std.testing.expect(!isValidInlineUseSpec("Serde@1.0.0"));
    try std.testing.expect(!isValidInlineUseSpec("serde-json@1.4.2/BadCase"));
    try std.testing.expect(!isValidInlineUseSpec("serde-json@1.4.2/"));
}

test "test_adr23_doc_attachment_pub_impl_inline_methods_elif_discards_and_missing_colon" {
    const allocator = std.testing.allocator;
    var interner = try StringInterner.init(allocator);
    defer interner.deinit();

    // [1] Valid top-of-file `/#`, attached `/|`, `if … => … else …`, `_ = expr;`, and partial struct destructuring:
    const valid_src =
        \\/# Module header line.
        \\
        \\/| Documented struct.
        \\pub struct Point {
        \\    /| Horizontal coordinate.
        \\    pub x: i32,
        \\    /| Vertical coordinate.
        \\    pub y: i32,
        \\}
        \\
        \\impl Point {
        \\    /| Resets `x` while discarding `y`.
        \\    pub fn unpack(pt: Point): i32 {
        \\        var out_x: i32 = 0;
        \\        Point { x: out_x, y: _ } = pt;
        \\        _ = out_x + 1;
        \\        if out_x > 0 => 1 else if out_x < 0 => -1 else 0
        \\    }
        \\}
    ;
    var ok_tok = TokenBuffer.init(allocator);
    defer ok_tok.deinit();
    var ok_cst = LosslessCstArena.init(allocator);
    defer ok_cst.deinit();
    var ok_ast = AstArena.init(allocator);
    defer ok_ast.deinit();
    var ok_sink = DiagnosticSink.init(allocator);
    defer ok_sink.deinit();

    _ = try parseSource(valid_src, FileId.fromInt(95), &ok_tok, &ok_cst, &ok_ast, &ok_sink, &interner);
    try std.testing.expectEqual(@as(u32, 0), ok_sink.error_count);
    try verifyCstAndAstInvariants(allocator, valid_src, &ok_tok, &ok_cst, &ok_ast);

    // [2] Negative checks; `E0229`, `E0230`, `E0231`, `E0232`, `E0233`, `E0234`, `E0235`, `E0236` + CST losslessness:
    const neg_src =
        \\/| Detached item doc followed by blank line.
        \\
        \\pub struct Pair {
        \\    left i32,
        \\    pub fn inline_bad(&self): i32 { return 0; }
        \\}
        \\
        \\/# Misplaced mid-file module doc.
        \\const LIMIT usize = 8;
        \\
        \\pub impl Pair {
        \\    pub fn check(val i32): i32 {
        \\        let _ = val;
        \\        (_, _) = (1, 2);
        \\        let f = |item i32| item;
        \\        _ = f;
        \\        if (bound i32 := val) and bound > 0 {
        \\            1
        \\        } elif val < 0 {
        \\            -1
        \\        } else {
        \\            0
        \\        }
        \\    }
        \\}
    ;
    var neg_tok = TokenBuffer.init(allocator);
    defer neg_tok.deinit();
    var neg_cst = LosslessCstArena.init(allocator);
    defer neg_cst.deinit();
    var neg_ast = AstArena.init(allocator);
    defer neg_ast.deinit();
    var neg_sink = DiagnosticSink.init(allocator);
    defer neg_sink.deinit();

    _ = try parseSource(neg_src, FileId.fromInt(96), &neg_tok, &neg_cst, &neg_ast, &neg_sink, &interner);
    try verifyCstAndAstInvariants(allocator, neg_src, &neg_tok, &neg_cst, &neg_ast);

    var seen_e0229 = false;
    var seen_e0230 = false;
    var seen_e0231 = false;
    var seen_e0232 = false;
    var seen_e0233 = false;
    var seen_e0234 = false;
    var seen_e0235 = false;
    var count_e0236: u32 = 0;
    for (neg_sink.asSlice()) |diag_item| {
        switch (diag_item.code) {
            .e0229_misplaced_module_doc_comment => seen_e0229 = true,
            .e0230_unattached_doc_comment => seen_e0230 = true,
            .e0231_visibility_on_impl_block => seen_e0231 = true,
            .e0232_inline_method_in_type_decl => seen_e0232 = true,
            .e0233_invalid_elif_keyword => seen_e0233 = true,
            .e0234_non_binding_wildcard_let_var => seen_e0234 = true,
            .e0235_all_wildcard_destructuring_assign => seen_e0235 = true,
            .e0236_missing_colon_before_type => count_e0236 += 1,
            else => {},
        }
    }
    try std.testing.expect(seen_e0229);
    try std.testing.expect(seen_e0230);
    try std.testing.expect(seen_e0231);
    try std.testing.expect(seen_e0232);
    try std.testing.expect(seen_e0233);
    try std.testing.expect(seen_e0234);
    try std.testing.expect(seen_e0235);
    try std.testing.expectEqual(@as(u32, 5), count_e0236);
}

test "test_dr24_inline_if_fmt_strings_bracket_attrs_docstrings_and_reparse" {
    const allocator = std.testing.allocator;
    var interner = try StringInterner.init(allocator);
    defer interner.deinit();

    // [1] Valid `InlineIfExpr` (`StructLiteral` in both arms, nested inside `BlockIfExpr` condition, `.fmt_string_lit`):
    const valid_dr24 =
        \\#!/usr/bin/env corex
        \\---
        \\package = "demo"
        \\---
        \\/# Top-of-file module doc after frontmatter.
        \\
        \\pub struct Vec2 {
        \\    pub x: i32,
        \\    pub y: i32,
        \\}
        \\
        \\/| Computes a selected vector and formats it.
        \\pub fn choose(flag: bool, alt: bool): str {
        \\    let pt = if flag => Vec2 { x: 1, y: 2 } else if alt => Vec2 { x: 3, y: 4 } else Vec2 { x: 0, y: 0 };
        \\    if if flag => pt.x > 0 else pt.y > 0 {
        \\        return f"hit=({pt.x}, {pt.y})";
        \\    }
        \\    "miss {literal}"
        \\}
    ;
    var tok_buf = TokenBuffer.init(allocator);
    defer tok_buf.deinit();
    var cst = LosslessCstArena.init(allocator);
    defer cst.deinit();
    var ast = AstArena.init(allocator);
    defer ast.deinit();
    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();

    _ = try parseSource(valid_dr24, FileId.fromInt(100), &tok_buf, &cst, &ast, &sink, &interner);
    try std.testing.expectEqual(@as(u32, 0), sink.error_count);
    try std.testing.expectEqual(@as(u32, 0), sink.warning_count);
    try verifyCstAndAstInvariants(allocator, valid_dr24, &tok_buf, &cst, &ast);

    var seen_fmt_ast = false;
    for (ast.nodes.items(.tag)) |tag_item| {
        if (tag_item == .fmt_string_lit) seen_fmt_ast = true;
    }
    try std.testing.expect(seen_fmt_ast);

    // [2] `E0237` missing `else` on `InlineIfExpr` synthesizes `[then_node, .expr_hole]` & statement `InlineIfExpr` needs `;`:
    const missing_else_and_semi_src =
        "fn demo(flag: bool): i32 {\n" ++
        "    if flag => 1;\n" ++
        "    if flag => 1 else 2\n" ++
        "    return 0;\n" ++
        "}\n";
    sink.diagnostics.clearRetainingCapacity();
    sink.error_count = 0;
    sink.warning_count = 0;
    _ = try parseSource(missing_else_and_semi_src, FileId.fromInt(101), &tok_buf, &cst, &ast, &sink, &interner);
    try verifyCstAndAstInvariants(allocator, missing_else_and_semi_src, &tok_buf, &cst, &ast);
    var seen_e0237 = false;
    var missing_semi_err = false;
    for (sink.asSlice()) |diag_item| {
        if (diag_item.code == .e0237_inline_if_missing_else) seen_e0237 = true;
        if (diag_item.code == .e0201_unexpected_token) missing_semi_err = true;
    }
    try std.testing.expect(seen_e0237);
    try std.testing.expect(missing_semi_err);

    // [3] `E0238` mixed `=> { … }` / `=> a else { … }` / `{ … } else => b`, nested `if` in `=>` (`E0201`), & `@[…]` (`E0239`):
    const fixable_src =
        "@[inline, must_use]\n" ++
        "@(cold)\n" ++
        "pub fn calc(c1: bool, c2: bool): i32 {\n" ++
        "    let a = if c1 => { 1 } else { 2 };\n" ++
        "    let b = if c1 => 1 else { 2 };\n" ++
        "    let d = if c1 { 1 } else => 2;\n" ++
        "    let nested = if c1 => if c2 => 10 else 20 else 30;\n" ++
        "    a + b + d + nested\n" ++
        "}\n";
    sink.diagnostics.clearRetainingCapacity();
    sink.error_count = 0;
    sink.warning_count = 0;
    _ = try parseSource(fixable_src, FileId.fromInt(102), &tok_buf, &cst, &ast, &sink, &interner);
    try std.testing.expectEqual(@as(u32, 6), sink.error_count);
    try std.testing.expectEqual(DiagnosticCode.e0239_retired_layout_or_link_attribute, sink.asSlice()[0].code);
    try std.testing.expectEqual(DiagnosticCode.e0239_retired_layout_or_link_attribute, sink.asSlice()[1].code);
    try std.testing.expectEqual(DiagnosticCode.e0238_mixed_if_arrow_and_block, sink.asSlice()[2].code);
    try std.testing.expectEqual(DiagnosticCode.e0238_mixed_if_arrow_and_block, sink.asSlice()[3].code);
    try std.testing.expectEqual(DiagnosticCode.e0238_mixed_if_arrow_and_block, sink.asSlice()[4].code);
    try std.testing.expectEqual(DiagnosticCode.e0201_unexpected_token, sink.asSlice()[5].code);

    var all_fixes: [6]SuggestedFix = undefined;
    for (sink.asSlice(), 0..) |diag_item, idx| {
        all_fixes[idx] = diag_item.suggestions[0];
    }
    const patched_fixable = try diagnostic.TransactionalPatcher.apply(
        allocator,
        fixable_src,
        FileId.fromInt(102),
        &all_fixes,
        &interner,
    );
    defer allocator.free(patched_fixable.patched_source);
    try std.testing.expectEqual(@as(u32, 6), patched_fixable.applied_count);
    try std.testing.expectEqualStrings(
        "@inline @must_use\n" ++
            "@cold\n" ++
            "pub fn calc(c1: bool, c2: bool): i32 {\n" ++
            "    let a = if c1 { 1 } else { 2 };\n" ++
            "    let b = if c1 { 1 } else { 2 };\n" ++
            "    let d = if c1 { 1 } else { 2 };\n" ++
            "    let nested = if c1 { if c2 => 10 else 20 } else { 30 };\n" ++
            "    a + b + d + nested\n" ++
            "}\n",
        patched_fixable.patched_source,
    );

    sink.diagnostics.clearRetainingCapacity();
    sink.error_count = 0;
    sink.warning_count = 0;
    _ = try parseSource(patched_fixable.patched_source, FileId.fromInt(102), &tok_buf, &cst, &ast, &sink, &interner);
    try std.testing.expectEqual(@as(u32, 0), sink.error_count);

    // [4] Reject `.fmt_string_lit` in `match` pattern (`E0201`) and convert mid-file `/#` to `"//"` (`E0229`):
    const pat_and_doc_src =
        "const TOP_ITEM: i32 = 1;\n" ++
        "/# Misplaced mid-file doc.\n" ++
        "pub fn check(text: str): i32 {\n" ++
        "    match text {\n" ++
        "        f\"bad\" => 1,\n" ++
        "        _ => 0,\n" ++
        "    }\n" ++
        "}\n";
    sink.diagnostics.clearRetainingCapacity();
    sink.error_count = 0;
    sink.warning_count = 0;
    _ = try parseSource(pat_and_doc_src, FileId.fromInt(103), &tok_buf, &cst, &ast, &sink, &interner);
    var doc_fix: ?SuggestedFix = null;
    var seen_pat_err = false;
    for (sink.asSlice()) |diag_item| {
        if (diag_item.code == .e0229_misplaced_module_doc_comment) {
            doc_fix = diag_item.suggestions[0];
        } else if (diag_item.code == .e0201_unexpected_token) {
            seen_pat_err = true;
        }
    }
    try std.testing.expect(seen_pat_err);
    try std.testing.expect(doc_fix != null);
    const fix_arr = [_]SuggestedFix{doc_fix.?};
    const patched_doc = try diagnostic.TransactionalPatcher.apply(
        allocator,
        pat_and_doc_src,
        FileId.fromInt(103),
        &fix_arr,
        &interner,
    );
    defer allocator.free(patched_doc.patched_source);
    try std.testing.expect(std.mem.indexOf(u8, patched_doc.patched_source, "// Misplaced mid-file doc.\n") != null);

    // [5] `reparseIncremental` preserves `W0119` on reused 0-hole `f"…"` items and validates newly typed `/|`:
    const old_rep_src =
        "pub fn prefix_fn(): str { return f\"no_holes\"; }\n\n" ++
        "pub fn target_fn(): i32 { return 1; }\n";
    const new_rep_src =
        "pub fn prefix_fn(): str { return f\"no_holes\"; }\n\n" ++
        "pub fn target_fn(): i32 { return 42; }\n";
    sink.diagnostics.clearRetainingCapacity();
    sink.error_count = 0;
    sink.warning_count = 0;
    _ = try parseSource(old_rep_src, FileId.fromInt(104), &tok_buf, &cst, &ast, &sink, &interner);
    try std.testing.expectEqual(@as(u32, 1), sink.warning_count);

    const rep_off: u32 = @intCast(std.mem.indexOf(u8, old_rep_src, "return 1;").?);
    var rep_sink = DiagnosticSink.init(allocator);
    defer rep_sink.deinit();
    _ = try reparseIncremental(
        new_rep_src,
        FileId.fromInt(104),
        .{ .start_byte = rep_off, .old_end_byte = rep_off + 9, .new_end_byte = rep_off + 10 },
        &tok_buf,
        &cst,
        &ast,
        &rep_sink,
        &interner,
    );
    try std.testing.expectEqual(@as(u32, 1), rep_sink.warning_count);
    try std.testing.expectEqual(DiagnosticCode.w0119_useless_format_string, rep_sink.asSlice()[0].code);
}

test "test_dr25_attributed_stmt_block_match_arm_and_lint_selector_e0240" {
    const allocator = std.testing.allocator;
    var interner = try StringInterner.init(allocator);
    defer interner.deinit();

    // [1] Valid `{ Attribute }` on `Stmt` (`return`, assignment, call), expression `Block`, and `MatchArm`:
    const valid_src =
        \\@expect(single-char-ident, W0408, reason: "matrix loop")
        \\pub fn eval_step(flag: bool, code: i32): i32 {
        \\    var acc: i32 = @expect(non-idiomatic-syntax, reason: "block expr") {
        \\        let inner = 10;
        \\        inner + 5
        \\    };
        \\    @expect(manual-assign-or-swap, reason: "stmt assign")
        \\    acc = acc + 1;
        \\    let matched = match code {
        \\        @expect(unreachable-pattern, reason: "match arm")
        \\        0 => 100,
        \\        _ => @expect(non-idiomatic-syntax, reason: "arm block") unsafe { acc },
        \\    };
        \\    if @default_init[bool]() {
        \\        @expect(needless-trailing-return, reason: "early return")
        \\        return matched;
        \\    }
        \\    matched
        \\}
    ;
    var tok_buf = TokenBuffer.init(allocator);
    defer tok_buf.deinit();
    var cst = LosslessCstArena.init(allocator);
    defer cst.deinit();
    var ast = AstArena.init(allocator);
    defer ast.deinit();
    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();

    _ = try parseSource(valid_src, FileId.fromInt(110), &tok_buf, &cst, &ast, &sink, &interner);
    try std.testing.expectEqual(@as(u32, 0), sink.error_count);
    try std.testing.expectEqual(@as(u32, 0), sink.warning_count);
    try verifyCstAndAstInvariants(allocator, valid_src, &tok_buf, &cst, &ast);

    // [2] Negative `E0240` cases: bare `@allow`, empty `()`, `*`, category `style`, `E0302`, `W0314`, spaced `-`, typo:
    const bad_src =
        \\@allow
        \\pub fn bad_a(): i32 { 0 }
        \\
        \\@expect()
        \\pub fn bad_b(): i32 { 0 }
        \\
        \\@allow(*, style, E0302, W0314, single - char - ident, colapsible-if)
        \\pub fn bad_c(): i32 { 0 }
    ;
    sink.resetRetainingCapacity();
    _ = try parseSource(bad_src, FileId.fromInt(111), &tok_buf, &cst, &ast, &sink, &interner);
    try verifyCstAndAstInvariants(allocator, bad_src, &tok_buf, &cst, &ast);
    try std.testing.expectEqual(@as(u32, 8), sink.error_count);

    var saw_typo_suggestion = false;
    for (sink.asSlice()) |diag_item| {
        try std.testing.expectEqual(DiagnosticCode.e0240_invalid_suppression_selector, diag_item.code);
        for (diag_item.notes) |note_str| {
            if (std.mem.indexOf(u8, note_str, "did you mean `collapsible-if`?") != null) {
                saw_typo_suggestion = true;
            }
        }
    }
    try std.testing.expect(saw_typo_suggestion);
}

test "test_phase11_4a_dr26_dr29_dr30_dr31_dr32_grammar_and_diagnostics" {
    const allocator = std.testing.allocator;
    var interner = try StringInterner.init(allocator);
    defer interner.deinit();
    var tok_buf = TokenBuffer.init(allocator);
    defer tok_buf.deinit();
    var cst = LosslessCstArena.init(allocator);
    defer cst.deinit();
    var ast = AstArena.init(allocator);
    defer ast.deinit();
    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();

    // [1] Positive `Phase 11.4a` canonical surface showcase (`0` errors, `0` warnings):
    const canonical_11_4a_src =
        \\@cfg(target.os != "plan9");
        \\use ./sibling;
        \\use ../parent/util as parent_util.{Helper, SeekMode.{.Start, .End}};
        \\use dep.Client;
        \\use "serde-json@1.4.2/tape" as tape.{Tape};
        \\
        \\pub struct Particle {
        \\    pub x: f32,
        \\    pub y: f32,
        \\}
        \\
        \\pub struct SlotA {
        \\    pub id: i32,
        \\}
        \\
        \\pub struct SlotB {
        \\    pub limit: i32,
        \\}
        \\
        \\pub trait Zeroable {
        \\    fn zero(): Self;
        \\}
        \\
        \\impl Zeroable for i32 | i64 | u32 {
        \\    pub fn zero(): Self => 0;
        \\}
        \\
        \\impl i32 | i64 {
        \\    pub fn doubled(self): Self => self +% self;
        \\}
        \\
        \\pub fn exercise_11_4a(
        \\    particles: &mut @soa [Particle],
        \\    ro_particles: &@soa [Particle],
        \\    raw_soa: *@soa [Particle],
        \\    owned_soa: @soa Vec[Particle],
        \\    cb: (fn(i32): i32)?,
        \\    hof: fn(i32): |i32|: bool,
        \\    items: own Vec[i32],
        \\): i32 ! str {
        \\    var acc: i32 = 1;
        \\    defer acc = 0;
        \\    errdefer |err| _ = err;
        \\    acc +%= 2;
        \\    acc -%= 1;
        \\    acc *%= 3;
        \\    acc +|= 4;
        \\    acc -|= 1;
        \\    acc *|= 2;
        \\    let add_one = |val: i32|: i32 => val + 1;
        \\    let mul_two = |val: i32|: i32 {
        \\        return val * 2;
        \\    };
        \\    let terse_fn = |val| val + acc;
        \\    with context.slot_a = SlotA { id: 1 }, context.slot_b = SlotB { limit: 9 } {
        \\        (acc, _) = (add_one(acc), mul_two(terse_fn(1)));
        \\    }
        \\    for elem in own items {
        \\        acc +%= elem;
        \\    }
        \\    let slice_res = ^outer match ro_particles {
        \\        [head, ..&middle, tail] where middle.len() > 0 => {
        \\            if (cb is some_cb := .Some(inner_fn)) {
        \\                break ^outer inner_fn(head.x as i32) + (tail.y as i32);
        \\            }
        \\            0
        \\        }
        \\        ( var whole := [] ) where whole.len() == 0 => 0,
        \\        _ => 1,
        \\    };
        \\    let handled = (.Ok(slice_res)) catch |&err_ref| {
        \\        _ = (particles, raw_soa, owned_soa, hof, err_ref);
        \\        0
        \\    };
        \\    .Ok(handled)
        \\}
    ;

    const root_id = try parseSource(canonical_11_4a_src, FileId.fromInt(200), &tok_buf, &cst, &ast, &sink, &interner);
    try std.testing.expectEqual(@as(u32, 0), sink.error_count);
    try std.testing.expectEqual(@as(u32, 0), sink.warning_count);
    try verifyCstAndAstInvariants(allocator, canonical_11_4a_src, &tok_buf, &cst, &ast);

    // Verify `AstTag.file_cfg_decl`, multi-target `impl` Form B (`3` and `2` targets), `bind_sub_pat`, and `for in own`:
    const root_node = ast.getNode(root_id);
    const root_items = ast.getExtraSlice(ExtraIndex.fromInt(root_node.lhs.payload), root_node.rhs.payload);
    try std.testing.expectEqual(AstTag.file_cfg_decl, ast.getNode(NodeIndex.fromInt(root_items[0])).tag);

    var saw_trait_multi_impl = false;
    var saw_inherent_multi_impl = false;
    var saw_bind_sub_pat = false;
    var saw_for_in_own = false;
    var saw_match_guard_cst = false;
    var saw_impl_target_list_cst = false;
    for (0..ast.countNodes()) |idx| {
        const nid = NodeIndex.fromInt(@intCast(idx));
        const node = ast.getNode(nid);
        if (node.tag == .impl_decl) {
            const view = ast.getImplDeclView(nid, null);
            if (!view.trait_node.isNone() and view.extra_targets.len == 3) saw_trait_multi_impl = true;
            if (view.trait_node.isNone() and view.extra_targets.len == 2) saw_inherent_multi_impl = true;
        } else if (node.tag == .bind_sub_pat) {
            saw_bind_sub_pat = true;
        } else if (node.tag == .for_stmt) {
            const for_words = ast.getExtraSlice(ExtraIndex.fromInt(node.lhs.payload), 5);
            if (for_words[4] == 3) saw_for_in_own = true;
        }
    }
    for (cst.nodes.items(.kind)) |ck| {
        if (ck == .match_guard) saw_match_guard_cst = true;
        if (ck == .impl_target_list) saw_impl_target_list_cst = true;
    }
    try std.testing.expect(saw_trait_multi_impl);
    try std.testing.expect(saw_inherent_multi_impl);
    try std.testing.expect(saw_bind_sub_pat);
    try std.testing.expect(saw_for_in_own);
    try std.testing.expect(saw_match_guard_cst);
    try std.testing.expect(saw_impl_target_list_cst);

    const inline_views = try extractInlineStringUseSpecs(allocator, canonical_11_4a_src, FileId.fromInt(200), &tok_buf, &cst);
    defer allocator.free(inline_views);
    try std.testing.expectEqual(@as(usize, 1), inline_views.len);
    try std.testing.expectEqualStrings("serde-json@1.4.2/tape", inline_views[0].unquoted_spec);
    try std.testing.expectEqualStrings("tape", inline_views[0].alias_slice);

    // [2] `<= 11`-token File-Top `@cfg(expr);` Early Cutoff (`stop_after_file_cfg` and `file_cfg_eval_fn` returning `false`):
    const cutoff_src =
        "@cfg(target.os == \"linux\");\n" ++
        "pub fn skipped_fn_one(): i32 { return 1; }\n" ++
        "pub struct SkippedStruct { pub a: i32, pub b: i32, pub c: i32 }\n";
    const EvalHooks = struct {
        fn rejectInactive(
            _: ?*const anyopaque,
            _: *const AstArena,
            _: *const TokenBuffer,
            _: []const u8,
            _: NodeIndex,
        ) bool {
            return false;
        }
    };
    sink.resetRetainingCapacity();
    const cutoff_root = try parseSourceWithOptions(
        cutoff_src,
        FileId.fromInt(201),
        &tok_buf,
        &cst,
        &ast,
        &sink,
        &interner,
        .{ .file_cfg_eval_fn = EvalHooks.rejectInactive },
    );
    try std.testing.expectEqual(@as(u32, 0), sink.error_count);
    try std.testing.expect(tok_buf.countTokens() <= 11);
    const cutoff_items = ast.getExtraSlice(
        ExtraIndex.fromInt(ast.getNode(cutoff_root).lhs.payload),
        ast.getNode(cutoff_root).rhs.payload,
    );
    try std.testing.expectEqual(@as(usize, 1), cutoff_items.len);
    try std.testing.expectEqual(AstTag.file_cfg_decl, ast.getNode(NodeIndex.fromInt(cutoff_items[0])).tag);

    // [3] `:` `TypeHole` IDE completion on incomplete closure return type (`|val: i32|: `) without cascading `E0245`:
    const ide_closure_src = "fn complete_me() { let cb = |val: i32|: }\n";
    sink.resetRetainingCapacity();
    _ = try parseSource(ide_closure_src, FileId.fromInt(202), &tok_buf, &cst, &ast, &sink, &interner);
    var saw_type_hole = false;
    var saw_e0245_on_hole = false;
    for (ast.nodes.items(.tag)) |tag_val| {
        if (tag_val == .type_hole) saw_type_hole = true;
    }
    for (sink.asSlice()) |diag_item| {
        if (diag_item.code == .e0245_malformed_closure_body_delimiter) saw_e0245_on_hole = true;
    }
    try std.testing.expect(saw_type_hole);
    try std.testing.expect(!saw_e0245_on_hole);

    // [4] Verify all `11.4a` retired/malformed syntax diagnostics (`E0241`..`E0246`, `E0250`..`E0254`, `E0257`, `E0260`..`E0264`, `E0458`, `E0459`):
    const retired_11_4a_cases = [_]struct { src: []const u8, expected: DiagnosticCode }{
        .{ .src = "fn old_eq(): i32 = 42;\n", .expected = .e0241_retired_eq_fn_body },
        .{ .src = "fn bad_blk(): i32 => { return 1; }\n", .expected = .e0242_arrow_fn_with_block },
        .{ .src = "fn bad_trail(cond: bool, cb: fn()) { if cond { cb }() }\n", .expected = .e0243_braced_stmt_trailing_call_or_index },
        .{ .src = "fn old_arrow() -> i32 { return 1; }\n", .expected = .e0244_retired_arrow_return_type },
        .{ .src = "fn bad_clos_a() { let f = |val: i32|: i32 val + 1; _ = f; }\n", .expected = .e0245_malformed_closure_body_delimiter },
        .{ .src = "fn bad_clos_b() { let f = |val| => val + 1; _ = f; }\n", .expected = .e0245_malformed_closure_body_delimiter },
        .{ .src = "type BadFnOpt = fn(i32)?;\n", .expected = .e0246_unparenthesized_postfix_callable_type },
        .{ .src = "mod legacy_mod;\n", .expected = .e0250_retired_mod_declaration },
        .{ .src = "use cx/io.*;\n", .expected = .e0251_glob_import_forbidden },
        .{ .src = "const TOP: i32 = 1;\nuse cx/io;\n", .expected = .e0252_invalid_use_placement_or_alias },
        .{ .src = "use \"serde-json@1.4.2\";\n", .expected = .e0252_invalid_use_placement_or_alias },
        .{ .src = "use cx/io.{self, Stdout};\n", .expected = .e0253_retired_use_tree_self_item },
        .{ .src = "use super.util;\n", .expected = .e0254_retired_dot_or_super_module_path },
        .{ .src = "use cx.io.println;\n", .expected = .e0254_retired_dot_or_super_module_path },
        .{ .src = "fn bad_soa(items: @soa &mut [i32]) { _ = items; }\n", .expected = .e0257_retired_soa_syntax },
        .{ .src = "fn old_lbl() { outer: loop { break :outer; } }\n", .expected = .e0260_invalid_or_retired_control_label },
        .{ .src = "fn spaced_lbl() { ^ outer loop { break; } }\n", .expected = .e0260_invalid_or_retired_control_label },
        .{ .src = "fn blk_lbl() { ^blk { let a = 1; _ = a; } }\n", .expected = .e0260_invalid_or_retired_control_label },
        .{
            .src = "fn old_at(opt: i32?) { match opt { whole @ .Some(v) => { _ = (whole, v); }, _ => {} } }\n",
            .expected = .e0261_retired_at_pattern_binding,
        },
        .{ .src = "fn old_if_guard(val: i32): i32 { match val { x if x > 0 => x, _ => 0 } }\n", .expected = .e0262_retired_if_match_guard },
        .{
            .src = "fn old_let_else(opt: i32?): i32 { let .Some(v) = opt else { return 0; }; return v; }\n",
            .expected = .e0263_retired_let_else_stmt,
        },
        .{ .src = "fn old_pipe(val: i32): i32 { return val |> double(); }\n", .expected = .e0264_retired_pipeline_operator },
        .{
            .src = "fn dup_rest(items: &[i32]) { match items { [..a, ..b] => { _ = (a, b); }, _ => {} } }\n",
            .expected = .e0458_invalid_range_or_rest_pattern,
        },
        .{ .src = "fn bad_err_cap(res: i32 ! str): i32 { return res catch |&mut err| 0; }\n", .expected = .e0459_invalid_error_capture_or_for_own },
        .{ .src = "fn bad_errdefer_cap() { errdefer |var err| _ = err; }\n", .expected = .e0459_invalid_error_capture_or_for_own },
        .{ .src = "fn bad_for_own(items: Vec[i32]) { for own elem in items { _ = elem; } }\n", .expected = .e0459_invalid_error_capture_or_for_own },
    };

    for (retired_11_4a_cases, 0..) |case_item, case_idx| {
        sink.resetRetainingCapacity();
        _ = try parseSource(
            case_item.src,
            FileId.fromInt(@intCast(300 + case_idx)),
            &tok_buf,
            &cst,
            &ast,
            &sink,
            &interner,
        );
        try verifyCstAndAstInvariants(allocator, case_item.src, &tok_buf, &cst, &ast);
        var matched_expected = false;
        for (sink.asSlice()) |diag_item| {
            if (diag_item.code == case_item.expected) matched_expected = true;
        }
        if (!matched_expected) {
            std.debug.print("Missing expected diagnostic {s} on case #{d}: {s}\n", .{
                @tagName(case_item.expected),
                case_idx,
                case_item.src,
            });
        }
        try std.testing.expect(matched_expected);
    }
}

test "test_phase11_4b_modal_casts_bounds_bit_field_tuple_struct_subscript_extern_and_sw035" {
    const allocator = std.testing.allocator;
    var interner = try StringInterner.init(allocator);
    defer interner.deinit();
    var tok_buf = TokenBuffer.init(allocator);
    defer tok_buf.deinit();
    var cst = LosslessCstArena.init(allocator);
    defer cst.deinit();
    var ast = AstArena.init(allocator);
    defer ast.deinit();
    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();

    // [1] Positive `Phase 11.4b` canonical showcase (`0` errors, `0` warnings):
    const canonical_11_4b_src =
        \\@repr(transparent)
        \\pub struct WatchId(pub(pkg) u32);
        \\
        \\pub struct EmptyMarker();
        \\
        \\pub enum Opcode: u8[4] {
        \\    Nop = 0,
        \\    Add = 1,
        \\}
        \\
        \\pub bit_field PacketHdr: u16 {
        \\    pub is_valid: bool,
        \\    pub op: Opcode,
        \\    pub len_bits: u8[7],
        \\    _: 4 = 0b1010,
        \\}
        \\
        \\pub extern "C" {
        \\    @trusted pub let c_max_fds: i32;
        \\    pub var c_errno_slot: i32;
        \\}
        \\
        \\pub trait Stream[Self.Item: Copy & Equatable] {
        \\    type Item;
        \\    fn poll_next[Self: Sized](&mut self): Self.Item?;
        \\}
        \\
        \\pub struct Grid {
        \\    pub cells: [i32; 4],
        \\}
        \\
        \\impl Grid {
        \\    pub subscript(idx: usize): &i32 {
        \\        & => &self.cells[idx],
        \\        &mut => &mut self.cells[idx],
        \\    }
        \\}
        \\
        \\pub fn exercise_11_4b[
        \\    Key: Equatable & Hash,
        \\    Iter: Iterator[Item = Key, State: Copy | Clone],
        \\    Iter.Item: Display,
        \\](
        \\    writer: &mut dyn (Write & Flush),
        \\    reader: &dyn Read,
        \\    raw_val: i64,
        \\    comptime meta_id: MetaTypeId,
        \\): u16? {
        \\    type LocalReified = @Type(meta_id);
        \\    let widened = 42_u8 as u32;
        \\    let wrapped = raw_val as% u32;
        \\    let clamped = raw_val as| u16;
        \\    let checked = (raw_val as? u16)?;
        \\    let null_ptr: *mut u8 = .null;
        \\    let explicit_null = (*mut u8).null;
        \\    let forged_ptr = (*u8).from_addr(widened as usize);
        \\    let assoc_call = (@Type(meta_id)).default();
        \\    let chain_ok = (step := raw_val + 1) > 0 and step < 100;
        \\    let call_ok = pair_sum((first := 10), first + 5);
        \\    let tup_ok = ((seed := 3), seed * 2);
        \\    let arr_ok = [(base := 7), base + 1];
        \\    let match_ok = match (scrut := raw_val) {
        \\        val where (doubled := val * 2) > 0 => doubled + scrut,
        \\        _ => 0,
        \\    };
        \\    let msg = f"{label: str := "a}b"}:{var tag: str := "x:y":>6}:{(inline_n := 4) + inline_n}";
        \\    _ = (writer, reader, wrapped, clamped, null_ptr, explicit_null, forged_ptr, assoc_call);
        \\    _ = (chain_ok, call_ok, tup_ok, arr_ok, match_ok, msg);
        \\    return .Some(checked);
        \\}
    ;

    _ = try parseSource(canonical_11_4b_src, FileId.fromInt(400), &tok_buf, &cst, &ast, &sink, &interner);
    try std.testing.expectEqual(@as(u32, 0), sink.error_count);
    try std.testing.expectEqual(@as(u32, 0), sink.warning_count);
    try verifyCstAndAstInvariants(allocator, canonical_11_4b_src, &tok_buf, &cst, &ast);

    var saw_cast_modes: [4]bool = @splat(false);
    var saw_tuple_struct = false;
    var saw_bit_field_subwidth = false;
    var saw_assoc_type_arg = false;
    var saw_reified_type = false;
    var saw_dyn_mode_type = false;
    for (0..ast.countNodes()) |idx| {
        const nid = NodeIndex.fromInt(@intCast(idx));
        const node = ast.getNode(nid);
        switch (node.tag) {
            .cast_expr => {
                saw_cast_modes[@intFromEnum(ast.getCastMode(&tok_buf, nid))] = true;
                try std.testing.expectEqual(TokenKind.kw_as, tok_buf.getToken(ast.getCastAsToken(&tok_buf, nid)).kind);
            },
            .struct_decl => {
                if (ast.isTupleStructDecl(nid)) saw_tuple_struct = true;
                if (!node.main_token.isNone() and tok_buf.getToken(node.main_token).kind == .kw_bit_field) {
                    try std.testing.expectEqual(@as(usize, 4), ast.getBitFieldMemberCount(nid));
                    try std.testing.expect(ast.getBitFieldMember(nid, 3).isPadding(&tok_buf));
                }
            },
            .bit_field_subwidth_type => saw_bit_field_subwidth = true,
            .assoc_type_arg => saw_assoc_type_arg = true,
            .reified_type => saw_reified_type = true,
            .mode_type => {
                if (!node.main_token.isNone() and std.mem.eql(u8, tok_buf.getLexeme(canonical_11_4b_src, node.main_token), "dyn")) {
                    saw_dyn_mode_type = true;
                }
            },
            else => {},
        }
    }
    for (saw_cast_modes) |seen_mode| try std.testing.expect(seen_mode);
    try std.testing.expect(saw_tuple_struct);
    try std.testing.expect(saw_bit_field_subwidth);
    try std.testing.expect(saw_assoc_type_arg);
    try std.testing.expect(saw_reified_type);
    try std.testing.expect(saw_dyn_mode_type);

    // [2] Verify `__cx_interp__` and `parseFmtHoleExpr` bare top-level `:=` hole sub-parsing:
    const interp_wrapper_src = "fn __cx_interp__() {\nvar label: str := \"a}b\"\n}\n";
    sink.resetRetainingCapacity();
    _ = try parseSource(interp_wrapper_src, FileId.fromInt(401), &tok_buf, &cst, &ast, &sink, &interner);
    try std.testing.expectEqual(@as(u32, 0), sink.error_count);

    // [3] Verify all `Phase 11.4b` retired/malformed syntax diagnostics (`E0255`–`E0259`, `E0454`, `SW-035` `E0215`):
    const negative_11_4b_cases = [_]struct { src: []const u8, expected: DiagnosticCode }{
        .{ .src = "fn c1(val: i32): u8 { return val as % u8; }\n", .expected = .e0255_invalid_modal_cast_syntax },
        .{ .src = "fn c2(val: i32): u8 { return val as | u8; }\n", .expected = .e0255_invalid_modal_cast_syntax },
        .{ .src = "fn c3(val: i32): u8? { return val as ? u8; }\n", .expected = .e0255_invalid_modal_cast_syntax },
        .{ .src = "fn c4(val: i32): u8 { return val as! u8; }\n", .expected = .e0255_invalid_modal_cast_syntax },
        .{ .src = "fn c5(val: i32): u16? { return val as? u16?; }\n", .expected = .e0255_invalid_modal_cast_syntax },
        .{ .src = "fn b1[T: Copy + Clone](val: T) { _ = val; }\n", .expected = .e0256_retired_bound_or_where_syntax },
        .{ .src = "fn b2[T](val: T) where T: Copy { _ = val; }\n", .expected = .e0256_retired_bound_or_where_syntax },
        .{ .src = "type Port = u16 is 1..=1024;\n", .expected = .e0256_retired_bound_or_where_syntax },
        .{ .src = "bit_field Reg: u8 { flag: bool | 1, mode: u8 | 3 }\n", .expected = .e0257_retired_soa_syntax },
        .{ .src = "type UserId = distinct u64;\n", .expected = .e0258_retired_distinct_or_tilde_syntax },
        .{ .src = "fn u1[T: ~u32](val: T) { _ = val; }\n", .expected = .e0258_retired_distinct_or_tilde_syntax },
        .{
            .src = "struct Buf { data: [i32; 2] }\nimpl Buf { pub subscript(i: usize): &i32 { let { yield &self.data[i]; } } }\n",
            .expected = .e0259_retired_subscript_or_extern_static,
        },
        .{ .src = "extern \"C\" { static mut c_errno: i32; }\n", .expected = .e0259_retired_subscript_or_extern_static },
        .{ .src = "static GLOBAL_COUNT: i32 = 0;\n", .expected = .e0259_retired_subscript_or_extern_static },
        .{ .src = "fn p1(item: &any Display) { _ = item; }\n", .expected = .e0454_invalid_dyn_existential },
        .{ .src = "fn w1(flag: bool): bool { return flag or (val := 1) > 0; }\n", .expected = .e0215_invalid_walrus_position },
        .{ .src = "fn w2(): bool { return not ((val := 1) > 0); }\n", .expected = .e0215_invalid_walrus_position },
        .{ .src = "fn w3(opt: i32?): bool { return (cur := opt) is not .Some(_); }\n", .expected = .e0215_invalid_walrus_position },
        .{ .src = "fn w4(cond: bool) { foo(if cond => (val := 1) else 2, val); }\n", .expected = .e0215_invalid_walrus_position },
    };

    for (negative_11_4b_cases, 0..) |case_item, case_idx| {
        sink.resetRetainingCapacity();
        _ = try parseSource(
            case_item.src,
            FileId.fromInt(@intCast(420 + case_idx)),
            &tok_buf,
            &cst,
            &ast,
            &sink,
            &interner,
        );
        try verifyCstAndAstInvariants(allocator, case_item.src, &tok_buf, &cst, &ast);
        var matched_expected = false;
        for (sink.asSlice()) |diag_item| {
            if (diag_item.code == case_item.expected) matched_expected = true;
        }
        if (!matched_expected) {
            std.debug.print("Missing expected diagnostic {s} on 11.4b case #{d}: {s}\n", .{
                @tagName(case_item.expected),
                case_idx,
                case_item.src,
            });
        }
        try std.testing.expect(matched_expected);
    }
}
