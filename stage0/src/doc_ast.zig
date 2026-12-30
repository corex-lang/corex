//! Structured `/|` & `/#` Zero-Copy Docstring Arena, Sub-Scanner & CST Normalizer
//!
//! Scans raw inter-token trivia gaps in `source` in a single non-backtracking pass (`DR-27` §2.1,
//! `DR-29` `ADR-29C`) to populate compact 32-bit-indexed zero-padding tables (`DocBlock` `32 B`,
//! `DocLineSpan` `12 B`, SoA `DocEntry` `24 B`, `DocLinkSpan` `16 B`) with zero string copies.
//!
//! Also provides bidirectional virtual-to-source byte mapping ($\Phi_B$ / $\Phi_B^{-1}$), zero-false-positive
//! intra-doc `[SymbolPath]` scanning, and the reusable 5-step CST-pure `/|` normalizer shared
//! between `W0215` (`doc_check.zig`) and `corex fmt` (`fmt_engine.zig`).

const std = @import("std");
const mem_foundation = @import("mem_foundation.zig");
const syntax_arenas = @import("syntax_arenas.zig");
const lexer = @import("lexer.zig");
const lint_filter = @import("lint_filter.zig");

pub const FileId = mem_foundation.FileId;
pub const Span = mem_foundation.Span;
pub const TokenIndex = mem_foundation.TokenIndex;
pub const CstNodeIndex = mem_foundation.CstNodeIndex;
pub const NodeIndex = mem_foundation.NodeIndex;
pub const TokenKind = syntax_arenas.TokenKind;
pub const CstNodeKind = syntax_arenas.CstNodeKind;
pub const TokenRecord = syntax_arenas.TokenRecord;
pub const TokenBuffer = syntax_arenas.TokenBuffer;
pub const LosslessCstArena = syntax_arenas.LosslessCstArena;
pub const AstArena = syntax_arenas.AstArena;

// ---------------------------------------- TYPES ----------------------------------------

/// Strongly typed 32-bit handle indexing `DocAst.blocks` (`0xFFFF_FFFF` = `.none`).
pub const DocBlockId = enum(u32) {
    /// Sentinel representing an absent docstring block.
    none = 0xFFFF_FFFF,
    _,

    /// Wraps a raw 32-bit unsigned index into a `DocBlockId`.
    pub inline fn fromInt(raw_val: u32) DocBlockId {
        return @fromBackingInt(@intCast(raw_val));
    }

    /// Extracts the underlying 32-bit integer index of `self`.
    pub inline fn asInt(self: DocBlockId) u32 {
        return @backingInt(self);
    }

    /// Returns `true` when `self` equals `.none`.
    pub inline fn isNone(self: DocBlockId) bool {
        return self == .none;
    }
};

/// 1-byte bit-packed line classification flags on `DocLineSpan`.
pub const DocLineFlags = packed struct(u8) {
    /// `true` for file-top `/#` module docstring lines (`false` for `/|` item doc lines).
    is_module_doc: bool = false,
    /// `true` when this line lies inside a CommonMark fenced code block (```` ``` ```` or `~~~`).
    in_code_fence: bool = false,
    /// `true` when this line is the opening or closing CommonMark fence delimiter itself.
    is_fence_delimiter: bool = false,
    /// `true` when this line ends with an inline `// corex check:` directive outside code fences.
    has_trailing_check_directive: bool = false,
    /// `true` when the stripped docstring content on this line contains no non-whitespace bytes.
    is_blank: bool = false,
    /// Reserved zero padding (`0`).
    _reserved: u3 = 0,
};

/// 12-byte zero-padding physical docstring line descriptor mapping virtual offsets to `source`.
pub const DocLineSpan = extern struct {
    /// Exact byte offset of `'/'` (`"/|"` or `"/#"`) in `source` after leading indentation spaces.
    raw_start_byte: u32,
    /// Cumulative byte offset of this line's stripped content in the block's `\n`-joined virtual stream.
    virtual_start_byte: u32,
    /// Prefix byte width (`3` for `"/| "` or `"/# "`, `2` for bare `"/|"` or `"/#"`).
    prefix_byte_len: u8,
    /// Bit-packed line state flags.
    flags: DocLineFlags,
    /// Stripped content byte length (excluding `\r`, `\n`, trailing spaces, and trailing `// corex check:`).
    content_byte_len: u16,

    /// Returns the exact byte offset in `source` where stripped content begins (`raw_start_byte + prefix_byte_len`).
    pub inline fn contentStartByte(self: DocLineSpan) u32 {
        return self.raw_start_byte + @as(u32, self.prefix_byte_len);
    }

    /// Returns the exclusive ending byte offset in `source` of the stripped content on this line.
    pub inline fn contentEndByte(self: DocLineSpan) u32 {
        return self.raw_start_byte + @as(u32, self.prefix_byte_len) + @as(u32, self.content_byte_len);
    }

    /// Returns the exclusive virtual byte offset of this line's stripped content inside its `DocBlock`.
    pub inline fn virtualEndByte(self: DocLineSpan) u32 {
        return self.virtual_start_byte + @as(u32, self.content_byte_len);
    }
};

/// Canonical structured `/|` contract entry classification (`DR-27` §2.1, `DR-29` `ADR-29C` & `Phase 11.4h`).
pub const DocEntryKind = enum(u8) {
    /// Parameter or generic parameter contract (`/| : name: …` or `/| : T: …`).
    param = 0,
    /// Return value contract (`/| = …`, or recovered legacy `/| => …` / `/| -> …`).
    returns = 1,
    /// Fallible `T!E` error variant condition (`/| ! Variant: …` or `/| ! Outer.Inner: …`).
    error_variant = 2,
    /// Optional `T?` `.None` return condition (`/| ? …`).
    option_none = 3,
    /// Caller safety precondition contract (`/| unsafe: …`).
    unsafe_contract = 4,
    /// Recovered foreign JSDoc/Doxygen/JavaDoc `@tag` entry (`@param`, `@returns`, `@throws`, `@safety`).
    foreign_tag_recovery = 5,
};

/// Legacy or foreign docstring sigil recovery tag (`W0215` & `corex fmt` auto-canonicalization).
pub const ForeignRecoveryKind = enum(u8) {
    /// Canonical CoreX sigil (`:`, `=`, `!`, `?`, `unsafe:`).
    none = 0,
    /// Legacy pre-`DR-29` thin-arrow return sigil (`/| -> …`, auto-rewritten to `/| = …`).
    legacy_arrow_returns = 1,
    /// Foreign `@param` / `@arg` / `@argument` tag (auto-rewritten to `/| : name: …`).
    at_param = 2,
    /// Foreign `@returns` / `@return` tag (auto-rewritten to `/| = …`).
    at_returns = 3,
    /// Foreign `@throws` / `@exception` / `@raises` tag (auto-rewritten to `/| ! Variant: …` when named).
    at_throws = 4,
    /// Foreign `@safety` tag (auto-rewritten to `/| unsafe: …`).
    at_safety = 5,
    /// Any other recognized foreign `@tag` (`@brief`, `@details`, `@note`, `@see`, `@since`).
    other_foreign_tag = 6,
    /// Legacy `DR-29` fat-arrow return sigil (`/| => …`, auto-rewritten to `/| = …`).
    legacy_fat_arrow_returns = 7,
};

/// 1-byte bit-packed flags on `DocEntry`.
pub const DocEntryFlags = packed struct(u8) {
    /// `true` when redundant pre-colon type/default syntax appeared (`: x (T):`, `: {T} x:`, `: x (= def):`).
    has_pasted_type_syntax: bool = false,
    /// `true` when `! Outer.Inner:` uses a dotted multi-segment error variant path.
    is_qualified_error_path: bool = false,
    /// `true` when `: T:` begins with an ASCII uppercase letter (`PascalCase` / `SCREAMING_SNAKE_CASE` generic).
    is_generic_param: bool = false,
    /// Reserved zero padding (`0`).
    _reserved: u5 = 0,
};

/// 24-byte zero-padding structured `/|` contract entry stored in `std.MultiArrayList(DocEntry)` SoA columns.
pub const DocEntry = extern struct {
    /// Exact source byte offset of the entry sigil (`:`, `=`, `=>`, `->`, `!`, `?`, `unsafe:`, or `@tag`).
    sigil_start_byte: u32,
    /// Exact source byte offset immediately after the entry header (closing `:`, `=`, `=>`, `->`, `?`, or `@tag [name]`).
    header_end_byte: u32,
    /// Exact source byte offset of the parameter or error-variant identifier/path (`0` when targetless).
    name_start_byte: u32,
    /// UTF-8 byte length of the parameter or error-variant identifier/path (`0` when targetless).
    name_byte_len: u16,
    /// 0-based line offset relative to `DocBlock.first_line` where this entry starts.
    first_line_rel: u16,
    /// Number of consecutive `DocLineSpan` rows belonging to this entry (`>= 1`, including `+2`-space continuations).
    entry_line_count: u16,
    /// Byte length of redundant pre-colon `(T)` / `{T}` / `(= def)` syntax when `flags.has_pasted_type_syntax`.
    pasted_type_byte_len: u16,
    /// Canonical or recovered structured entry kind.
    kind: DocEntryKind,
    /// Legacy/foreign recovery discriminator.
    recovery: ForeignRecoveryKind,
    /// Bit-packed entry metadata flags.
    flags: DocEntryFlags,
    /// Byte length of the leading sigil token (`1` for `:`, `=`, `!`, `?`; `2` for `=>`, `->`; `7` for `unsafe:`).
    sigil_byte_len: u8,

    /// Extracts the parameter or error-variant target slice from `source` (`""` when targetless).
    pub inline fn nameSlice(self: DocEntry, source: []const u8) []const u8 {
        if (self.name_byte_len == 0) return "";
        const start_idx: usize = @min(@as(usize, self.name_start_byte), source.len);
        const end_idx: usize = @min(start_idx + @as(usize, self.name_byte_len), source.len);
        return source[start_idx..end_idx];
    }
};

/// 2-byte bit-packed classification metadata for an intra-doc `[SymbolPath]` link.
pub const DocLinkMeta = packed struct(u16) {
    /// Clamped count (`1..15`) of dot-separated symbol segments (`1` for module-only `[cx/fs]`; `0` only on default init).
    segment_count: u4 = 0,
    /// `true` when written with inner backtick delimiters (`` [`SymbolPath`] ``).
    has_inner_backticks: bool = false,
    /// `true` when the symbol path is `Self` or begins with `Self.`.
    starts_with_self: bool = false,
    /// `true` when the target carries a slash-separated module prefix (`[cx/fs.File]`, `[./fs.File]`).
    has_slash_module: bool = false,
    /// Reserved zero padding (`0`).
    _reserved: u9 = 0,
};

/// 16-byte zero-padding intra-doc symbol link (`[SymbolPath]` or `` [`SymbolPath`] ``).
pub const DocLinkSpan = extern struct {
    /// Exact source byte offset of the opening `'['` delimiter.
    raw_open_bracket_byte: u32,
    /// Exact source byte offset of the inner `SymbolPath` (excluding `'['` and optional `` '`' ``).
    target_start_byte: u32,
    /// Total byte length from opening `'['` through closing `']'` inclusive.
    raw_total_byte_len: u16,
    /// UTF-8 byte length of the inner `SymbolPath` target.
    target_byte_len: u16,
    /// Bit-packed link metadata.
    meta: DocLinkMeta,
    /// 0-based line offset relative to `DocBlock.first_line`.
    line_rel: u16,

    /// Extracts the inner `SymbolPath` target slice from `source`.
    pub inline fn targetSlice(self: DocLinkSpan, source: []const u8) []const u8 {
        const start_idx: usize = @min(@as(usize, self.target_start_byte), source.len);
        const end_idx: usize = @min(start_idx + @as(usize, self.target_byte_len), source.len);
        return source[start_idx..end_idx];
    }
};

/// 2-byte bit-packed block classification, order, directive-firewall, and saturation flags on `DocBlock`.
pub const DocBlockFlags = packed struct(u16) {
    /// `true` for the file-top `/#` module docstring block (`attached_cst == .none`).
    is_module_doc: bool = false,
    /// `true` when entries/prose violate canonical ordering, spacing, or sigil spelling (`W0215`).
    has_non_canonical_order: bool = false,
    /// `true` when at least one line in this block ends with an inline `// corex check:` directive.
    has_trailing_check_directive: bool = false,
    /// `true` when any `u16` length/count in this block hit `0xFFFF` saturation (skips auto-rewrites).
    has_u16_saturation: bool = false,
    /// Reserved zero padding (`0`).
    _reserved: u12 = 0,
};

/// 32-byte zero-padding docstring block descriptor attached to a `CstNodeIndex` (or `.none` for `/#`).
pub const DocBlock = extern struct {
    /// Attached documentable `CstNodeIndex` (`.none` for `module_doc_block`).
    attached_cst: CstNodeIndex,
    /// Starting index into `DocAst.lines`.
    first_line: u32,
    /// Starting index into `DocAst.entries`.
    first_entry: u32,
    /// Starting index into `DocAst.links`.
    first_link: u32,
    /// Exclusive virtual byte offset where the opening Summary paragraph ends (`0` if empty).
    summary_virtual_end: u32,
    /// Exclusive virtual byte offset where free-form Summary + Details prose ends (`0` if empty).
    prose_virtual_end: u32,
    /// Clamped `u16` count of `DocLineSpan` rows belonging to this block.
    line_count: u16,
    /// Clamped `u16` count of `DocEntry` rows belonging to this block.
    entry_count: u16,
    /// Clamped `u16` count of `DocLinkSpan` rows belonging to this block.
    link_count: u16,
    /// Bit-packed block metadata and `u16` saturation guard flags.
    flags: DocBlockFlags,
};

/// Inline-first parameter name list extracting CST signature order with `0` heap allocations for `<= 32` params.
pub const CstDocSignatureOrder = struct {
    /// Inline buffer for up to `32` generic `[T, const N: usize]` parameter names.
    inline_generics: [32][]const u8 = undefined,
    /// Number of generic parameter names stored in `inline_generics` (`0..32`).
    inline_generics_len: usize = 0,
    /// Overflow generic parameter names when an item exceeds `32` generic parameters.
    overflow_generics: std.ArrayListUnmanaged([]const u8) = .empty,
    /// Inline buffer for up to `32` value parameter names (excluding `self`, `/`, `*`, `...`).
    inline_values: [32][]const u8 = undefined,
    /// Number of value parameter names stored in `inline_values` (`0..32`).
    inline_values_len: usize = 0,
    /// Overflow value parameter names when a callable exceeds `32` value parameters.
    overflow_values: std.ArrayListUnmanaged([]const u8) = .empty,

    /// Releases any overflow slices back to `allocator`.
    pub fn deinit(self: *CstDocSignatureOrder, allocator: std.mem.Allocator) void {
        self.overflow_generics.deinit(allocator);
        self.overflow_values.deinit(allocator);
    }

    /// Appends a generic parameter name slice.
    pub fn appendGeneric(
        self: *CstDocSignatureOrder,
        allocator: std.mem.Allocator,
        name_text: []const u8,
    ) !void {
        if (name_text.len == 0) return;
        if (self.overflow_generics.items.len == 0 and self.inline_generics_len < self.inline_generics.len) {
            self.inline_generics[self.inline_generics_len] = name_text;
            self.inline_generics_len += 1;
            return;
        }
        if (self.overflow_generics.items.len == 0) {
            try self.overflow_generics.appendSlice(allocator, self.inline_generics[0..self.inline_generics_len]);
        }
        try self.overflow_generics.append(allocator, name_text);
    }

    /// Appends a non-`self` value parameter name slice.
    pub fn appendValue(
        self: *CstDocSignatureOrder,
        allocator: std.mem.Allocator,
        name_text: []const u8,
    ) !void {
        if (name_text.len == 0 or std.mem.eql(u8, name_text, "self")) return;
        if (self.overflow_values.items.len == 0 and self.inline_values_len < self.inline_values.len) {
            self.inline_values[self.inline_values_len] = name_text;
            self.inline_values_len += 1;
            return;
        }
        if (self.overflow_values.items.len == 0) {
            try self.overflow_values.appendSlice(allocator, self.inline_values[0..self.inline_values_len]);
        }
        try self.overflow_values.append(allocator, name_text);
    }

    /// Returns the borrowed slice of generic parameter names in declaration order.
    pub inline fn genericParams(self: *const CstDocSignatureOrder) []const []const u8 {
        if (self.overflow_generics.items.len > 0) return self.overflow_generics.items;
        return self.inline_generics[0..self.inline_generics_len];
    }

    /// Returns the borrowed slice of value parameter names in declaration order.
    pub inline fn valueParams(self: *const CstDocSignatureOrder) []const []const u8 {
        if (self.overflow_values.items.len > 0) return self.overflow_values.items;
        return self.inline_values[0..self.inline_values_len];
    }

    /// Finds the 0-based declaration index of `param_name` in `genericParams()`, or `null` if unmatched.
    pub fn findGenericIndex(self: *const CstDocSignatureOrder, param_name: []const u8) ?usize {
        for (self.genericParams(), 0..) |cand_name, i| {
            if (std.mem.eql(u8, cand_name, param_name)) return i;
        }
        return null;
    }

    /// Finds the 0-based declaration index of `param_name` in `valueParams()`, or `null` if unmatched.
    pub fn findValueIndex(self: *const CstDocSignatureOrder, param_name: []const u8) ?usize {
        for (self.valueParams(), 0..) |cand_name, i| {
            if (std.mem.eql(u8, cand_name, param_name)) return i;
        }
        return null;
    }
};

/// Per-entry semantic fix overlay supplied by `doc_check.zig` for 1-pass `TransactionalPatcher` fix fusion.
pub const EntryPatchOverlay = struct {
    /// 0-based entry index relative to `DocBlock.first_entry`.
    entry_rel_idx: u16,
    /// Optional canonical rename for `: param:` (`W0415`) or `! Variant:` (`W0214` / `W0418`).
    override_name: ?[]const u8 = null,
    /// When `true`, strips pre-colon `(T)` / `{T}` / `(= def)` pasted type syntax (`W0214`).
    strip_pasted_type: bool = false,
    /// Source byte offset (`>= entry.header_end_byte`) where post-sigil `<T> - ` stripping ends (`0` = none).
    body_trim_start_byte: u32 = 0,
    /// Optional semantic `(outer_ord << 16) | inner_ord` key for `W0419` error-variant permutation.
    error_variant_order_key: ?u32 = null,
};

/// Raw source-byte link target rename supplied by `doc_check.zig` (`W0421`) for 1-pass fix fusion.
pub const LinkPatchOverlay = struct {
    /// Exact start byte in `source` (`link.target_start_byte`).
    start_byte: u32,
    /// Exact exclusive end byte in `source` (`link.target_start_byte + link.target_byte_len`).
    end_byte: u32,
    /// Replacement symbol path text.
    replacement: []const u8,
};

/// Optional formatting configuration for `formatNormalizedDocBlock`.
pub const DocFormatOptions = struct {
    /// Target leading space indentation (`null` auto-detects from line 0 / attached CST token).
    indent_spaces: ?usize = null,
    /// Maximum Unicode codepoint width per formatted line (`150` by default).
    max_cols: usize = MAX_DOC_COLS,
    /// Per-entry semantic fix overlays for `W0214`/`W0415`/`W0418`/`W0419` fusion (`&.{}` in CST-pure `corex fmt`).
    entry_overlays: []const EntryPatchOverlay = &.{},
    /// Raw link target renames for `W0421` fusion (`&.{}` in CST-pure `corex fmt`).
    link_overlays: []const LinkPatchOverlay = &.{},
};

/// Raw comment line record collected while sub-scanning inter-token trivia gaps.
const RawGapComment = struct {
    /// Comment classification (`.module_doc`, `.outer_doc`, `.ordinary`).
    kind: enum(u8) {
        module_doc,
        outer_doc,
        ordinary,
    },
    /// Exact byte offset of `'/'` in `source`.
    start_byte: u32,
    /// Exclusive byte offset before `\r` or `\n` in `source`.
    end_byte: u32,
    /// Count of line breaks immediately following this comment before the next comment or token.
    newlines_after: u32,
};

/// Parsed structured entry header returned by `tryParseDocEntryHeader`.
const ParsedEntryHeader = struct {
    /// Raw byte offset of the entry sigil (`:`, `=`, `=>`, `->`, `!`, `?`, `unsafe:`, or `@tag`).
    sigil_start_byte: u32,
    /// Raw byte offset immediately after the entry header delimiter (before description prose).
    header_end_byte: u32,
    /// Raw byte offset of `<Ident>` or `<ErrorPath>` (`0` when unnamed).
    name_start_byte: u32 = 0,
    /// UTF-8 byte length of `<Ident>` or `<ErrorPath>`.
    name_byte_len: u16 = 0,
    /// UTF-8 byte length of any pasted `: T` or `= default` annotation inside `: name: T:`.
    pasted_type_byte_len: u16 = 0,
    /// Classified structured entry kind.
    kind: DocEntryKind,
    /// Foreign doc-tag recovery classification when `kind == .foreign_tag_recovery`.
    recovery: ForeignRecoveryKind = .none,
    /// Packed header metadata flags.
    flags: DocEntryFlags = .{},
    /// UTF-8 byte length of the leading sigil token itself.
    sigil_byte_len: u8,
};

/// Sort key record ordering structured `/|` entries in Step 3 of `formatNormalizedDocBlock`.
const SortableEntry = struct {
    /// Original 0-based index relative to `block.first_entry`.
    entry_rel_idx: u16,
    /// Canonical section rank (`0 = generic param`, `1 = value param`, `2 = returns`, `3 = error`, `4 = none`, `5 = unsafe`, `6 = other`).
    section_rank: u8,
    /// `0` when matched to CST signature or semantic error enum order; `1` when unmatched/fallback.
    match_tier: u8,
    /// Signature parameter ordinal, semantic `(outer_ord << 16) | inner_ord`, or original `entry_rel_idx`.
    order_key: u32,
};

// --------------------------------------- CONSTS ----------------------------------------

/// Canonical `+2`-space hanging continuation indent after `"/| "` inside structured `/|` entries (`"/|   "`).
pub const DOC_ENTRY_CONT_SPACES: usize = 2;

/// Canonical CoreX maximum docstring line width in Unicode codepoints (`docs/SKILL.md` §1.2).
pub const MAX_DOC_COLS: usize = 150;

/// Static $O(1)$ lookup table of CoreX primitive type names excluded from unbackticked `[prim]` link scanning.
const PRIMITIVE_SLICE_NAME_MAP = std.StaticStringMap(void).initComptime(.{
    .{ "bool", {} },
    .{ "char", {} },
    .{ "f32", {} },
    .{ "f64", {} },
    .{ "i128", {} },
    .{ "i16", {} },
    .{ "i32", {} },
    .{ "i64", {} },
    .{ "i8", {} },
    .{ "isize", {} },
    .{ "never", {} },
    .{ "opaque", {} },
    .{ "str", {} },
    .{ "u128", {} },
    .{ "u16", {} },
    .{ "u32", {} },
    .{ "u64", {} },
    .{ "u8", {} },
    .{ "unit", {} },
    .{ "usize", {} },
});

/// Static $O(1)$ lookup table of foreign JSDoc/Doxygen/JavaDoc `@tag` names recovered for `W0215` rewriting.
const FOREIGN_DOC_TAG_MAP = std.StaticStringMap(ForeignRecoveryKind).initComptime(.{
    .{ "arg", .at_param },
    .{ "argument", .at_param },
    .{ "author", .other_foreign_tag },
    .{ "brief", .other_foreign_tag },
    .{ "details", .other_foreign_tag },
    .{ "exception", .at_throws },
    .{ "note", .other_foreign_tag },
    .{ "param", .at_param },
    .{ "post", .other_foreign_tag },
    .{ "pre", .other_foreign_tag },
    .{ "raise", .at_throws },
    .{ "raises", .at_throws },
    .{ "return", .at_returns },
    .{ "returns", .at_returns },
    .{ "safety", .at_safety },
    .{ "see", .other_foreign_tag },
    .{ "since", .other_foreign_tag },
    .{ "throws", .at_throws },
    .{ "version", .other_foreign_tag },
});

comptime {
    std.debug.assert(@sizeOf(DocBlockId) == 4);
    std.debug.assert(@alignOf(DocBlockId) == 4);
    std.debug.assert(@sizeOf(DocLineFlags) == 1);
    std.debug.assert(@sizeOf(DocLineSpan) == 12);
    std.debug.assert(@alignOf(DocLineSpan) == 4);
    std.debug.assert(@sizeOf(DocEntryKind) == 1);
    std.debug.assert(@sizeOf(ForeignRecoveryKind) == 1);
    std.debug.assert(@sizeOf(DocEntryFlags) == 1);
    std.debug.assert(@sizeOf(DocEntry) == 24);
    std.debug.assert(@alignOf(DocEntry) == 4);
    std.debug.assert(@sizeOf(DocLinkMeta) == 2);
    std.debug.assert(@sizeOf(DocLinkSpan) == 16);
    std.debug.assert(@alignOf(DocLinkSpan) == 4);
    std.debug.assert(@sizeOf(DocBlockFlags) == 2);
    std.debug.assert(@sizeOf(DocBlock) == 32);
    std.debug.assert(@alignOf(DocBlock) == 4);
}

// -------------------------------------- INTERNALS --------------------------------------

/// Clamps `val` to `u16` (`0..0xFFFF`), setting `saturated.* = true` if `val >= 0xFFFF`.
inline fn clampU16WithSaturation(val: usize, saturated: *bool) u16 {
    if (val >= std.math.maxInt(u16)) {
        saturated.* = true;
        return std.math.maxInt(u16);
    }
    return @intCast(val);
}

/// Returns `true` when `record` is a zero-width synthesized carrier token in `TokenBuffer`.
inline fn isSynthesizedCarrierToken(record: TokenRecord) bool {
    return record.flags.is_synthesized and (record.kind == .invalid_token or record.byte_len == 0) and record.kind != .eof;
}

/// Skips a nested `/* … */` block comment inside `source[start_pos..limit_pos)`, recording whether a newline was crossed.
fn skipBlockCommentInGap(source: []const u8, start_pos: usize, limit_pos: usize, crossed_newline: *bool) usize {
    var cursor = start_pos + 2;
    var depth: u32 = 1;
    while (cursor < limit_pos and depth > 0) {
        const ch_byte = source[cursor];
        if (ch_byte == '\n' or ch_byte == '\r') {
            crossed_newline.* = true;
        }
        if (ch_byte == '/' and cursor + 1 < limit_pos and source[cursor + 1] == '*') {
            depth += 1;
            cursor += 2;
        } else if (ch_byte == '*' and cursor + 1 < limit_pos and source[cursor + 1] == '/') {
            depth -= 1;
            cursor += 2;
        } else {
            cursor += 1;
        }
    }
    return cursor;
}

/// Returns `true` if `ch_byte` can start a CoreX ASCII identifier (`[A-Za-z_]`).
inline fn isAsciiIdentStart(ch_byte: u8) bool {
    return std.ascii.isAlphabetic(ch_byte) or ch_byte == '_';
}

/// Returns `true` if `ch_byte` can continue a CoreX ASCII identifier (`[A-Za-z0-9_]`).
inline fn isAsciiIdentCont(ch_byte: u8) bool {
    return std.ascii.isAlphanumeric(ch_byte) or ch_byte == '_';
}

/// Returns `true` if `tok_kind` represents a source identifier token in `TokenBuffer`.
inline fn isIdentTokenKind(tok_kind: TokenKind) bool {
    return tok_kind.isIdentifier();
}

/// Counts leading ASCII `' '` spaces at the beginning of `text`.
inline fn countLeadingSpaces(text: []const u8) usize {
    var count: usize = 0;
    while (count < text.len and text[count] == ' ') : (count += 1) {}
    return count;
}

/// Scans balanced `open_ch..close_ch` on a single line starting at `open_pos`, returning the index of `close_ch`.
fn findBalancedCloseOnLine(text: []const u8, open_pos: usize, open_ch: u8, close_ch: u8) ?usize {
    if (open_pos >= text.len or text[open_pos] != open_ch) return null;
    var depth: u32 = 1;
    var cursor = open_pos + 1;
    while (cursor < text.len) : (cursor += 1) {
        if (text[cursor] == open_ch) {
            depth += 1;
        } else if (text[cursor] == close_ch) {
            depth -= 1;
            if (depth == 0) return cursor;
        }
    }
    return null;
}

/// Scans from `eq_pos` (`'='`) for a closing `':'` outside balanced `(...)`, `[...]`, `{...}`, `"..."`, `'...'`, and `` `...` ``.
fn findUnparenthesizedDefaultCloseColon(trimmed: []const u8, eq_pos: usize) ?usize {
    if (eq_pos >= trimmed.len or trimmed[eq_pos] != '=') return null;
    if (eq_pos + 1 < trimmed.len and (trimmed[eq_pos + 1] == '=' or trimmed[eq_pos + 1] == '>')) return null;

    var paren_depth: u32 = 0;
    var bracket_depth: u32 = 0;
    var brace_depth: u32 = 0;
    var cursor = eq_pos + 1;

    while (cursor < trimmed.len) {
        const ch_byte = trimmed[cursor];
        if (ch_byte == '"' or ch_byte == '\'') {
            const quote_ch = ch_byte;
            cursor += 1;
            var closed = false;
            while (cursor < trimmed.len) {
                if (trimmed[cursor] == '\\') {
                    cursor = @min(cursor + 2, trimmed.len);
                    continue;
                }
                if (trimmed[cursor] == quote_ch) {
                    cursor += 1;
                    closed = true;
                    break;
                }
                cursor += 1;
            }
            if (!closed) return null;
            continue;
        }
        if (ch_byte == '`') {
            var tick_len: usize = 0;
            while (cursor + tick_len < trimmed.len and trimmed[cursor + tick_len] == '`') : (tick_len += 1) {}
            var close_scan = cursor + tick_len;
            var matched_end: ?usize = null;
            while (close_scan < trimmed.len) {
                if (trimmed[close_scan] == '`') {
                    var close_ticks: usize = 0;
                    while (close_scan + close_ticks < trimmed.len and trimmed[close_scan + close_ticks] == '`') : (close_ticks += 1) {}
                    if (close_ticks == tick_len) {
                        matched_end = close_scan + close_ticks;
                        break;
                    }
                    close_scan += close_ticks;
                } else {
                    close_scan += 1;
                }
            }
            cursor = matched_end orelse return null;
            continue;
        }
        switch (ch_byte) {
            '(' => paren_depth += 1,
            ')' => {
                if (paren_depth == 0) return null;
                paren_depth -= 1;
            },
            '[' => bracket_depth += 1,
            ']' => {
                if (bracket_depth == 0) return null;
                bracket_depth -= 1;
            },
            '{' => brace_depth += 1,
            '}' => {
                if (brace_depth == 0) return null;
                brace_depth -= 1;
            },
            ':' => if (paren_depth == 0 and bracket_depth == 0 and brace_depth == 0) {
                if (cursor + 1 < trimmed.len and trimmed[cursor + 1] == ':') {
                    cursor += 2;
                    continue;
                }
                if (cursor + 1 == trimmed.len or trimmed[cursor + 1] == ' ' or trimmed[cursor + 1] == '\t') {
                    if (std.mem.trim(u8, trimmed[eq_pos + 1 .. cursor], " \t").len == 0) return null;
                    return cursor;
                }
                return null;
            },
            else => {},
        }
        cursor += 1;
    }
    return null;
}

/// Attempts `LL(1)` / `LL(2)` recognition of a structured `/|` or `/#` entry header on `trimmed` (`lead_spaces <= 3`).
fn tryParseDocEntryHeader(
    trimmed: []const u8,
    sigil_abs_byte: u32,
    saturated: *bool,
) ?ParsedEntryHeader {
    if (trimmed.len == 0) return null;

    // [1] `: name:`, `: {T} name:`, `: name (T):`, or `: name (= def):` parameter entry:
    if (trimmed[0] == ':') {
        if (trimmed.len >= 2 and trimmed[1] == ':') return null;
        var cursor: usize = 1;
        while (cursor < trimmed.len and (trimmed[cursor] == ' ' or trimmed[cursor] == '\t')) : (cursor += 1) {}
        if (cursor >= trimmed.len) return null;

        // Pre-name JSDoc `{Type}` recovery (`: {usize} count:`):
        if (trimmed[cursor] == '{') {
            const type_open = cursor;
            const type_close = findBalancedCloseOnLine(trimmed, type_open, '{', '}') orelse return null;
            cursor = type_close + 1;
            while (cursor < trimmed.len and (trimmed[cursor] == ' ' or trimmed[cursor] == '\t')) : (cursor += 1) {}
            const name_start = cursor;
            if (name_start >= trimmed.len or !isAsciiIdentStart(trimmed[name_start])) return null;
            while (cursor < trimmed.len and isAsciiIdentCont(trimmed[cursor])) : (cursor += 1) {}
            const name_end = cursor;
            while (cursor < trimmed.len and (trimmed[cursor] == ' ' or trimmed[cursor] == '\t')) : (cursor += 1) {}
            if (cursor >= trimmed.len or trimmed[cursor] != ':') return null;
            if (cursor + 1 < trimmed.len and trimmed[cursor + 1] == ':') return null;
            const name_slice = trimmed[name_start..name_end];
            return .{
                .sigil_start_byte = sigil_abs_byte,
                .header_end_byte = sigil_abs_byte + @as(u32, @intCast(cursor + 1)),
                .name_start_byte = sigil_abs_byte + @as(u32, @intCast(name_start)),
                .name_byte_len = clampU16WithSaturation(name_slice.len, saturated),
                .pasted_type_byte_len = clampU16WithSaturation((type_close + 1) - type_open, saturated),
                .kind = .param,
                .recovery = .none,
                .flags = .{
                    .has_pasted_type_syntax = true,
                    .is_generic_param = std.ascii.isUpper(name_slice[0]),
                },
                .sigil_byte_len = 1,
            };
        }

        const name_start = cursor;
        if (!isAsciiIdentStart(trimmed[name_start])) return null;
        while (cursor < trimmed.len and isAsciiIdentCont(trimmed[cursor])) : (cursor += 1) {}
        const name_end = cursor;
        const name_slice = trimmed[name_start..name_end];
        while (cursor < trimmed.len and (trimmed[cursor] == ' ' or trimmed[cursor] == '\t')) : (cursor += 1) {}
        if (cursor >= trimmed.len) return null;

        if (trimmed[cursor] == ':') {
            if (cursor + 1 < trimmed.len and trimmed[cursor + 1] == ':') return null;
            return .{
                .sigil_start_byte = sigil_abs_byte,
                .header_end_byte = sigil_abs_byte + @as(u32, @intCast(cursor + 1)),
                .name_start_byte = sigil_abs_byte + @as(u32, @intCast(name_start)),
                .name_byte_len = clampU16WithSaturation(name_slice.len, saturated),
                .kind = .param,
                .recovery = .none,
                .flags = .{
                    .is_generic_param = std.ascii.isUpper(name_slice[0]),
                },
                .sigil_byte_len = 1,
            };
        }

        if (trimmed[cursor] == '(' or trimmed[cursor] == '{') {
            const open_ch = trimmed[cursor];
            const close_ch: u8 = if (open_ch == '(') ')' else '}';
            const type_open = cursor;
            const type_close = findBalancedCloseOnLine(trimmed, type_open, open_ch, close_ch) orelse return null;
            cursor = type_close + 1;
            while (cursor < trimmed.len and (trimmed[cursor] == ' ' or trimmed[cursor] == '\t')) : (cursor += 1) {}
            if (cursor >= trimmed.len or trimmed[cursor] != ':') return null;
            if (cursor + 1 < trimmed.len and trimmed[cursor + 1] == ':') return null;
            return .{
                .sigil_start_byte = sigil_abs_byte,
                .header_end_byte = sigil_abs_byte + @as(u32, @intCast(cursor + 1)),
                .name_start_byte = sigil_abs_byte + @as(u32, @intCast(name_start)),
                .name_byte_len = clampU16WithSaturation(name_slice.len, saturated),
                .pasted_type_byte_len = clampU16WithSaturation((type_close + 1) - type_open, saturated),
                .kind = .param,
                .recovery = .none,
                .flags = .{
                    .has_pasted_type_syntax = true,
                    .is_generic_param = std.ascii.isUpper(name_slice[0]),
                },
                .sigil_byte_len = 1,
            };
        }

        if (trimmed[cursor] == '=') {
            const close_colon = findUnparenthesizedDefaultCloseColon(trimmed, cursor) orelse return null;
            return .{
                .sigil_start_byte = sigil_abs_byte,
                .header_end_byte = sigil_abs_byte + @as(u32, @intCast(close_colon + 1)),
                .name_start_byte = sigil_abs_byte + @as(u32, @intCast(name_start)),
                .name_byte_len = clampU16WithSaturation(name_slice.len, saturated),
                .pasted_type_byte_len = clampU16WithSaturation(close_colon - cursor, saturated),
                .kind = .param,
                .recovery = .none,
                .flags = .{
                    .has_pasted_type_syntax = true,
                    .is_generic_param = std.ascii.isUpper(name_slice[0]),
                },
                .sigil_byte_len = 1,
            };
        }
        return null;
    }

    // [2] `=` canonical 1-char return sigil (`Phase 11.4h`), plus `=>` and `->` legacy return recovery:
    if (trimmed[0] == '=' and
        (trimmed.len == 1 or trimmed[1] == ' ' or trimmed[1] == '\t'))
    {
        return .{
            .sigil_start_byte = sigil_abs_byte,
            .header_end_byte = sigil_abs_byte + 1,
            .kind = .returns,
            .recovery = .none,
            .sigil_byte_len = 1,
        };
    }
    if (std.mem.startsWith(u8, trimmed, "=>") and
        (trimmed.len == 2 or trimmed[2] == ' ' or trimmed[2] == '\t'))
    {
        return .{
            .sigil_start_byte = sigil_abs_byte,
            .header_end_byte = sigil_abs_byte + 2,
            .kind = .returns,
            .recovery = .legacy_fat_arrow_returns,
            .sigil_byte_len = 2,
        };
    }
    if (std.mem.startsWith(u8, trimmed, "->") and
        (trimmed.len == 2 or trimmed[2] == ' ' or trimmed[2] == '\t'))
    {
        return .{
            .sigil_start_byte = sigil_abs_byte,
            .header_end_byte = sigil_abs_byte + 2,
            .kind = .returns,
            .recovery = .legacy_arrow_returns,
            .sigil_byte_len = 2,
        };
    }

    // [3] `! Variant:` or `! Outer.Inner:` error-variant condition:
    if (trimmed[0] == '!') {
        var cursor: usize = 1;
        while (cursor < trimmed.len and (trimmed[cursor] == ' ' or trimmed[cursor] == '\t')) : (cursor += 1) {}
        const path_start = cursor;
        if (path_start >= trimmed.len or !isAsciiIdentStart(trimmed[path_start])) return null;
        var has_dot = false;
        while (true) {
            if (cursor >= trimmed.len or !isAsciiIdentStart(trimmed[cursor])) return null;
            while (cursor < trimmed.len and isAsciiIdentCont(trimmed[cursor])) : (cursor += 1) {}
            if (cursor < trimmed.len and trimmed[cursor] == '.') {
                has_dot = true;
                cursor += 1;
                continue;
            }
            break;
        }
        const path_end = cursor;
        while (cursor < trimmed.len and (trimmed[cursor] == ' ' or trimmed[cursor] == '\t')) : (cursor += 1) {}
        if (cursor >= trimmed.len or trimmed[cursor] != ':') return null;
        if (cursor + 1 < trimmed.len and trimmed[cursor + 1] == ':') return null;
        return .{
            .sigil_start_byte = sigil_abs_byte,
            .header_end_byte = sigil_abs_byte + @as(u32, @intCast(cursor + 1)),
            .name_start_byte = sigil_abs_byte + @as(u32, @intCast(path_start)),
            .name_byte_len = clampU16WithSaturation(path_end - path_start, saturated),
            .kind = .error_variant,
            .recovery = .none,
            .flags = .{ .is_qualified_error_path = has_dot },
            .sigil_byte_len = 1,
        };
    }

    // [4] `?` optional `.None` condition:
    if (trimmed[0] == '?' and (trimmed.len == 1 or trimmed[1] == ' ' or trimmed[1] == '\t')) {
        return .{
            .sigil_start_byte = sigil_abs_byte,
            .header_end_byte = sigil_abs_byte + 1,
            .kind = .option_none,
            .recovery = .none,
            .sigil_byte_len = 1,
        };
    }

    // [5] `unsafe:` caller safety contract:
    if (std.mem.startsWith(u8, trimmed, "unsafe:") and
        (trimmed.len == 7 or trimmed[7] == ' ' or trimmed[7] == '\t'))
    {
        return .{
            .sigil_start_byte = sigil_abs_byte,
            .header_end_byte = sigil_abs_byte + 7,
            .kind = .unsafe_contract,
            .recovery = .none,
            .sigil_byte_len = 7,
        };
    }

    // [6] Foreign JSDoc/Doxygen/JavaDoc `@param` / `@returns` / `@throws` / `@safety` recovery:
    if (trimmed[0] == '@' and trimmed.len >= 2 and std.ascii.isLower(trimmed[1])) {
        var tag_end: usize = 1;
        while (tag_end < trimmed.len and std.ascii.isLower(trimmed[tag_end])) : (tag_end += 1) {}
        if (tag_end < trimmed.len and trimmed[tag_end] != ' ' and trimmed[tag_end] != '\t' and trimmed[tag_end] != ':') {
            return null;
        }
        const tag_name = trimmed[1..tag_end];
        const rec_kind = FOREIGN_DOC_TAG_MAP.get(tag_name) orelse return null;
        const sig_len: u8 = @intCast(@min(tag_end, std.math.maxInt(u8)));

        var cursor = tag_end;
        if (cursor < trimmed.len and trimmed[cursor] == ':') cursor += 1;
        while (cursor < trimmed.len and (trimmed[cursor] == ' ' or trimmed[cursor] == '\t')) : (cursor += 1) {}

        var name_start_byte: u32 = 0;
        var name_byte_len: u16 = 0;
        var pasted_len: u16 = 0;
        var entry_flags = DocEntryFlags{};

        if (rec_kind == .at_param) {
            if (cursor < trimmed.len and (trimmed[cursor] == '{' or trimmed[cursor] == '(')) {
                const open_ch = trimmed[cursor];
                const close_ch: u8 = if (open_ch == '{') '}' else ')';
                if (findBalancedCloseOnLine(trimmed, cursor, open_ch, close_ch)) |type_close| {
                    pasted_len = clampU16WithSaturation((type_close + 1) - cursor, saturated);
                    entry_flags.has_pasted_type_syntax = true;
                    cursor = type_close + 1;
                    while (cursor < trimmed.len and (trimmed[cursor] == ' ' or trimmed[cursor] == '\t')) : (cursor += 1) {}
                }
            }
            if (cursor < trimmed.len and trimmed[cursor] == '[') {
                if (findBalancedCloseOnLine(trimmed, cursor, '[', ']')) |opt_close| {
                    var inner_cur = cursor + 1;
                    while (inner_cur < opt_close and (trimmed[inner_cur] == ' ' or trimmed[inner_cur] == '\t')) : (inner_cur += 1) {}
                    if (inner_cur < opt_close and isAsciiIdentStart(trimmed[inner_cur])) {
                        const id_start = inner_cur;
                        while (inner_cur < opt_close and isAsciiIdentCont(trimmed[inner_cur])) : (inner_cur += 1) {}
                        const id_end = inner_cur;
                        while (inner_cur < opt_close and (trimmed[inner_cur] == ' ' or trimmed[inner_cur] == '\t')) : (inner_cur += 1) {}
                        const is_valid_opt_param = inner_cur == opt_close or
                            (trimmed[inner_cur] == '=' and
                                std.mem.trim(u8, trimmed[inner_cur + 1 .. opt_close], " \t").len > 0);
                        if (is_valid_opt_param) {
                            const id_slice = trimmed[id_start..id_end];
                            name_start_byte = sigil_abs_byte + @as(u32, @intCast(id_start));
                            name_byte_len = clampU16WithSaturation(id_slice.len, saturated);
                            entry_flags.is_generic_param = std.ascii.isUpper(id_slice[0]);
                            if (inner_cur < opt_close and trimmed[inner_cur] == '=') {
                                entry_flags.has_pasted_type_syntax = true;
                                pasted_len = clampU16WithSaturation(
                                    @as(usize, pasted_len) + (opt_close - inner_cur),
                                    saturated,
                                );
                            }
                            cursor = opt_close + 1;
                            var after_opt = cursor;
                            while (after_opt < trimmed.len and (trimmed[after_opt] == ' ' or trimmed[after_opt] == '\t')) : (after_opt += 1) {}
                            if (after_opt < trimmed.len and (trimmed[after_opt] == ':' or trimmed[after_opt] == '-')) {
                                cursor = after_opt + 1;
                            }
                        }
                    }
                }
            } else if (cursor < trimmed.len and isAsciiIdentStart(trimmed[cursor])) {
                const id_start = cursor;
                while (cursor < trimmed.len and isAsciiIdentCont(trimmed[cursor])) : (cursor += 1) {}
                const id_slice = trimmed[id_start..cursor];
                name_start_byte = sigil_abs_byte + @as(u32, @intCast(id_start));
                name_byte_len = clampU16WithSaturation(id_slice.len, saturated);
                entry_flags.is_generic_param = std.ascii.isUpper(id_slice[0]);
                var after_id = cursor;
                while (after_id < trimmed.len and (trimmed[after_id] == ' ' or trimmed[after_id] == '\t')) : (after_id += 1) {}
                if (after_id < trimmed.len and (trimmed[after_id] == ':' or trimmed[after_id] == '-')) {
                    cursor = after_id + 1;
                }
            }
        } else if (rec_kind == .at_returns) {
            if (cursor < trimmed.len and (trimmed[cursor] == '{' or trimmed[cursor] == '(')) {
                const open_ch = trimmed[cursor];
                const close_ch: u8 = if (open_ch == '{') '}' else ')';
                if (findBalancedCloseOnLine(trimmed, cursor, open_ch, close_ch)) |type_close| {
                    pasted_len = clampU16WithSaturation((type_close + 1) - cursor, saturated);
                    entry_flags.has_pasted_type_syntax = true;
                    cursor = type_close + 1;
                    while (cursor < trimmed.len and (trimmed[cursor] == ' ' or trimmed[cursor] == '\t')) : (cursor += 1) {}
                    if (cursor < trimmed.len and (trimmed[cursor] == ':' or trimmed[cursor] == '-')) cursor += 1;
                }
            }
        } else if (rec_kind == .at_throws) {
            if (cursor < trimmed.len and (trimmed[cursor] == '{' or trimmed[cursor] == '(')) {
                const open_ch = trimmed[cursor];
                const close_ch: u8 = if (open_ch == '{') '}' else ')';
                if (findBalancedCloseOnLine(trimmed, cursor, open_ch, close_ch)) |type_close| {
                    const inner_ty = std.mem.trim(u8, trimmed[cursor + 1 .. type_close], " \t");
                    if (validateDocErrorPathText(inner_ty)) |has_dot| {
                        name_start_byte = sigil_abs_byte + @as(u32, @intCast(cursor + 1 +
                            (std.mem.indexOf(u8, trimmed[cursor + 1 .. type_close], inner_ty) orelse 0)));
                        name_byte_len = clampU16WithSaturation(inner_ty.len, saturated);
                        entry_flags.is_qualified_error_path = has_dot;
                    }
                    cursor = type_close + 1;
                    while (cursor < trimmed.len and (trimmed[cursor] == ' ' or trimmed[cursor] == '\t')) : (cursor += 1) {}
                    if (cursor < trimmed.len and (trimmed[cursor] == ':' or trimmed[cursor] == '-')) cursor += 1;
                }
            } else if (cursor < trimmed.len and isAsciiIdentStart(trimmed[cursor])) {
                const id_start = cursor;
                var has_dot = false;
                while (cursor < trimmed.len and (isAsciiIdentCont(trimmed[cursor]) or trimmed[cursor] == '.')) : (cursor += 1) {
                    if (trimmed[cursor] == '.') has_dot = true;
                }
                const cand_path = trimmed[id_start..cursor];
                if (validateDocErrorPathText(cand_path) != null) {
                    name_start_byte = sigil_abs_byte + @as(u32, @intCast(id_start));
                    name_byte_len = clampU16WithSaturation(cand_path.len, saturated);
                    entry_flags.is_qualified_error_path = has_dot;
                    var after_id = cursor;
                    while (after_id < trimmed.len and (trimmed[after_id] == ' ' or trimmed[after_id] == '\t')) : (after_id += 1) {}
                    if (after_id < trimmed.len and (trimmed[after_id] == ':' or trimmed[after_id] == '-')) {
                        cursor = after_id + 1;
                    }
                } else {
                    cursor = tag_end;
                }
            }
        }

        return .{
            .sigil_start_byte = sigil_abs_byte,
            .header_end_byte = sigil_abs_byte + @as(u32, @intCast(cursor)),
            .name_start_byte = name_start_byte,
            .name_byte_len = name_byte_len,
            .pasted_type_byte_len = pasted_len,
            .kind = .foreign_tag_recovery,
            .recovery = rec_kind,
            .flags = entry_flags,
            .sigil_byte_len = sig_len,
        };
    }

    return null;
}

/// Validates `Ident` or `Outer.Inner` error path text, returning `has_dot` (`null` if invalid).
fn validateDocErrorPathText(text: []const u8) ?bool {
    if (text.len == 0) return null;
    var has_dot = false;
    var seg_iter = std.mem.splitScalar(u8, text, '.');
    var count: usize = 0;
    while (seg_iter.next()) |seg| {
        if (!isValidAsciiIdent(seg)) return null;
        if (count > 0) has_dot = true;
        count += 1;
    }
    return if (count >= 1) has_dot else null;
}

/// Validates an intra-doc link target (`SymbolPath`, `Type.member`, `cx/fs.File`, `./fs.File`, `[cx/fs]`).
fn classifyDocLinkTarget(target_text: []const u8, has_inner_backticks: bool) ?DocLinkMeta {
    if (target_text.len == 0) return null;
    for (target_text) |ch_byte| {
        if (ch_byte <= ' ' or ch_byte == ';' or ch_byte == ',' or ch_byte == ':' or
            ch_byte == '(' or ch_byte == ')' or ch_byte == '[' or ch_byte == ']')
        {
            return null;
        }
    }

    if (std.mem.lastIndexOfScalar(u8, target_text, '/')) |last_slash| {
        const before_last_slash = target_text[0..last_slash];
        const after_last_slash = target_text[last_slash + 1 ..];
        if (after_last_slash.len == 0) return null;

        // Validate slash module prefix segments (`./`, `../`, or `pkg/sub`):
        var seen_ident_mod_seg = false;
        var slash_iter = std.mem.splitScalar(u8, before_last_slash, '/');
        var seg_idx: usize = 0;
        while (slash_iter.next()) |mod_seg| : (seg_idx += 1) {
            if (std.mem.eql(u8, mod_seg, ".")) {
                if (seg_idx != 0) return null;
            } else if (std.mem.eql(u8, mod_seg, "..")) {
                if (seen_ident_mod_seg) return null;
            } else if (isValidAsciiIdent(mod_seg)) {
                seen_ident_mod_seg = true;
            } else {
                return null;
            }
        }

        // After `last_slash`, first dot component is the leaf module name; remaining dot segments are symbols:
        var dot_iter = std.mem.splitScalar(u8, after_last_slash, '.');
        const leaf_mod = dot_iter.next() orelse return null;
        if (!isValidAsciiIdent(leaf_mod)) return null;

        var sym_seg_count: usize = 0;
        while (dot_iter.next()) |sym_seg| {
            if (!isValidAsciiIdent(sym_seg)) return null;
            sym_seg_count += 1;
        }
        return .{
            .segment_count = @intCast(@min(if (sym_seg_count == 0) @as(usize, 1) else sym_seg_count, 15)),
            .has_inner_backticks = has_inner_backticks,
            .starts_with_self = false,
            .has_slash_module = true,
        };
    }

    var dot_iter = std.mem.splitScalar(u8, target_text, '.');
    var seg_count: usize = 0;
    var first_seg: []const u8 = "";
    while (dot_iter.next()) |seg| {
        if (!isValidAsciiIdent(seg)) return null;
        if (seg_count == 0) first_seg = seg;
        seg_count += 1;
    }
    if (seg_count == 0) return null;

    // Skip unbackticked single-segment primitive slice notation such as `[u8]` or `[usize]`:
    if (!has_inner_backticks and seg_count == 1 and PRIMITIVE_SLICE_NAME_MAP.has(first_seg)) {
        return null;
    }

    return .{
        .segment_count = @intCast(@min(seg_count, 15)),
        .has_inner_backticks = has_inner_backticks,
        .starts_with_self = std.mem.eql(u8, first_seg, "Self"),
        .has_slash_module = false,
    };
}

/// Returns the canonical section rank (`0..6`) for `entry` under `ADR-27C` (`Summary -> Prose -> 0..5`).
fn entryCanonicalSectionRank(entry: DocEntry, effective_is_generic: bool) u8 {
    return switch (entry.kind) {
        .param => if (effective_is_generic) 0 else 1,
        .returns => 2,
        .error_variant => 3,
        .option_none => 4,
        .unsafe_contract => 5,
        .foreign_tag_recovery => switch (entry.recovery) {
            .at_param => if (effective_is_generic) 0 else 1,
            .at_returns, .legacy_arrow_returns, .legacy_fat_arrow_returns => 2,
            .at_throws => if (entry.name_byte_len > 0) 3 else 6,
            .at_safety => 5,
            .none, .other_foreign_tag => 6,
        },
    };
}

/// Looks up an optional `EntryPatchOverlay` for `entry_rel_idx`.
fn findEntryOverlay(overlays: []const EntryPatchOverlay, entry_rel_idx: u16) ?EntryPatchOverlay {
    for (overlays) |item| {
        if (item.entry_rel_idx == entry_rel_idx) return item;
    }
    return null;
}

/// Appends `source[slice_start..slice_end)` to `out_buf`, applying any intersecting `LinkPatchOverlay`s.
fn appendSourceSliceWithLinkOverlays(
    allocator: std.mem.Allocator,
    out_buf: *std.ArrayListUnmanaged(u8),
    source: []const u8,
    slice_start: u32,
    slice_end: u32,
    link_overlays: []const LinkPatchOverlay,
) !void {
    const clamped_end: usize = @min(@as(usize, slice_end), source.len);
    const clamped_start: usize = @min(@as(usize, slice_start), clamped_end);
    if (link_overlays.len == 0 or clamped_start >= clamped_end) {
        try out_buf.appendSlice(allocator, source[clamped_start..clamped_end]);
        return;
    }

    var cursor: u32 = @intCast(clamped_start);
    const limit_u32: u32 = @intCast(clamped_end);
    while (cursor < limit_u32) {
        var earliest_opt: ?LinkPatchOverlay = null;
        for (link_overlays) |ov| {
            if (ov.start_byte >= cursor and ov.end_byte <= limit_u32 and ov.start_byte < ov.end_byte) {
                if (earliest_opt == null or ov.start_byte < earliest_opt.?.start_byte) {
                    earliest_opt = ov;
                }
            }
        }
        if (earliest_opt) |ov| {
            if (ov.start_byte > cursor) {
                try out_buf.appendSlice(allocator, source[cursor..ov.start_byte]);
            }
            try out_buf.appendSlice(allocator, ov.replacement);
            cursor = ov.end_byte;
        } else {
            try out_buf.appendSlice(allocator, source[cursor..limit_u32]);
            break;
        }
    }
}

/// Appends `count` ASCII space `' '` bytes into `out_buf`.
fn appendSpaces(
    allocator: std.mem.Allocator,
    out_buf: *std.ArrayListUnmanaged(u8),
    count: usize,
) !void {
    try out_buf.appendNTimes(allocator, ' ', count);
}

/// Returns `true` when `trimmed_prev` ends a sentence or lead-in clause allowing a subsequent list or blockquote line.
inline fn endsParagraphBeforeBlockMarker(trimmed_prev: []const u8) bool {
    if (trimmed_prev.len == 0) return true;
    return switch (trimmed_prev[trimmed_prev.len - 1]) {
        '.', ':', '!', '?', ';' => true,
        else => false,
    };
}

/// Returns `true` if `trimmed_cont` is a Markdown table, list, heading, or blockquote line preserved verbatim.
fn isVerbatimStructuredContinuation(trimmed_cont: []const u8, prev_allows_list_or_quote: bool) bool {
    if (trimmed_cont.len == 0) return true;
    const first_ch = trimmed_cont[0];
    if (first_ch == '#') {
        var hashes: usize = 1;
        while (hashes < trimmed_cont.len and trimmed_cont[hashes] == '#') : (hashes += 1) {}
        if (hashes <= 6 and (hashes == trimmed_cont.len or trimmed_cont[hashes] == ' ' or trimmed_cont[hashes] == '\t')) {
            return true;
        }
    }
    if (first_ch == '|' and trimmed_cont.len >= 2 and trimmed_cont[1] != '|') {
        if (trimmed_cont[trimmed_cont.len - 1] == '|') return true;
        if ((trimmed_cont[1] == ' ' or trimmed_cont[1] == '\t' or
            trimmed_cont[1] == '-' or trimmed_cont[1] == ':') and
            std.mem.indexOfScalarPos(u8, trimmed_cont, 2, '|') != null)
        {
            return true;
        }
    }
    if (!prev_allows_list_or_quote) return false;

    if (first_ch == '>') return true;
    if ((first_ch == '-' or first_ch == '*' or first_ch == '+') and
        trimmed_cont.len >= 2 and trimmed_cont[1] == ' ')
    {
        return true;
    }
    if (first_ch == '[' and trimmed_cont.len >= 4 and std.ascii.isDigit(trimmed_cont[1])) {
        var scan_i: usize = 2;
        while (scan_i < trimmed_cont.len and std.ascii.isDigit(trimmed_cont[scan_i])) : (scan_i += 1) {}
        if (scan_i + 1 < trimmed_cont.len and trimmed_cont[scan_i] == ']' and trimmed_cont[scan_i + 1] == ' ') {
            return true;
        }
    }
    if (std.ascii.isDigit(first_ch)) {
        var scan_i: usize = 1;
        while (scan_i < trimmed_cont.len and std.ascii.isDigit(trimmed_cont[scan_i])) : (scan_i += 1) {}
        if (scan_i + 1 < trimmed_cont.len and
            (trimmed_cont[scan_i] == '.' or trimmed_cont[scan_i] == ')') and
            trimmed_cont[scan_i + 1] == ' ')
        {
            return true;
        }
    }
    return false;
}

/// Evaluates whether continuation line `target_line_rel` (`> entry.first_line_rel`) of `entry` is preserved verbatim.
fn isEntryContinuationLineVerbatim(
    source: []const u8,
    block_lines: []const DocLineSpan,
    entry: DocEntry,
    target_line_rel: usize,
) bool {
    const start_rel: usize = @min(@as(usize, entry.first_line_rel), block_lines.len);
    if (target_line_rel <= start_rel or target_line_rel >= block_lines.len) return false;

    const line0 = block_lines[start_rel];
    const line0_start = @min(entry.header_end_byte, line0.contentEndByte());
    const line0_trimmed = std.mem.trim(u8, source[line0_start..line0.contentEndByte()], " \t");
    var prev_allows_block = endsParagraphBeforeBlockMarker(line0_trimmed);
    var in_verbatim_subblock = false;
    var subblock_base_lead: usize = DOC_ENTRY_CONT_SPACES;

    var cur_rel = start_rel + 1;
    while (cur_rel <= target_line_rel) : (cur_rel += 1) {
        const cont_line = block_lines[cur_rel];
        const cont_raw = source[cont_line.contentStartByte()..cont_line.contentEndByte()];
        const lead_sp = countLeadingSpaces(cont_raw);
        const trimmed_cont = cont_raw[lead_sp..];

        var is_verbatim = false;
        if (cont_line.flags.in_code_fence or cont_line.flags.is_fence_delimiter or cont_line.flags.is_blank) {
            is_verbatim = true;
            in_verbatim_subblock = false;
        } else if (in_verbatim_subblock and lead_sp >= @max(@as(usize, 4), subblock_base_lead + 2)) {
            is_verbatim = true;
        } else if (lead_sp >= DOC_ENTRY_CONT_SPACES and lead_sp <= 5 and
            isVerbatimStructuredContinuation(trimmed_cont, in_verbatim_subblock or prev_allows_block))
        {
            is_verbatim = true;
            in_verbatim_subblock = true;
            subblock_base_lead = lead_sp;
        } else {
            in_verbatim_subblock = false;
            is_verbatim = lead_sp >= 6;
        }

        if (cur_rel == target_line_rel) return is_verbatim;
        if (is_verbatim) {
            prev_allows_block = true;
        } else {
            prev_allows_block = endsParagraphBeforeBlockMarker(std.mem.trimEnd(u8, trimmed_cont, " \t"));
        }
    }
    return false;
}

/// Extracts the next whitespace-delimited word from `text[start_pos..]`, keeping backtick spans and `[…]`/`[…](…)` atomic.
fn nextAtomicDocWord(text: []const u8, start_pos: usize) ?struct { word: []const u8, next_pos: usize } {
    var cursor = start_pos;
    while (cursor < text.len and (text[cursor] == ' ' or text[cursor] == '\t')) : (cursor += 1) {}
    if (cursor >= text.len) return null;

    const word_start = cursor;
    while (cursor < text.len and text[cursor] != ' ' and text[cursor] != '\t') {
        if (text[cursor] == '`') {
            var tick_len: usize = 0;
            while (cursor + tick_len < text.len and text[cursor + tick_len] == '`') : (tick_len += 1) {}
            var close_scan = cursor + tick_len;
            var matched_close: ?usize = null;
            while (close_scan < text.len) {
                if (text[close_scan] == '`') {
                    var close_ticks: usize = 0;
                    while (close_scan + close_ticks < text.len and text[close_scan + close_ticks] == '`') : (close_ticks += 1) {}
                    if (close_ticks == tick_len) {
                        matched_close = close_scan + close_ticks;
                        break;
                    }
                    close_scan += close_ticks;
                } else {
                    close_scan += 1;
                }
            }
            cursor = matched_close orelse (cursor + tick_len);
            continue;
        }
        if (text[cursor] == '[') {
            var bracket_scan = cursor + 1;
            var found_rbracket: ?usize = null;
            while (bracket_scan < text.len) {
                if (text[bracket_scan] == '`') {
                    var inner_ticks: usize = 0;
                    while (bracket_scan + inner_ticks < text.len and text[bracket_scan + inner_ticks] == '`') : (inner_ticks += 1) {}
                    var inner_close = bracket_scan + inner_ticks;
                    var matched_inner_end: ?usize = null;
                    while (inner_close < text.len) {
                        if (text[inner_close] == '`') {
                            var close_ticks: usize = 0;
                            while (inner_close + close_ticks < text.len and text[inner_close + close_ticks] == '`') : (close_ticks += 1) {}
                            if (close_ticks == inner_ticks) {
                                matched_inner_end = inner_close + close_ticks;
                                break;
                            }
                            inner_close += close_ticks;
                        } else {
                            inner_close += 1;
                        }
                    }
                    bracket_scan = matched_inner_end orelse (bracket_scan + inner_ticks);
                    continue;
                }
                if (text[bracket_scan] == '[') {
                    break;
                }
                if (text[bracket_scan] == ']') {
                    found_rbracket = bracket_scan;
                    break;
                }
                bracket_scan += 1;
            }
            if (found_rbracket) |rb_idx| {
                cursor = rb_idx + 1;
                if (cursor < text.len and text[cursor] == '(') {
                    if (findBalancedCloseOnLine(text, cursor, '(', ')')) |rp_idx| {
                        cursor = rp_idx + 1;
                    }
                } else if (cursor < text.len and text[cursor] == '[') {
                    if (findBalancedCloseOnLine(text, cursor, '[', ']')) |ref_rb_idx| {
                        cursor = ref_rb_idx + 1;
                    }
                }
                continue;
            }
        }
        cursor += 1;
    }
    return .{ .word = text[word_start..cursor], .next_pos = cursor };
}

/// Formats the canonical entry header (`": name:"`, `"="`, `"! Variant:"`, `"?"`, `"unsafe:"`) into `header_buf`.
fn buildCanonicalEntryHeader(
    allocator: std.mem.Allocator,
    header_buf: *std.ArrayListUnmanaged(u8),
    source: []const u8,
    entry: DocEntry,
    overlay_opt: ?EntryPatchOverlay,
) !void {
    const strip_pasted = if (overlay_opt) |ov| ov.strip_pasted_type else false;
    if (entry.flags.has_pasted_type_syntax and !strip_pasted and entry.kind == .param) {
        if (overlay_opt) |ov| {
            if (ov.override_name) |new_name| {
                const sig_s: usize = @min(@as(usize, entry.sigil_start_byte), source.len);
                const name_s: usize = @min(@max(@as(usize, entry.name_start_byte), sig_s), source.len);
                const name_e: usize = @min(name_s + @as(usize, entry.name_byte_len), source.len);
                const hdr_e: usize = @min(@max(@as(usize, entry.header_end_byte), name_e), source.len);
                try header_buf.appendSlice(allocator, source[sig_s..name_s]);
                try header_buf.appendSlice(allocator, new_name);
                try header_buf.appendSlice(allocator, source[name_e..hdr_e]);
                return;
            }
        }
        const sig_s: usize = @min(@as(usize, entry.sigil_start_byte), source.len);
        const hdr_e: usize = @min(@max(@as(usize, entry.header_end_byte), sig_s), source.len);
        try header_buf.appendSlice(allocator, source[sig_s..hdr_e]);
        return;
    }

    const eff_name = if (overlay_opt) |ov|
        (ov.override_name orelse entry.nameSlice(source))
    else
        entry.nameSlice(source);

    switch (entry.kind) {
        .param => {
            try header_buf.appendSlice(allocator, ": ");
            try header_buf.appendSlice(allocator, eff_name);
            try header_buf.append(allocator, ':');
        },
        .returns => {
            try header_buf.append(allocator, '=');
        },
        .error_variant => {
            try header_buf.appendSlice(allocator, "! ");
            try header_buf.appendSlice(allocator, eff_name);
            try header_buf.append(allocator, ':');
        },
        .option_none => {
            try header_buf.append(allocator, '?');
        },
        .unsafe_contract => {
            try header_buf.appendSlice(allocator, "unsafe:");
        },
        .foreign_tag_recovery => switch (entry.recovery) {
            .at_param => if (eff_name.len > 0) {
                try header_buf.appendSlice(allocator, ": ");
                try header_buf.appendSlice(allocator, eff_name);
                try header_buf.append(allocator, ':');
            } else {
                const sig_s: usize = @min(@as(usize, entry.sigil_start_byte), source.len);
                const hdr_e: usize = @min(@max(@as(usize, entry.header_end_byte), sig_s), source.len);
                try header_buf.appendSlice(allocator, std.mem.trimEnd(u8, source[sig_s..hdr_e], " \t"));
            },
            .at_returns, .legacy_arrow_returns, .legacy_fat_arrow_returns => {
                try header_buf.append(allocator, '=');
            },
            .at_throws => if (eff_name.len > 0) {
                try header_buf.appendSlice(allocator, "! ");
                try header_buf.appendSlice(allocator, eff_name);
                try header_buf.append(allocator, ':');
            } else {
                const sig_s: usize = @min(@as(usize, entry.sigil_start_byte), source.len);
                const hdr_e: usize = @min(@max(@as(usize, entry.header_end_byte), sig_s), source.len);
                try header_buf.appendSlice(allocator, std.mem.trimEnd(u8, source[sig_s..hdr_e], " \t"));
            },
            .at_safety => {
                try header_buf.appendSlice(allocator, "unsafe:");
            },
            .none, .other_foreign_tag => {
                const sig_s: usize = @min(@as(usize, entry.sigil_start_byte), source.len);
                const hdr_e: usize = @min(@max(@as(usize, entry.header_end_byte), sig_s), source.len);
                try header_buf.appendSlice(allocator, std.mem.trimEnd(u8, source[sig_s..hdr_e], " \t"));
            },
        },
    }
}

/// Returns the exclusive raw line end byte (prior to `\r` or `\n`) starting from `start_byte` in `source`.
fn findRawPhysicalLineEnd(source: []const u8, start_byte: u32) u32 {
    var cursor: usize = @min(@as(usize, start_byte), source.len);
    while (cursor < source.len and source[cursor] != '\n' and source[cursor] != '\r') : (cursor += 1) {}
    return @intCast(cursor);
}

/// Returns `true` if any line in `entry` carries `flags.has_trailing_check_directive`.
fn entryHasTrailingDirective(block_lines: []const DocLineSpan, entry: DocEntry) bool {
    const start_l: usize = @min(@as(usize, entry.first_line_rel), block_lines.len);
    const end_l: usize = @min(start_l + @as(usize, entry.entry_line_count), block_lines.len);
    for (block_lines[start_l..end_l]) |line_item| {
        if (line_item.flags.has_trailing_check_directive) return true;
    }
    return false;
}

/// Formats a single `DocEntry` into `out_buf` with `MAX_DOC_COLS` wrapping and verbatim sub-block preservation.
fn appendFormattedDocEntry(
    allocator: std.mem.Allocator,
    out_buf: *std.ArrayListUnmanaged(u8),
    source: []const u8,
    block_lines: []const DocLineSpan,
    entry: DocEntry,
    overlay_opt: ?EntryPatchOverlay,
    link_overlays: []const LinkPatchOverlay,
    indent_spaces: usize,
    max_cols: usize,
    line_ending: []const u8,
    is_first_emitted_line: *bool,
) !void {
    const start_rel: usize = @min(@as(usize, entry.first_line_rel), block_lines.len);
    const end_rel: usize = @min(start_rel + @as(usize, entry.entry_line_count), block_lines.len);
    if (start_rel >= end_rel) return;

    var header_buf: std.ArrayListUnmanaged(u8) = .empty;
    defer header_buf.deinit(allocator);
    try buildCanonicalEntryHeader(allocator, &header_buf, source, entry, overlay_opt);

    const line_zero = block_lines[start_rel];
    const body_start_u32: u32 = if (overlay_opt) |ov|
        (if (ov.body_trim_start_byte >= entry.header_end_byte) ov.body_trim_start_byte else entry.header_end_byte)
    else
        entry.header_end_byte;

    // When any line of this entry carries a trailing `// corex check:` directive,
    // preserve physical line boundaries and trailing directive text verbatim without reflowing:
    if (entryHasTrailingDirective(block_lines, entry)) {
        for (block_lines[start_rel..end_rel], 0..) |line_item, rel_offset| {
            if (!is_first_emitted_line.*) try out_buf.appendSlice(allocator, line_ending);
            is_first_emitted_line.* = false;
            const raw_line_end = findRawPhysicalLineEnd(source, line_item.raw_start_byte);
            if (rel_offset == 0) {
                try appendSpaces(allocator, out_buf, indent_spaces);
                try out_buf.appendSlice(allocator, "/| ");
                try out_buf.appendSlice(allocator, header_buf.items);
                var trim_s: u32 = @min(body_start_u32, line_item.contentEndByte());
                while (trim_s < line_item.contentEndByte() and
                    (source[trim_s] == ' ' or source[trim_s] == '\t')) : (trim_s += 1)
                {}
                if (trim_s < raw_line_end) {
                    try out_buf.append(allocator, ' ');
                    try appendSourceSliceWithLinkOverlays(
                        allocator,
                        out_buf,
                        source,
                        trim_s,
                        raw_line_end,
                        link_overlays,
                    );
                }
            } else {
                const content_s = line_item.contentStartByte();
                if (content_s >= raw_line_end) {
                    try appendSpaces(allocator, out_buf, indent_spaces);
                    try out_buf.appendSlice(allocator, "/|");
                } else {
                    try appendSpaces(allocator, out_buf, indent_spaces);
                    try out_buf.appendSlice(allocator, "/| ");
                    try appendSourceSliceWithLinkOverlays(
                        allocator,
                        out_buf,
                        source,
                        content_s,
                        raw_line_end,
                        link_overlays,
                    );
                }
            }
        }
        return;
    }

    // Build overlay-patched prose accumulator for reflowable paragraph segments:
    var prose_acc: std.ArrayListUnmanaged(u8) = .empty;
    defer prose_acc.deinit(allocator);

    const header_cols = indent_spaces + 3 + countUtf8CodepointsLossy(header_buf.items);
    const cont_prefix_cols = indent_spaces + 3 + DOC_ENTRY_CONT_SPACES;  // `<indent>/|   `.

    var has_opened_header_line = false;
    var cur_line_cols: usize = 0;

    const flushProseAcc = struct {
        /// Greedily wraps accumulated prose words in `para_text` into `<= limit_cols` `/|` lines.
        fn run(
            alloc: std.mem.Allocator,
            dst: *std.ArrayListUnmanaged(u8),
            para_text: []const u8,
            hdr_text: []const u8,
            hdr_cols: usize,
            cont_cols: usize,
            ind_sp: usize,
            limit_cols: usize,
            nl: []const u8,
            is_first_line: *bool,
            opened_hdr: *bool,
            col_cursor: *usize,
        ) !void {
            var word_pos: usize = 0;
            while (nextAtomicDocWord(para_text, word_pos)) |tok| {
                word_pos = tok.next_pos;
                const word_cols = countUtf8CodepointsLossy(tok.word);
                if (!opened_hdr.*) {
                    if (!is_first_line.*) try dst.appendSlice(alloc, nl);
                    is_first_line.* = false;
                    try appendSpaces(alloc, dst, ind_sp);
                    try dst.appendSlice(alloc, "/| ");
                    try dst.appendSlice(alloc, hdr_text);
                    opened_hdr.* = true;

                    if (hdr_cols + 1 + word_cols <= limit_cols or cont_cols + word_cols > limit_cols) {
                        try dst.append(alloc, ' ');
                        try dst.appendSlice(alloc, tok.word);
                        col_cursor.* = hdr_cols + 1 + word_cols;
                    } else {
                        try dst.appendSlice(alloc, nl);
                        try appendSpaces(alloc, dst, ind_sp);
                        try dst.appendSlice(alloc, "/|   ");
                        try dst.appendSlice(alloc, tok.word);
                        col_cursor.* = cont_cols + word_cols;
                    }
                    continue;
                }

                if (col_cursor.* == 0) {
                    if (!is_first_line.*) try dst.appendSlice(alloc, nl);
                    is_first_line.* = false;
                    try appendSpaces(alloc, dst, ind_sp);
                    try dst.appendSlice(alloc, "/|   ");
                    try dst.appendSlice(alloc, tok.word);
                    col_cursor.* = cont_cols + word_cols;
                } else if (col_cursor.* + 1 + word_cols <= limit_cols) {
                    try dst.append(alloc, ' ');
                    try dst.appendSlice(alloc, tok.word);
                    col_cursor.* += 1 + word_cols;
                } else {
                    try dst.appendSlice(alloc, nl);
                    try appendSpaces(alloc, dst, ind_sp);
                    try dst.appendSlice(alloc, "/|   ");
                    try dst.appendSlice(alloc, tok.word);
                    col_cursor.* = cont_cols + word_cols;
                }
            }
        }
    }.run;

    // Seed paragraph accumulator with line 0's post-header description:
    var line0_trim_start: u32 = @min(body_start_u32, line_zero.contentEndByte());
    while (line0_trim_start < line_zero.contentEndByte() and
        (source[line0_trim_start] == ' ' or source[line0_trim_start] == '\t')) : (line0_trim_start += 1)
    {}
    if (line0_trim_start < line_zero.contentEndByte()) {
        try appendSourceSliceWithLinkOverlays(
            allocator,
            &prose_acc,
            source,
            line0_trim_start,
            line_zero.contentEndByte(),
            link_overlays,
        );
    }

    var prev_allows_list_or_quote = endsParagraphBeforeBlockMarker(std.mem.trimEnd(u8, prose_acc.items, " \t"));
    var in_verbatim_subblock = false;
    var subblock_base_lead: usize = DOC_ENTRY_CONT_SPACES;
    var in_entry_fence = false;
    var entry_fence_strip: usize = DOC_ENTRY_CONT_SPACES;

    for (block_lines[start_rel + 1 .. end_rel]) |cont_line| {
        const cont_s = cont_line.contentStartByte();
        const cont_e = cont_line.contentEndByte();
        const cont_raw = source[cont_s..cont_e];
        const lead_sp = countLeadingSpaces(cont_raw);
        const trimmed_cont = cont_raw[lead_sp..];

        var is_verbatim = false;
        var verbatim_strip: usize = DOC_ENTRY_CONT_SPACES;

        if (cont_line.flags.is_fence_delimiter or cont_line.flags.in_code_fence) {
            is_verbatim = true;
            in_verbatim_subblock = false;
            if (cont_line.flags.is_fence_delimiter) {
                if (!in_entry_fence) {
                    in_entry_fence = cont_line.flags.in_code_fence;
                    entry_fence_strip = if (lead_sp >= DOC_ENTRY_CONT_SPACES)
                        @min(lead_sp, 4)
                    else
                        lead_sp;
                    verbatim_strip = @min(lead_sp, entry_fence_strip);
                } else {
                    verbatim_strip = @min(lead_sp, entry_fence_strip);
                    in_entry_fence = false;
                    entry_fence_strip = DOC_ENTRY_CONT_SPACES;
                }
            } else {
                verbatim_strip = @min(lead_sp, entry_fence_strip);
            }
        } else if (cont_line.flags.is_blank) {
            is_verbatim = true;
            in_verbatim_subblock = false;
        } else if (in_verbatim_subblock and lead_sp >= @max(@as(usize, 4), subblock_base_lead + 2)) {
            is_verbatim = true;
            verbatim_strip = @min(lead_sp, subblock_base_lead);
        } else if (lead_sp >= DOC_ENTRY_CONT_SPACES and lead_sp <= 5 and
            isVerbatimStructuredContinuation(trimmed_cont, in_verbatim_subblock or prev_allows_list_or_quote))
        {
            is_verbatim = true;
            in_verbatim_subblock = true;
            subblock_base_lead = lead_sp;
            verbatim_strip = lead_sp;
        } else {
            in_verbatim_subblock = false;
            if (lead_sp >= 6) {
                is_verbatim = true;
                verbatim_strip = DOC_ENTRY_CONT_SPACES;
            }
        }

        if (is_verbatim) {
            prev_allows_list_or_quote = true;
            if (prose_acc.items.len > 0) {
                try flushProseAcc(
                    allocator,
                    out_buf,
                    prose_acc.items,
                    header_buf.items,
                    header_cols,
                    cont_prefix_cols,
                    indent_spaces,
                    max_cols,
                    line_ending,
                    is_first_emitted_line,
                    &has_opened_header_line,
                    &cur_line_cols,
                );
                prose_acc.clearRetainingCapacity();
            } else if (!has_opened_header_line) {
                if (!is_first_emitted_line.*) try out_buf.appendSlice(allocator, line_ending);
                is_first_emitted_line.* = false;
                try appendSpaces(allocator, out_buf, indent_spaces);
                try out_buf.appendSlice(allocator, "/| ");
                try out_buf.appendSlice(allocator, header_buf.items);
                has_opened_header_line = true;
            }
            cur_line_cols = 0;

            if (!is_first_emitted_line.*) try out_buf.appendSlice(allocator, line_ending);
            is_first_emitted_line.* = false;
            try appendSpaces(allocator, out_buf, indent_spaces);
            if (cont_line.flags.is_blank) {
                try out_buf.appendSlice(allocator, "/|");
            } else {
                try out_buf.appendSlice(allocator, "/|   ");
                const sub_offset: u32 = @intCast(verbatim_strip);
                try appendSourceSliceWithLinkOverlays(
                    allocator,
                    out_buf,
                    source,
                    cont_s + sub_offset,
                    cont_e,
                    link_overlays,
                );
            }
        } else {
            if (prose_acc.items.len > 0) try prose_acc.append(allocator, ' ');
            const sub_offset: u32 = @intCast(lead_sp);
            try appendSourceSliceWithLinkOverlays(
                allocator,
                &prose_acc,
                source,
                cont_s + sub_offset,
                cont_e,
                link_overlays,
            );
            prev_allows_list_or_quote = endsParagraphBeforeBlockMarker(
                std.mem.trimEnd(u8, prose_acc.items, " \t"),
            );
        }
    }

    if (prose_acc.items.len > 0) {
        try flushProseAcc(
            allocator,
            out_buf,
            prose_acc.items,
            header_buf.items,
            header_cols,
            cont_prefix_cols,
            indent_spaces,
            max_cols,
            line_ending,
            is_first_emitted_line,
            &has_opened_header_line,
            &cur_line_cols,
        );
    } else if (!has_opened_header_line) {
        if (!is_first_emitted_line.*) try out_buf.appendSlice(allocator, line_ending);
        is_first_emitted_line.* = false;
        try appendSpaces(allocator, out_buf, indent_spaces);
        try out_buf.appendSlice(allocator, "/| ");
        try out_buf.appendSlice(allocator, header_buf.items);
    }
}

/// Returns `true` when `prefix` (the line slice before `[`) is a GFM task-list marker (`- `, `* `, `+ `, `1. `, `> - `).
fn isGfmTaskListPrefix(prefix: []const u8) bool {
    var cursor: usize = 0;
    while (cursor < prefix.len) {
        if (prefix[cursor] == ' ' or prefix[cursor] == '\t' or prefix[cursor] == '>') {
            cursor += 1;
        } else {
            break;
        }
    }
    if (cursor >= prefix.len) return false;
    if (prefix[cursor] == '-' or prefix[cursor] == '*' or prefix[cursor] == '+') {
        cursor += 1;
    } else if (std.ascii.isDigit(prefix[cursor])) {
        var digits: usize = 0;
        while (cursor < prefix.len and std.ascii.isDigit(prefix[cursor]) and digits < 9) : (cursor += 1) {
            digits += 1;
        }
        if (digits == 0 or cursor >= prefix.len or (prefix[cursor] != '.' and prefix[cursor] != ')')) {
            return false;
        }
        cursor += 1;
    } else {
        return false;
    }
    if (cursor >= prefix.len) return false;
    while (cursor < prefix.len) : (cursor += 1) {
        if (prefix[cursor] != ' ' and prefix[cursor] != '\t') return false;
    }
    return true;
}

/// Extracts the normalized label of a CommonMark `[ref]: url` link reference definition line, or `null` if not one.
fn extractCommonMarkLinkRefDefLabel(line_content: []const u8) ?[]const u8 {
    const trimmed = std.mem.trimStart(u8, line_content, " \t");
    if (trimmed.len < 4 or trimmed[0] != '[') return null;

    var scan: usize = 1;
    while (scan < trimmed.len and trimmed[scan] != ']' and trimmed[scan] != '[') : (scan += 1) {}
    if (scan >= trimmed.len or trimmed[scan] != ']') return null;
    if (scan + 1 >= trimmed.len or trimmed[scan + 1] != ':') return null;
    if (scan + 2 < trimmed.len and trimmed[scan + 2] != ' ' and trimmed[scan + 2] != '\t') return null;

    var label = std.mem.trim(u8, trimmed[1..scan], " \t");
    if (label.len >= 3 and label[0] == '`' and label[label.len - 1] == '`') {
        label = std.mem.trim(u8, label[1 .. label.len - 1], " \t");
    }
    if (label.len == 0) return null;
    return label;
}

/// Scans `line_span` starting at `scan_start_byte` (skipping any `DocEntry` header) for intra-doc `[SymbolPath]` links.
fn scanLineDocLinksFromOffset(
    allocator: std.mem.Allocator,
    source: []const u8,
    line_span: DocLineSpan,
    scan_start_byte: u32,
    line_rel: u16,
    saturated: *bool,
    out_links: *std.ArrayListUnmanaged(DocLinkSpan),
) !void {
    if (line_span.flags.in_code_fence or line_span.flags.is_fence_delimiter or line_span.flags.is_blank) {
        return;
    }
    const line_content_s: usize = @min(@as(usize, line_span.contentStartByte()), source.len);
    const content_s: usize = @min(@max(@as(usize, scan_start_byte), line_content_s), source.len);
    const content_e: usize = @min(@max(@as(usize, line_span.contentEndByte()), content_s), source.len);
    const content = source[content_s..content_e];
    const full_line_content = source[line_content_s..content_e];
    const base_rel_in_line = content_s - line_content_s;

    var cursor: usize = 0;
    while (cursor < content.len) {
        // Skip inline backtick code spans `` `…` `` outside `[`:
        if (content[cursor] == '`') {
            var tick_len: usize = 0;
            while (cursor + tick_len < content.len and content[cursor + tick_len] == '`') : (tick_len += 1) {}
            var close_scan = cursor + tick_len;
            var found_end: ?usize = null;
            while (close_scan < content.len) {
                if (content[close_scan] == '`') {
                    var close_ticks: usize = 0;
                    while (close_scan + close_ticks < content.len and content[close_scan + close_ticks] == '`') : (close_ticks += 1) {}
                    if (close_ticks == tick_len) {
                        found_end = close_scan + close_ticks;
                        break;
                    }
                    close_scan += close_ticks;
                } else {
                    close_scan += 1;
                }
            }
            if (found_end) |end_pos| {
                cursor = end_pos;
                continue;
            }
            // CommonMark §6.1: an unmatched backtick run is literal text; continue scanning after it:
            cursor += tick_len;
            continue;
        }

        if (content[cursor] != '[') {
            cursor += 1;
            continue;
        }

        const open_pos = cursor;
        if (open_pos > 0) {
            const prev_ch = content[open_pos - 1];
            if (prev_ch == '!') {
                if (findBalancedCloseOnLine(content, open_pos, '[', ']')) |img_rb| {
                    if (img_rb + 1 < content.len and content[img_rb + 1] == '(') {
                        cursor = if (findBalancedCloseOnLine(content, img_rb + 1, '(', ')')) |img_rp|
                            img_rp + 1
                        else
                            img_rb + 2;
                        continue;
                    }
                    if (img_rb + 1 < content.len and content[img_rb + 1] == '[') {
                        cursor = if (findBalancedCloseOnLine(content, img_rb + 1, '[', ']')) |img_ref_rb|
                            img_ref_rb + 1
                        else
                            img_rb + 2;
                        continue;
                    }
                }
                cursor += 1;
                continue;
            }
            if (prev_ch == '\\' or prev_ch == '&' or
                prev_ch == '[' or prev_ch == ']' or prev_ch == ')' or prev_ch == '>' or
                isAsciiIdentCont(prev_ch))
            {
                cursor += 1;
                continue;
            }
        }

        var has_inner_backticks = false;
        var target_rel_start: usize = open_pos + 1;
        var target_rel_end: usize = open_pos + 1;
        var close_pos_opt: ?usize = null;

        if (open_pos + 3 < content.len and content[open_pos + 1] == '`') {
            var scan_bt = open_pos + 2;
            while (scan_bt < content.len and content[scan_bt] != '`' and content[scan_bt] != ']') : (scan_bt += 1) {}
            if (scan_bt + 1 < content.len and content[scan_bt] == '`' and content[scan_bt + 1] == ']') {
                has_inner_backticks = true;
                target_rel_start = open_pos + 2;
                target_rel_end = scan_bt;
                close_pos_opt = scan_bt + 1;
            }
        } else {
            var scan_rb = open_pos + 1;
            while (scan_rb < content.len and content[scan_rb] != ']' and
                content[scan_rb] != '[' and content[scan_rb] != '`') : (scan_rb += 1)
            {}
            if (scan_rb < content.len and content[scan_rb] == ']') {
                target_rel_start = open_pos + 1;
                target_rel_end = scan_rb;
                close_pos_opt = scan_rb;
            }
        }

        const close_pos = close_pos_opt orelse {
            cursor += 1;
            continue;
        };

        // Reject Markdown `[text](url)`, `[text][ref]`, line-leading `[ref]: url`, and GFM `- [x]` checkboxes:
        if (close_pos + 1 < content.len and content[close_pos + 1] == '(') {
            cursor = if (findBalancedCloseOnLine(content, close_pos + 1, '(', ')')) |rp_pos|
                rp_pos + 1
            else
                close_pos + 2;
            continue;
        }
        if (close_pos + 1 < content.len and content[close_pos + 1] == '[') {
            cursor = if (findBalancedCloseOnLine(content, close_pos + 1, '[', ']')) |rb_pos|
                rb_pos + 1
            else
                close_pos + 2;
            continue;
        }
        if (close_pos + 1 < content.len and content[close_pos + 1] == ':' and
            std.mem.trimStart(u8, full_line_content[0 .. base_rel_in_line + open_pos], " \t").len == 0)
        {
            if (close_pos + 2 == content.len or content[close_pos + 2] == ' ' or content[close_pos + 2] == '\t') {
                return;
            }
            cursor = close_pos + 1;
            continue;
        }

        const target_text = content[target_rel_start..target_rel_end];
        if (!has_inner_backticks and target_text.len == 1 and
            (target_text[0] == 'x' or target_text[0] == 'X') and
            (close_pos + 1 == content.len or content[close_pos + 1] == ' ' or content[close_pos + 1] == '\t') and
            isGfmTaskListPrefix(full_line_content[0 .. base_rel_in_line + open_pos]))
        {
            cursor = close_pos + 1;
            continue;
        }
        if (classifyDocLinkTarget(target_text, has_inner_backticks)) |link_meta| {
            try out_links.append(allocator, .{
                .raw_open_bracket_byte = @intCast(content_s + open_pos),
                .target_start_byte = @intCast(content_s + target_rel_start),
                .raw_total_byte_len = clampU16WithSaturation((close_pos + 1) - open_pos, saturated),
                .target_byte_len = clampU16WithSaturation(target_text.len, saturated),
                .meta = link_meta,
                .line_rel = line_rel,
            });
        }
        cursor = close_pos + 1;
    }
}

/// Appends one parsed `DocBlock` (`is_module_doc` or attached to `attached_cst`) into `ast`.
fn appendParsedDocBlock(
    ast: *DocAst,
    source: []const u8,
    raw_lines: []const RawGapComment,
    is_module_doc: bool,
    attached_cst: CstNodeIndex,
) !DocBlockId {
    const allocator = ast.allocator;
    const first_line_idx: u32 = @intCast(ast.lines.items.len);
    const first_entry_idx: u32 = @intCast(ast.entries.len);
    const first_link_idx: u32 = @intCast(ast.links.items.len);

    var saturated = false;
    var has_trailing_directive = false;
    var has_non_canonical = false;

    var active_fence_char: u8 = 0;
    var active_fence_len: usize = 0;
    var active_fence_base_indent: usize = 0;
    var pre_in_entry_ctx = false;
    var running_virtual_byte: u32 = 0;

    // [1] Populate `DocLineSpan` rows, CommonMark fence flags, and trailing `// corex check:` splits:
    for (raw_lines) |raw_comment| {
        const raw_s: usize = @min(@as(usize, raw_comment.start_byte), source.len);
        const raw_e: usize = @min(@max(@as(usize, raw_comment.end_byte), raw_s), source.len);
        const raw_slice = source[raw_s..raw_e];
        const prefix_len: u8 = if (raw_slice.len >= 3 and raw_slice[2] == ' ') 3 else 2;
        const body_raw = raw_slice[@min(@as(usize, prefix_len), raw_slice.len)..];
        const raw_lead_spaces = countLeadingSpaces(body_raw);
        const trimmed_left = body_raw[raw_lead_spaces..];

        var in_fence = false;
        var is_fence_delim = false;
        if (active_fence_char == 0) {
            // CommonMark §4.5 & Phase 11.4h: fences open at `0..3` spaces in prose, or `2..7` spaces inside an entry:
            if (raw_lead_spaces <= 3 or
                (pre_in_entry_ctx and raw_lead_spaces >= DOC_ENTRY_CONT_SPACES and raw_lead_spaces <= 7))
            {
                if (matchOpeningCodeFence(trimmed_left)) |opened| {
                    active_fence_char = opened.fence_char;
                    active_fence_len = opened.run_len;
                    active_fence_base_indent = if (pre_in_entry_ctx and raw_lead_spaces >= DOC_ENTRY_CONT_SPACES)
                        @min(raw_lead_spaces, 4)
                    else
                        0;
                    in_fence = true;
                    is_fence_delim = true;
                }
            }
        } else {
            in_fence = true;
            if (raw_lead_spaces <= active_fence_base_indent + 3 and
                isClosingCodeFence(trimmed_left, active_fence_char, active_fence_len))
            {
                is_fence_delim = true;
                active_fence_char = 0;
                active_fence_len = 0;
                if (active_fence_base_indent == 0) pre_in_entry_ctx = false;
                active_fence_base_indent = 0;
            }
        }

        var line_has_check_dir = false;
        var effective_raw_len: usize = raw_slice.len;
        if (!in_fence) {
            if (lint_filter.findEmbeddedCheckDirectiveInDocLine(raw_slice)) |dir_rel_pos| {
                line_has_check_dir = true;
                has_trailing_directive = true;
                effective_raw_len = @max(dir_rel_pos, @as(usize, prefix_len));
            }
        }

        var trimmed_end = effective_raw_len;
        while (trimmed_end > prefix_len and
            (raw_slice[trimmed_end - 1] == ' ' or raw_slice[trimmed_end - 1] == '\t'))
        {
            trimmed_end -= 1;
        }
        if (!line_has_check_dir and trimmed_end < raw_slice.len) {
            has_non_canonical = true;
        }

        const content_slice = raw_slice[@min(@as(usize, prefix_len), trimmed_end)..trimmed_end];
        const is_blank_line = std.mem.trim(u8, content_slice, " \t").len == 0;
        if (is_blank_line) {
            if (!line_has_check_dir and raw_slice.len > 2) {
                has_non_canonical = true;
            }
        } else if (prefix_len == 2) {
            has_non_canonical = true;
        }
        if (!in_fence and !is_fence_delim) {
            if (is_blank_line) {
                pre_in_entry_ctx = false;
            } else {
                const pre_lead = countLeadingSpaces(content_slice);
                if (pre_in_entry_ctx and pre_lead >= DOC_ENTRY_CONT_SPACES) {
                    pre_in_entry_ctx = true;
                } else if (pre_lead <= (if (pre_in_entry_ctx) @as(usize, 1) else @as(usize, 3))) {
                    var dummy_sat = false;
                    pre_in_entry_ctx = tryParseDocEntryHeader(content_slice[pre_lead..], 0, &dummy_sat) != null;
                }
            }
        }
        const clamped_content_len = clampU16WithSaturation(content_slice.len, &saturated);

        try ast.lines.append(allocator, .{
            .raw_start_byte = raw_comment.start_byte,
            .virtual_start_byte = running_virtual_byte,
            .prefix_byte_len = prefix_len,
            .flags = .{
                .is_module_doc = is_module_doc,
                .in_code_fence = in_fence,
                .is_fence_delimiter = is_fence_delim,
                .has_trailing_check_directive = line_has_check_dir,
                .is_blank = is_blank_line,
            },
            .content_byte_len = clamped_content_len,
        });
        running_virtual_byte +|= @as(u32, clamped_content_len) + 1;
    }

    const total_block_lines = ast.lines.items.len - @as(usize, first_line_idx);
    const clamped_line_count = clampU16WithSaturation(total_block_lines, &saturated);
    const block_lines = ast.lines.items[first_line_idx .. first_line_idx + total_block_lines];

    // [2] Scan structured `DocEntry` rows, `+2`-space continuations, and intra-doc `DocLinkSpan`s:
    var active_entry_global_idx: ?usize = null;
    var active_entry_in_fence = false;
    var prev_section_rank: u8 = 0;
    var has_seen_any_entry = false;
    var consecutive_prose_blanks: usize = 0;

    for (block_lines, 0..) |line_span, line_rel| {
        const line_rel_u16 = clampU16WithSaturation(line_rel, &saturated);
        const content_s = line_span.contentStartByte();
        const content_e = line_span.contentEndByte();
        const content_slice = source[content_s..content_e];

        if (line_span.flags.in_code_fence or line_span.flags.is_fence_delimiter) {
            consecutive_prose_blanks = 0;
            if (active_entry_global_idx) |entry_gidx| {
                const lead_sp = countLeadingSpaces(content_slice);
                if (active_entry_in_fence or lead_sp >= DOC_ENTRY_CONT_SPACES) {
                    if (!active_entry_in_fence and lead_sp != DOC_ENTRY_CONT_SPACES) {
                        has_non_canonical = true;
                    }
                    active_entry_in_fence = !line_span.flags.is_fence_delimiter or !active_entry_in_fence;
                    if (line_span.flags.is_fence_delimiter and !line_span.flags.in_code_fence) {
                        active_entry_in_fence = false;
                    }
                    const new_cnt = (@as(usize, line_rel) + 1) -
                        @as(usize, ast.entries.items(.first_line_rel)[entry_gidx]);
                    ast.entries.items(.entry_line_count)[entry_gidx] = clampU16WithSaturation(new_cnt, &saturated);
                } else {
                    active_entry_global_idx = null;
                    active_entry_in_fence = false;
                    if (has_seen_any_entry) has_non_canonical = true;
                }
            } else if (has_seen_any_entry) {
                has_non_canonical = true;
            }
            continue;
        }
        active_entry_in_fence = false;

        if (line_span.flags.is_blank) {
            if (!has_seen_any_entry) {
                consecutive_prose_blanks += 1;
                if (line_rel == 0 or consecutive_prose_blanks >= 2) {
                    has_non_canonical = true;
                }
            } else {
                has_non_canonical = true;
            }
            continue;
        }
        consecutive_prose_blanks = 0;

        const lead_spaces = countLeadingSpaces(content_slice);
        const max_hdr_lead: usize = if (active_entry_global_idx != null) 1 else 3;
        if (lead_spaces <= max_hdr_lead) {
            if (tryParseDocEntryHeader(
                content_slice[lead_spaces..],
                content_s + @as(u32, @intCast(lead_spaces)),
                &saturated,
            )) |parsed_hdr| {
                active_entry_global_idx = ast.entries.len;
                const doc_entry = DocEntry{
                    .sigil_start_byte = parsed_hdr.sigil_start_byte,
                    .header_end_byte = parsed_hdr.header_end_byte,
                    .name_start_byte = parsed_hdr.name_start_byte,
                    .name_byte_len = parsed_hdr.name_byte_len,
                    .first_line_rel = line_rel_u16,
                    .entry_line_count = 1,
                    .pasted_type_byte_len = parsed_hdr.pasted_type_byte_len,
                    .kind = parsed_hdr.kind,
                    .recovery = parsed_hdr.recovery,
                    .flags = parsed_hdr.flags,
                    .sigil_byte_len = parsed_hdr.sigil_byte_len,
                };
                try ast.entries.append(allocator, doc_entry);

                if (!has_seen_any_entry) {
                    has_seen_any_entry = true;
                    if (line_rel > 0 and !block_lines[line_rel - 1].flags.is_blank) {
                        has_non_canonical = true;
                    }
                }
                if (parsed_hdr.recovery != .none or lead_spaces > 0) {
                    has_non_canonical = true;
                }
                const cur_rank = entryCanonicalSectionRank(doc_entry, doc_entry.flags.is_generic_param);
                if (cur_rank < prev_section_rank) {
                    has_non_canonical = true;
                }
                prev_section_rank = cur_rank;

                // Scan intra-doc `[SymbolPath]` links strictly in the post-header body (`[HIGH-2]`):
                try scanLineDocLinksFromOffset(
                    allocator,
                    source,
                    line_span,
                    parsed_hdr.header_end_byte,
                    line_rel_u16,
                    &saturated,
                    &ast.links,
                );
                continue;
            }
        }

        try scanLineDocLinksFromOffset(
            allocator,
            source,
            line_span,
            content_s,
            line_rel_u16,
            &saturated,
            &ast.links,
        );

        if (active_entry_global_idx) |entry_gidx| {
            if (lead_spaces >= DOC_ENTRY_CONT_SPACES) {
                const new_cnt = (@as(usize, line_rel) + 1) -
                    @as(usize, ast.entries.items(.first_line_rel)[entry_gidx]);
                ast.entries.items(.entry_line_count)[entry_gidx] = clampU16WithSaturation(new_cnt, &saturated);
                if (lead_spaces != DOC_ENTRY_CONT_SPACES and
                    !isEntryContinuationLineVerbatim(source, block_lines, ast.getEntry(entry_gidx), line_rel))
                {
                    has_non_canonical = true;
                }
                continue;
            }
            active_entry_global_idx = null;
        }
        if (has_seen_any_entry) {
            has_non_canonical = true;
        }
    }

    if (total_block_lines > 0 and block_lines[total_block_lines - 1].flags.is_blank) {
        has_non_canonical = true;
    }

    // Filter out single-segment intra-doc links matching a CommonMark `[ref]: url` definition in this block:
    if (ast.links.items.len > first_link_idx) {
        var ref_def_set: std.StringHashMapUnmanaged(void) = .empty;
        var ref_def_keys: std.ArrayListUnmanaged([]u8) = .empty;
        defer {
            for (ref_def_keys.items) |owned_key| allocator.free(owned_key);
            ref_def_keys.deinit(allocator);
            ref_def_set.deinit(allocator);
        }

        for (block_lines) |line_span| {
            if (line_span.flags.in_code_fence or line_span.flags.is_fence_delimiter or line_span.flags.is_blank) {
                continue;
            }
            const line_text = source[line_span.contentStartByte()..line_span.contentEndByte()];
            if (extractCommonMarkLinkRefDefLabel(line_text)) |raw_label| {
                const lower_key = try allocator.alloc(u8, raw_label.len);
                for (raw_label, 0..) |ch_byte, idx| {
                    lower_key[idx] = std.ascii.toLower(ch_byte);
                }
                const gop = try ref_def_set.getOrPut(allocator, lower_key);
                if (gop.found_existing) {
                    allocator.free(lower_key);
                } else {
                    try ref_def_keys.append(allocator, lower_key);
                }
            }
        }

        if (ref_def_set.count() > 0) {
            var write_idx: usize = first_link_idx;
            var lower_stack: [128]u8 = undefined;
            for (ast.links.items[first_link_idx..]) |cand_link| {
                var is_ref_def_match = false;
                if (!cand_link.meta.has_slash_module and cand_link.meta.segment_count == 1) {
                    const target_txt = cand_link.targetSlice(source);
                    if (target_txt.len <= lower_stack.len) {
                        for (target_txt, 0..) |ch_byte, idx| {
                            lower_stack[idx] = std.ascii.toLower(ch_byte);
                        }
                        is_ref_def_match = ref_def_set.contains(lower_stack[0..target_txt.len]);
                    } else {
                        const heap_lower = try allocator.alloc(u8, target_txt.len);
                        defer allocator.free(heap_lower);
                        for (target_txt, 0..) |ch_byte, idx| {
                            heap_lower[idx] = std.ascii.toLower(ch_byte);
                        }
                        is_ref_def_match = ref_def_set.contains(heap_lower);
                    }
                }
                if (!is_ref_def_match) {
                    ast.links.items[write_idx] = cand_link;
                    write_idx += 1;
                }
            }
            ast.links.items.len = write_idx;
        }
    }

    const total_block_entries = ast.entries.len - @as(usize, first_entry_idx);
    const total_block_links = ast.links.items.len - @as(usize, first_link_idx);
    const clamped_entry_count = clampU16WithSaturation(total_block_entries, &saturated);
    const clamped_link_count = clampU16WithSaturation(total_block_links, &saturated);

    // [3] Compute `summary_virtual_end` and `prose_virtual_end` over leading prose lines:
    const prose_line_limit: usize = if (total_block_entries > 0)
        @min(@as(usize, ast.entries.items(.first_line_rel)[first_entry_idx]), total_block_lines)
    else
        total_block_lines;

    var summary_vend: u32 = 0;
    var prose_vend: u32 = 0;
    var seen_summary_line = false;
    var summary_closed = false;
    for (block_lines[0..prose_line_limit]) |prose_line| {
        if (prose_line.flags.is_blank) {
            if (seen_summary_line) summary_closed = true;
            continue;
        }
        seen_summary_line = true;
        prose_vend = prose_line.virtualEndByte();
        if (!summary_closed) {
            summary_vend = prose_line.virtualEndByte();
        }
    }

    const block_id = DocBlockId.fromInt(@intCast(ast.blocks.items.len));
    try ast.blocks.append(allocator, .{
        .attached_cst = attached_cst,
        .first_line = first_line_idx,
        .first_entry = first_entry_idx,
        .first_link = first_link_idx,
        .summary_virtual_end = summary_vend,
        .prose_virtual_end = prose_vend,
        .line_count = clamped_line_count,
        .entry_count = clamped_entry_count,
        .link_count = clamped_link_count,
        .flags = .{
            .is_module_doc = is_module_doc,
            .has_non_canonical_order = has_non_canonical,
            .has_trailing_check_directive = has_trailing_directive,
            .has_u16_saturation = saturated,
        },
    });
    return block_id;
}

/// Extracts the single identifier parameter name from a `.fn_param` or `.type_param` CST subtree (`""` for `self`/wildcards).
fn extractSingleParamIdentFromCst(
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    param_cst: CstNodeIndex,
    is_generic_param: bool,
) []const u8 {
    const start_idx: usize = param_cst.asInt();
    const rec = cst_arena.getNode(param_cst);
    const end_idx: usize = @min(start_idx + @max(@as(usize, rec.subtree_size), 1), cst_arena.countNodes());
    const tok_total = token_buffer.countTokens();

    var cursor = start_idx + 1;
    while (cursor < end_idx) {
        const sub_rec = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
        if (sub_rec.kind == .attribute) {
            cursor += @max(@as(usize, sub_rec.subtree_size), 1);
            continue;
        }
        if (sub_rec.kind == .named_type) return "";
        const is_leaf = sub_rec.subtree_size <= 1 and !sub_rec.flags.is_bracketed;
        if (is_leaf and !sub_rec.flags.is_missing_or_injected and
            !sub_rec.token.isNone() and sub_rec.token.asInt() < tok_total)
        {
            const tok_rec = token_buffer.getToken(sub_rec.token);
            if (tok_rec.kind == .colon or tok_rec.kind == .eq or tok_rec.kind == .dot or
                tok_rec.kind == .kw_self_type or tok_rec.kind == .comma or
                tok_rec.kind == .rparen or tok_rec.kind == .rbracket)
            {
                return "";
            }
            if (!is_generic_param and tok_rec.kind == .kw_self_val) return "";
            if (tok_rec.kind == .kw_const or tok_rec.kind == .kw_var or tok_rec.kind == .kw_mut or
                tok_rec.kind == .kw_own or tok_rec.kind == .kw_comptime or tok_rec.kind == .amp)
            {
                cursor += 1;
                continue;
            }
            if (isIdentTokenKind(tok_rec.kind)) {
                const start_b: usize = @min(@as(usize, tok_rec.byte_offset), source.len);
                const end_b: usize = @min(start_b + @as(usize, tok_rec.byte_len), source.len);
                return source[start_b..end_b];
            }
        }
        cursor += 1;
    }
    return "";
}

// ------------------------------------- PUBLIC API --------------------------------------

/// Returns `true` if `segment` is a non-empty valid CoreX ASCII identifier (`[A-Za-z_][A-Za-z0-9_]*`).
pub fn isValidAsciiIdent(segment: []const u8) bool {
    if (segment.len == 0 or !isAsciiIdentStart(segment[0])) return false;
    for (segment[1..]) |ch_byte| {
        if (!isAsciiIdentCont(ch_byte)) return false;
    }
    return true;
}

/// Counts Unicode codepoints in `utf8_slice`, falling back to byte length on malformed UTF-8.
pub inline fn countUtf8CodepointsLossy(utf8_slice: []const u8) usize {
    return std.unicode.utf8CountCodepoints(utf8_slice) catch utf8_slice.len;
}

/// Checks whether `trimmed_line` opens a CommonMark code fence (```` ``` ```` or `~~~`), returning `(fence_char, run_len)`.
pub fn matchOpeningCodeFence(trimmed_line: []const u8) ?struct { fence_char: u8, run_len: usize } {
    if (trimmed_line.len < 3) return null;
    const first_ch = trimmed_line[0];
    if (first_ch != '`' and first_ch != '~') return null;
    var run_len: usize = 0;
    while (run_len < trimmed_line.len and trimmed_line[run_len] == first_ch) : (run_len += 1) {}
    if (run_len < 3) return null;
    if (first_ch == '`') {
        if (std.mem.indexOfScalar(u8, trimmed_line[run_len..], '`') != null) return null;
    }
    return .{ .fence_char = first_ch, .run_len = run_len };
}

/// Checks whether `trimmed_line` closes an active CommonMark code fence (`active_char`, `>= active_len`).
pub fn isClosingCodeFence(trimmed_line: []const u8, active_char: u8, active_len: usize) bool {
    if (trimmed_line.len < active_len or trimmed_line[0] != active_char) return false;
    var run_len: usize = 0;
    while (run_len < trimmed_line.len and trimmed_line[run_len] == active_char) : (run_len += 1) {}
    if (run_len < active_len) return false;
    return std.mem.trim(u8, trimmed_line[run_len..], " \t").len == 0;
}

/// Immutable per-file zero-copy SoA docstring arena cached at `QueryStage.parse_doc_ast(FileId)`.
pub const DocAst = struct {
    /// Backing allocator owning the flat SoA tables.
    allocator: std.mem.Allocator,
    /// Owning source file identifier.
    file_id: FileId,
    /// File-top `/#` module docstring block handle (`.none` when absent).
    module_doc_block: DocBlockId = .none,
    /// Contiguous `32 B` `DocBlock` table; item blocks are sorted by ascending `attached_cst.asInt()`.
    blocks: std.ArrayListUnmanaged(DocBlock) = .empty,
    /// Contiguous `12 B` `DocLineSpan` table across all blocks in the file.
    lines: std.ArrayListUnmanaged(DocLineSpan) = .empty,
    /// Zero-padding `24 B` Structure-of-Arrays `DocEntry` table across all blocks in the file.
    entries: std.MultiArrayList(DocEntry) = .empty,
    /// Contiguous `16 B` `DocLinkSpan` table across all blocks in the file.
    links: std.ArrayListUnmanaged(DocLinkSpan) = .empty,

    /// Initializes an empty `DocAst` bound to `allocator` and `file_id`.
    pub fn init(allocator: std.mem.Allocator, file_id: FileId) DocAst {
        return .{
            .allocator = allocator,
            .file_id = file_id,
        };
    }

    /// Releases all owned SoA buffers back to `self.allocator`.
    pub fn deinit(self: *DocAst) void {
        self.blocks.deinit(self.allocator);
        self.lines.deinit(self.allocator);
        self.entries.deinit(self.allocator);
        self.links.deinit(self.allocator);
        self.* = undefined;
    }

    /// Returns the `DocBlock` record for `block_id` (`null` if `.none` or out of bounds).
    pub inline fn getBlock(self: *const DocAst, block_id: DocBlockId) ?DocBlock {
        if (block_id.isNone() or block_id.asInt() >= self.blocks.items.len) return null;
        return self.blocks.items[block_id.asInt()];
    }

    /// Returns the `DocLineSpan` slice belonging to `block`.
    pub inline fn blockLines(self: *const DocAst, block: DocBlock) []const DocLineSpan {
        const start_i: usize = @min(@as(usize, block.first_line), self.lines.items.len);
        const end_i: usize = @min(start_i + @as(usize, block.line_count), self.lines.items.len);
        return self.lines.items[start_i..end_i];
    }

    /// Returns the `DocLinkSpan` slice belonging to `block`.
    pub inline fn blockLinks(self: *const DocAst, block: DocBlock) []const DocLinkSpan {
        const start_i: usize = @min(@as(usize, block.first_link), self.links.items.len);
        const end_i: usize = @min(start_i + @as(usize, block.link_count), self.links.items.len);
        return self.links.items[start_i..end_i];
    }

    /// Fetches `DocEntry` at global index `global_entry_idx` by value in $O(1)$ time.
    pub inline fn getEntry(self: *const DocAst, global_entry_idx: usize) DocEntry {
        return self.entries.get(global_entry_idx);
    }

    /// Looks up the attached `DocBlockId` for `cst_idx` in $O(\log B)$ binary search with `0 B` side-map overhead.
    pub fn blockForCst(self: *const DocAst, cst_idx: CstNodeIndex) DocBlockId {
        if (cst_idx.isNone() or self.blocks.items.len == 0) return .none;
        const item_start: usize = if (!self.module_doc_block.isNone() and
            self.module_doc_block.asInt() == 0 and
            self.blocks.items[0].attached_cst.isNone())
            1
        else
            0;
        if (item_start >= self.blocks.items.len) return .none;

        const target_raw = cst_idx.asInt();
        var low: usize = item_start;
        var high: usize = self.blocks.items.len;
        while (low < high) {
            const mid = low + (high - low) / 2;
            const mid_cst = self.blocks.items[mid].attached_cst.asInt();
            if (mid_cst == target_raw) {
                return DocBlockId.fromInt(@intCast(mid));
            } else if (mid_cst < target_raw) {
                low = mid + 1;
            } else {
                high = mid;
            }
        }
        return .none;
    }

    /// Maps a virtual `\n`-joined byte offset `virtual_byte` inside `block_id` to its exact file byte ($\Phi_B$, $O(\log L)$).
    pub fn virtualToSourceByte(self: *const DocAst, block_id: DocBlockId, virtual_byte: u32) ?u32 {
        const block = self.getBlock(block_id) orelse return null;
        const lines_slice = self.blockLines(block);
        if (lines_slice.len == 0) return null;

        const last_line = lines_slice[lines_slice.len - 1];
        if (virtual_byte > last_line.virtualEndByte()) return null;

        var low: usize = 0;
        var high: usize = lines_slice.len;
        while (low + 1 < high) {
            const mid = low + (high - low) / 2;
            if (lines_slice[mid].virtual_start_byte <= virtual_byte) {
                low = mid;
            } else {
                high = mid;
            }
        }
        const matched_line = lines_slice[low];
        const delta = @min(
            virtual_byte - matched_line.virtual_start_byte,
            @as(u32, matched_line.content_byte_len),
        );
        return matched_line.contentStartByte() + delta;
    }

    /// Maps a file byte offset `source_byte` inside `block_id` to its virtual stripped byte ($\Phi_B^{-1}$, $O(\log L)$).
    pub fn sourceToVirtualByte(self: *const DocAst, block_id: DocBlockId, source_byte: u32) ?u32 {
        const block = self.getBlock(block_id) orelse return null;
        const lines_slice = self.blockLines(block);
        if (lines_slice.len == 0 or source_byte < lines_slice[0].raw_start_byte) return null;

        var low: usize = 0;
        var high: usize = lines_slice.len;
        while (low + 1 < high) {
            const mid = low + (high - low) / 2;
            if (lines_slice[mid].raw_start_byte <= source_byte) {
                low = mid;
            } else {
                high = mid;
            }
        }
        const matched_line = lines_slice[low];
        if (source_byte < matched_line.raw_start_byte or source_byte > matched_line.contentEndByte()) {
            return null;
        }
        if (source_byte <= matched_line.contentStartByte()) {
            return matched_line.virtual_start_byte;
        }
        return matched_line.virtual_start_byte + (source_byte - matched_line.contentStartByte());
    }

    /// Returns the inclusive-start, exclusive-end raw file byte span of `block_id` (from line-0 indent start to last line end before `\r?\n`).
    pub fn blockRawByteRange(
        self: *const DocAst,
        source: []const u8,
        block_id: DocBlockId,
        include_first_line_indent: bool,
    ) ?struct { start_byte: u32, end_byte: u32 } {
        const block = self.getBlock(block_id) orelse return null;
        const lines_slice = self.blockLines(block);
        if (lines_slice.len == 0) return null;

        var start_b: usize = @min(@as(usize, lines_slice[0].raw_start_byte), source.len);
        if (include_first_line_indent) {
            while (start_b > 0 and (source[start_b - 1] == ' ' or source[start_b - 1] == '\t')) {
                start_b -= 1;
            }
        }
        const last_line = lines_slice[lines_slice.len - 1];
        const end_b = findRawPhysicalLineEnd(source, last_line.raw_start_byte);
        return .{
            .start_byte = @intCast(start_b),
            .end_byte = @max(@as(u32, @intCast(start_b)), end_b),
        };
    }
};

/// Scans `line_span` for zero-false-positive `[SymbolPath]` / `` [`SymbolPath`] `` links and appends to `out_links`.
pub fn scanLineDocLinks(
    allocator: std.mem.Allocator,
    source: []const u8,
    line_span: DocLineSpan,
    line_rel: u16,
    saturated: *bool,
    out_links: *std.ArrayListUnmanaged(DocLinkSpan),
) !void {
    return scanLineDocLinksFromOffset(
        allocator,
        source,
        line_span,
        line_span.contentStartByte(),
        line_rel,
        saturated,
        out_links,
    );
}

/// Coalescing-proof raw-gap sub-scanner building the file's `DocAst` directly from `source`, `token_buffer`, and `cst_arena`.
pub fn parseFileDocAst(
    allocator: std.mem.Allocator,
    file_id: FileId,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    ast_arena_opt: ?*const AstArena,
) !DocAst {
    var result = DocAst.init(allocator, file_id);
    errdefer result.deinit();

    const total_tokens = token_buffer.countTokens();
    if (total_tokens == 0 or source.len == 0) return result;

    const doc_target_for_tok = try allocator.alloc(CstNodeIndex, total_tokens);
    defer allocator.free(doc_target_for_tok);
    @memset(doc_target_for_tok, .none);

    const is_error_hole_tok = try allocator.alloc(bool, total_tokens);
    defer allocator.free(is_error_hole_tok);
    @memset(is_error_hole_tok, false);

    const cst_count = cst_arena.countNodes();
    var cst_i: usize = 0;
    while (cst_i < cst_count) : (cst_i += 1) {
        const cst_id = CstNodeIndex.fromInt(@intCast(cst_i));
        const rec = cst_arena.getNode(cst_id);
        const sub_end = @min(cst_i + @max(@as(usize, rec.subtree_size), 1), cst_count);

        if (rec.kind == .invalid_parse_subtree) {
            var sub_i = cst_i;
            while (sub_i < sub_end) : (sub_i += 1) {
                const sub_rec = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(sub_i)));
                if (!sub_rec.token.isNone() and sub_rec.token.asInt() < total_tokens) {
                    is_error_hole_tok[sub_rec.token.asInt()] = true;
                }
            }
            continue;
        }
        if (rec.kind.isDocumentable() and !rec.token.isNone() and rec.token.asInt() < total_tokens) {
            if (doc_target_for_tok[rec.token.asInt()].isNone()) {
                doc_target_for_tok[rec.token.asInt()] = cst_id;
            }
        }
    }

    if (ast_arena_opt) |ast_arena| {
        const ast_count = ast_arena.countNodes();
        var ast_i: usize = 0;
        while (ast_i < ast_count) : (ast_i += 1) {
            const ast_id = NodeIndex.fromInt(@intCast(ast_i));
            const tag = ast_arena.getNode(ast_id).tag;
            if (tag == .item_hole or tag == .stmt_hole) {
                const orig_cst = ast_arena.getCstOrigin(ast_id);
                if (!orig_cst.isNone() and orig_cst.asInt() < cst_count) {
                    const hole_start: usize = orig_cst.asInt();
                    const hole_rec = cst_arena.getNode(orig_cst);
                    const hole_end = @min(hole_start + @max(@as(usize, hole_rec.subtree_size), 1), cst_count);
                    var sub_i = hole_start;
                    while (sub_i < hole_end) : (sub_i += 1) {
                        const sub_rec = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(sub_i)));
                        if (!sub_rec.token.isNone() and sub_rec.token.asInt() < total_tokens) {
                            is_error_hole_tok[sub_rec.token.asInt()] = true;
                        }
                    }
                }
            }
        }
    }

    var gap_comments: std.ArrayListUnmanaged(RawGapComment) = .empty;
    defer gap_comments.deinit(allocator);
    var mod_doc_comments: std.ArrayListUnmanaged(RawGapComment) = .empty;
    defer mod_doc_comments.deinit(allocator);

    var prev_tok_end: usize = 0;
    var real_ordinal: usize = 0;
    var tok_raw: usize = 0;
    while (tok_raw < total_tokens) : (tok_raw += 1) {
        const tok_id = TokenIndex.fromInt(@intCast(tok_raw));
        const tok_rec = token_buffer.getToken(tok_id);
        if (isSynthesizedCarrierToken(tok_rec)) continue;

        const region_start: usize = @min(prev_tok_end, source.len);
        const region_end: usize = @min(@as(usize, tok_rec.byte_offset), source.len);
        defer {
            prev_tok_end = @min(@as(usize, tok_rec.byte_offset) + @as(usize, tok_rec.byte_len), source.len);
            real_ordinal += 1;
        }
        if (region_start >= region_end) continue;

        var cursor: usize = region_start;
        if (real_ordinal > 0) {
            // Skip same-line trailing trivia belonging to the preceding token:
            while (cursor < region_end) {
                const ch_byte = source[cursor];
                if (ch_byte == ' ' or ch_byte == '\t') {
                    cursor += 1;
                } else if (ch_byte == '\r') {
                    cursor += 1;
                    if (cursor < region_end and source[cursor] == '\n') cursor += 1;
                    break;
                } else if (ch_byte == '\n') {
                    cursor += 1;
                    break;
                } else if (ch_byte == '/' and cursor + 1 < region_end and source[cursor + 1] == '*') {
                    var crossed_nl = false;
                    cursor = skipBlockCommentInGap(source, cursor, region_end, &crossed_nl);
                    if (crossed_nl) break;
                } else if (ch_byte == '/' and cursor + 1 < region_end and
                    (source[cursor + 1] == '/' or source[cursor + 1] == '|' or source[cursor + 1] == '#'))
                {
                    cursor += 2;
                    while (cursor < region_end and source[cursor] != '\n' and source[cursor] != '\r') : (cursor += 1) {}
                    if (cursor < region_end and source[cursor] == '\r') {
                        cursor += 1;
                        if (cursor < region_end and source[cursor] == '\n') cursor += 1;
                    } else if (cursor < region_end and source[cursor] == '\n') {
                        cursor += 1;
                    }
                    break;
                } else {
                    cursor += 1;
                }
            }
        } else if (cursor == 0) {
            // Skip optional UTF-8 BOM, `#!` shebang, and `---` script frontmatter at file start:
            if (region_end >= 3 and source[0] == 0xEF and source[1] == 0xBB and source[2] == 0xBF) {
                cursor = 3;
            }
            if (cursor + 1 < region_end and source[cursor] == '#' and source[cursor + 1] == '!') {
                cursor += 2;
                while (cursor < region_end and source[cursor] != '\n' and source[cursor] != '\r') : (cursor += 1) {}
                if (cursor < region_end and source[cursor] == '\r') {
                    cursor += 1;
                    if (cursor < region_end and source[cursor] == '\n') cursor += 1;
                } else if (cursor < region_end and source[cursor] == '\n') {
                    cursor += 1;
                }
            }
            if (lexer.matchScriptFrontmatterEnd(source[0..region_end], cursor)) |fm_end| {
                cursor = fm_end;
                if (cursor < region_end and source[cursor] == '\r') {
                    cursor += 1;
                    if (cursor < region_end and source[cursor] == '\n') cursor += 1;
                } else if (cursor < region_end and source[cursor] == '\n') {
                    cursor += 1;
                }
            }
        }

        gap_comments.clearRetainingCapacity();
        while (cursor < region_end) {
            const ch_byte = source[cursor];
            if (ch_byte == ' ' or ch_byte == '\t') {
                cursor += 1;
            } else if (ch_byte == '\r') {
                cursor += 1;
                if (cursor < region_end and source[cursor] == '\n') cursor += 1;
                if (gap_comments.items.len > 0) {
                    gap_comments.items[gap_comments.items.len - 1].newlines_after += 1;
                }
            } else if (ch_byte == '\n') {
                cursor += 1;
                if (gap_comments.items.len > 0) {
                    gap_comments.items[gap_comments.items.len - 1].newlines_after += 1;
                }
            } else if (ch_byte == '/' and cursor + 1 < region_end and source[cursor + 1] == '*') {
                const comment_s: u32 = @intCast(cursor);
                var dummy_nl = false;
                cursor = skipBlockCommentInGap(source, cursor, region_end, &dummy_nl);
                try gap_comments.append(allocator, .{
                    .kind = .ordinary,
                    .start_byte = comment_s,
                    .end_byte = @intCast(cursor),
                    .newlines_after = 0,
                });
            } else if (ch_byte == '/' and cursor + 1 < region_end and
                (source[cursor + 1] == '/' or source[cursor + 1] == '|' or source[cursor + 1] == '#'))
            {
                const comment_s: u32 = @intCast(cursor);
                const second_ch = source[cursor + 1];
                cursor += 2;
                while (cursor < region_end and source[cursor] != '\n' and source[cursor] != '\r') : (cursor += 1) {}
                try gap_comments.append(allocator, .{
                    .kind = if (second_ch == '#') .module_doc else if (second_ch == '|') .outer_doc else .ordinary,
                    .start_byte = comment_s,
                    .end_byte = @intCast(cursor),
                    .newlines_after = 0,
                });
            } else {
                cursor += 1;
            }
        }
        if (gap_comments.items.len == 0) continue;

        // [A] File-top `/#` module doc block (`real_ordinal == 0`, before any `/|` or `//` comment):
        if (real_ordinal == 0) {
            mod_doc_comments.clearRetainingCapacity();
            for (gap_comments.items) |item| {
                if (item.kind != .module_doc) break;
                try mod_doc_comments.append(allocator, item);
                if (item.newlines_after >= 2) break;
            }
            if (mod_doc_comments.items.len > 0) {
                result.module_doc_block = try appendParsedDocBlock(
                    &result,
                    source,
                    mod_doc_comments.items,
                    true,
                    .none,
                );
            }
        }

        // [B] Attached outer `/|` doc block on the outermost documentable CST node at `tok_raw`:
        const target_cst = doc_target_for_tok[tok_raw];
        if (target_cst.isNone() or is_error_hole_tok[tok_raw] or tok_rec.kind == .eof) continue;

        const last_comment = gap_comments.items[gap_comments.items.len - 1];
        if (last_comment.kind != .outer_doc or last_comment.newlines_after >= 2) continue;

        var run_start = gap_comments.items.len - 1;
        while (run_start > 0 and
            gap_comments.items[run_start - 1].kind == .outer_doc and
            gap_comments.items[run_start - 1].newlines_after == 1)
        {
            run_start -= 1;
        }
        _ = try appendParsedDocBlock(
            &result,
            source,
            gap_comments.items[run_start..],
            false,
            target_cst,
        );
    }

    // Ensure item `blocks` are strictly sorted by `attached_cst.asInt()` for `O(log B)` `blockForCst`:
    const item_start: usize = if (!result.module_doc_block.isNone() and
        result.module_doc_block.asInt() == 0 and
        result.blocks.items.len > 0 and
        result.blocks.items[0].attached_cst.isNone())
        1
    else
        0;
    if (result.blocks.items.len > item_start + 1) {
        var is_sorted = true;
        var idx = item_start + 1;
        while (idx < result.blocks.items.len) : (idx += 1) {
            if (result.blocks.items[idx].attached_cst.asInt() <= result.blocks.items[idx - 1].attached_cst.asInt()) {
                is_sorted = false;
                break;
            }
        }
        if (!is_sorted) {
            std.mem.sort(DocBlock, result.blocks.items[item_start..], {}, struct {
                /// Orders `DocBlock` records monotonically by `attached_cst` node index.
                fn lessThan(_: void, lhs: DocBlock, rhs: DocBlock) bool {
                    return lhs.attached_cst.asInt() < rhs.attached_cst.asInt();
                }
            }.lessThan);
        }
    }
    return result;
}

/// Extracts CST generic `[T, const N: usize]` and non-`self` value parameter names in declaration order (`O(P)`).
pub fn extractCstDocSignatureOrder(
    allocator: std.mem.Allocator,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    attached_cst: CstNodeIndex,
) !CstDocSignatureOrder {
    var order = CstDocSignatureOrder{};
    errdefer order.deinit(allocator);

    if (attached_cst.isNone() or attached_cst.asInt() >= cst_arena.countNodes()) return order;
    const root_idx: usize = attached_cst.asInt();
    const root_rec = cst_arena.getNode(attached_cst);
    const end_idx: usize = @min(root_idx + @max(@as(usize, root_rec.subtree_size), 1), cst_arena.countNodes());
    const tok_total = token_buffer.countTokens();

    var has_seen_header_type_params = false;
    var has_seen_header_param_list = false;
    var cursor = root_idx + 1;
    while (cursor < end_idx) {
        const sub_id = CstNodeIndex.fromInt(@intCast(cursor));
        const sub_rec = cst_arena.getNode(sub_id);
        const step_size = @max(@as(usize, sub_rec.subtree_size), 1);

        if (sub_rec.kind == .attribute or sub_rec.kind == .return_type) {
            cursor += step_size;
            continue;
        }
        if (sub_rec.kind == .block or sub_rec.kind == .fn_expr_body) break;
        if (sub_rec.subtree_size <= 1 and !sub_rec.flags.is_bracketed and
            !sub_rec.token.isNone() and sub_rec.token.asInt() < tok_total)
        {
            const tok_kind = token_buffer.getToken(sub_rec.token).kind;
            if (tok_kind == .lbrace or tok_kind == .semi or tok_kind == .fat_arrow) break;
        }

        if (sub_rec.kind == .type_params and !has_seen_header_type_params) {
            has_seen_header_type_params = true;
            const list_end = @min(cursor + step_size, end_idx);
            var tp_cur = cursor + 1;
            while (tp_cur < list_end) {
                const tp_id = CstNodeIndex.fromInt(@intCast(tp_cur));
                const tp_rec = cst_arena.getNode(tp_id);
                if (tp_rec.kind == .type_param) {
                    const tp_name = extractSingleParamIdentFromCst(source, token_buffer, cst_arena, tp_id, true);
                    try order.appendGeneric(allocator, tp_name);
                    tp_cur += @max(@as(usize, tp_rec.subtree_size), 1);
                    continue;
                }
                tp_cur += 1;
            }
            cursor = list_end;
            continue;
        }

        if (sub_rec.kind == .param_list and !has_seen_header_param_list) {
            has_seen_header_param_list = true;
            const list_end = @min(cursor + step_size, end_idx);
            var p_cur = cursor + 1;
            while (p_cur < list_end) {
                const p_id = CstNodeIndex.fromInt(@intCast(p_cur));
                const p_rec = cst_arena.getNode(p_id);
                if (p_rec.kind == .fn_param) {
                    const p_name = extractSingleParamIdentFromCst(source, token_buffer, cst_arena, p_id, false);
                    try order.appendValue(allocator, p_name);
                    p_cur += @max(@as(usize, p_rec.subtree_size), 1);
                    continue;
                }
                p_cur += 1;
            }
            cursor = list_end;
            continue;
        }

        cursor += 1;
    }
    return order;
}

/// Detects the leading space indentation of `block`'s attached CST declaration (or line 0 fallback).
pub fn detectDocBlockIndentSpaces(
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    doc_ast: *const DocAst,
    block_id: DocBlockId,
) usize {
    const block = doc_ast.getBlock(block_id) orelse return 0;
    if (!block.attached_cst.isNone() and block.attached_cst.asInt() < cst_arena.countNodes()) {
        const decl_tok = cst_arena.getNode(block.attached_cst).token;
        if (!decl_tok.isNone() and decl_tok.asInt() < token_buffer.countTokens()) {
            const tok_byte: usize = @min(@as(usize, token_buffer.getToken(decl_tok).byte_offset), source.len);
            var line_start = tok_byte;
            while (line_start > 0 and source[line_start - 1] != '\n' and source[line_start - 1] != '\r') {
                line_start -= 1;
            }
            var spaces: usize = 0;
            for (source[line_start..tok_byte]) |ch_byte| {
                if (ch_byte == ' ') {
                    spaces += 1;
                } else if (ch_byte == '\t') {
                    spaces += 4;
                } else {
                    break;
                }
            }
            return spaces;
        }
    }
    const block_lines = doc_ast.blockLines(block);
    if (block_lines.len == 0) return 0;
    const raw_s: usize = @min(@as(usize, block_lines[0].raw_start_byte), source.len);
    var line_start = raw_s;
    while (line_start > 0 and source[line_start - 1] != '\n' and source[line_start - 1] != '\r') {
        line_start -= 1;
    }
    return raw_s - line_start;
}

/// Formats `block_id` into canonical 5-step CoreX `/|` form (`ADR-27C` & `ADR-29C`), returning an owned UTF-8 slice.
pub fn formatNormalizedDocBlock(
    allocator: std.mem.Allocator,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    doc_ast: *const DocAst,
    block_id: DocBlockId,
    options: DocFormatOptions,
) ![]u8 {
    const block = doc_ast.getBlock(block_id) orelse return allocator.dupe(u8, "");
    const raw_range = doc_ast.blockRawByteRange(source, block_id, true) orelse return allocator.dupe(u8, "");

    // Bail out safely without rewriting on `/#` module blocks or `u16` saturation:
    if (block.flags.is_module_doc or block.flags.has_u16_saturation) {
        return allocator.dupe(u8, source[raw_range.start_byte..raw_range.end_byte]);
    }

    const block_lines = doc_ast.blockLines(block);
    if (block_lines.len == 0) return allocator.dupe(u8, "");

    const indent_spaces = options.indent_spaces orelse detectDocBlockIndentSpaces(
        source,
        token_buffer,
        cst_arena,
        doc_ast,
        block_id,
    );
    const max_cols = if (options.max_cols > 0) options.max_cols else MAX_DOC_COLS;

    // Detect predominant line ending (`"\r\n"` vs `"\n"`) from `block`'s raw byte range:
    const first_raw_end = findRawPhysicalLineEnd(source, block_lines[0].raw_start_byte);
    const line_ending: []const u8 = if (first_raw_end + 1 < source.len and
        source[first_raw_end] == '\r' and source[first_raw_end + 1] == '\n')
        "\r\n"
    else
        "\n";

    var sig_order = try extractCstDocSignatureOrder(
        allocator,
        source,
        token_buffer,
        cst_arena,
        block.attached_cst,
    );
    defer sig_order.deinit(allocator);

    // Mark which lines belong to structured `DocEntry` spans:
    var is_entry_line = try allocator.alloc(bool, block_lines.len);
    defer allocator.free(is_entry_line);
    @memset(is_entry_line, false);

    var entry_at_line = try allocator.alloc(u16, block_lines.len);
    defer allocator.free(entry_at_line);
    @memset(entry_at_line, std.math.maxInt(u16));

    const entry_count: usize = @min(
        @as(usize, block.entry_count),
        doc_ast.entries.len -| @as(usize, block.first_entry),
    );
    var entry_idx: usize = 0;
    while (entry_idx < entry_count) : (entry_idx += 1) {
        const entry = doc_ast.getEntry(@as(usize, block.first_entry) + entry_idx);
        const start_l: usize = @min(@as(usize, entry.first_line_rel), block_lines.len);
        const end_l: usize = @min(start_l + @as(usize, entry.entry_line_count), block_lines.len);
        if (start_l < block_lines.len) {
            entry_at_line[start_l] = @intCast(entry_idx);
        }
        var fill_l = start_l;
        while (fill_l < end_l) : (fill_l += 1) {
            is_entry_line[fill_l] = true;
        }
    }

    var out_buf: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out_buf.deinit(allocator);

    // If any non-entry prose line carries `has_trailing_check_directive` AFTER an entry,
    // or any entry carries `has_trailing_check_directive`, preserve firewall boundaries around directives:
    var has_interleaved_directive_firewall = false;
    if (block.flags.has_trailing_check_directive) {
        var seen_entry = false;
        for (block_lines, 0..) |line_item, line_i| {
            if (is_entry_line[line_i]) {
                seen_entry = true;
                if (line_item.flags.has_trailing_check_directive) {
                    has_interleaved_directive_firewall = true;
                    break;
                }
            } else if (seen_entry and line_item.flags.has_trailing_check_directive) {
                has_interleaved_directive_firewall = true;
                break;
            }
        }
    }

    const buildSortableEntry = struct {
        /// Computes the 3-tuple canonical sort key for `rel_idx` inside `blk`.
        fn make(
            src: []const u8,
            ast_ref: *const DocAst,
            blk: DocBlock,
            rel_idx: u16,
            sig: *const CstDocSignatureOrder,
            overlays: []const EntryPatchOverlay,
        ) SortableEntry {
            const ent = ast_ref.getEntry(@as(usize, blk.first_entry) + @as(usize, rel_idx));
            const ov_opt = findEntryOverlay(overlays, rel_idx);
            const eff_name = if (ov_opt) |ov|
                (ov.override_name orelse ent.nameSlice(src))
            else
                ent.nameSlice(src);

            var is_generic = ent.flags.is_generic_param;
            var match_tier: u8 = 0;
            var order_key: u32 = rel_idx;

            const is_param_like = ent.kind == .param or
                (ent.kind == .foreign_tag_recovery and ent.recovery == .at_param and eff_name.len > 0);
            const is_err_like = ent.kind == .error_variant or
                (ent.kind == .foreign_tag_recovery and ent.recovery == .at_throws and eff_name.len > 0);

            if (is_param_like) {
                if (sig.findGenericIndex(eff_name)) |gen_idx| {
                    is_generic = true;
                    match_tier = 0;
                    order_key = @intCast(gen_idx);
                } else if (sig.findValueIndex(eff_name)) |val_idx| {
                    is_generic = false;
                    match_tier = 0;
                    order_key = @intCast(val_idx);
                } else {
                    is_generic = eff_name.len > 0 and std.ascii.isUpper(eff_name[0]);
                    match_tier = 1;
                    order_key = rel_idx;
                }
            } else if (is_err_like) {
                if (ov_opt) |ov| {
                    if (ov.error_variant_order_key) |sem_key| {
                        match_tier = 0;
                        order_key = sem_key;
                    }
                }
            }

            return .{
                .entry_rel_idx = rel_idx,
                .section_rank = entryCanonicalSectionRank(ent, is_generic),
                .match_tier = match_tier,
                .order_key = order_key,
            };
        }
    }.make;

    const sortEntriesSlice = struct {
        /// Orders `SortableEntry` records by `(section_rank, match_tier, order_key, entry_rel_idx)`.
        fn lessThan(_: void, lhs: SortableEntry, rhs: SortableEntry) bool {
            if (lhs.section_rank != rhs.section_rank) return lhs.section_rank < rhs.section_rank;
            if (lhs.match_tier != rhs.match_tier) return lhs.match_tier < rhs.match_tier;
            if (lhs.order_key != rhs.order_key) return lhs.order_key < rhs.order_key;
            return lhs.entry_rel_idx < rhs.entry_rel_idx;
        }
    }.lessThan;

    var is_first_emitted_line = true;

    if (!has_interleaved_directive_firewall) {
        // [Step 1 & 2] Emit all non-entry prose lines above structured entries, clamping consecutive blank lines to `1`:
        var has_emitted_prose = false;
        var pending_prose_blank = false;
        var prose_fence_char: u8 = 0;
        var prose_fence_len: usize = 0;
        for (block_lines, 0..) |line_item, line_i| {
            if (is_entry_line[line_i]) continue;
            if (line_item.flags.is_blank and !line_item.flags.has_trailing_check_directive) {
                if (has_emitted_prose) pending_prose_blank = true;
                continue;
            }
            if (pending_prose_blank) {
                if (!is_first_emitted_line) try out_buf.appendSlice(allocator, line_ending);
                is_first_emitted_line = false;
                try appendSpaces(allocator, &out_buf, indent_spaces);
                try out_buf.appendSlice(allocator, "/|");
                pending_prose_blank = false;
            }
            if (!is_first_emitted_line) try out_buf.appendSlice(allocator, line_ending);
            is_first_emitted_line = false;
            has_emitted_prose = true;

            const prose_content = source[line_item.contentStartByte()..line_item.contentEndByte()];
            const prose_lead_sp = countLeadingSpaces(prose_content);
            const prose_trimmed_left = prose_content[prose_lead_sp..];
            if (prose_fence_char == 0) {
                if (prose_lead_sp <= 3) {
                    if (matchOpeningCodeFence(prose_trimmed_left)) |opened_fence| {
                        prose_fence_char = opened_fence.fence_char;
                        prose_fence_len = opened_fence.run_len;
                    }
                }
            } else if (prose_lead_sp <= 3 and
                isClosingCodeFence(prose_trimmed_left, prose_fence_char, prose_fence_len))
            {
                prose_fence_char = 0;
                prose_fence_len = 0;
            }

            try appendSpaces(allocator, &out_buf, indent_spaces);
            if (line_item.flags.has_trailing_check_directive) {
                const raw_line_end = findRawPhysicalLineEnd(source, line_item.raw_start_byte);
                const content_s = line_item.contentStartByte();
                if (content_s < raw_line_end) {
                    try out_buf.appendSlice(allocator, "/| ");
                    try appendSourceSliceWithLinkOverlays(
                        allocator,
                        &out_buf,
                        source,
                        content_s,
                        raw_line_end,
                        options.link_overlays,
                    );
                } else {
                    try out_buf.appendSlice(allocator, "/|");
                }
            } else {
                try out_buf.appendSlice(allocator, "/| ");
                try appendSourceSliceWithLinkOverlays(
                    allocator,
                    &out_buf,
                    source,
                    line_item.contentStartByte(),
                    line_item.contentEndByte(),
                    options.link_overlays,
                );
            }
        }

        // Close any unclosed trailing prose code fence before structured entries so Pass 2 never swallows entries:
        if (has_emitted_prose and entry_count > 0) {
            if (prose_fence_char != 0) {
                try out_buf.appendSlice(allocator, line_ending);
                try appendSpaces(allocator, &out_buf, indent_spaces);
                try out_buf.appendSlice(allocator, "/| ");
                try out_buf.appendNTimes(allocator, prose_fence_char, prose_fence_len);
                prose_fence_char = 0;
                prose_fence_len = 0;
            }
            try out_buf.appendSlice(allocator, line_ending);
            try appendSpaces(allocator, &out_buf, indent_spaces);
            try out_buf.appendSlice(allocator, "/|");
        }

        // [Step 3, 4 & 5] Stable 3-tuple sort over `DocEntry` items and greedy `<= 150`-column wrapping:
        if (entry_count > 0) {
            var sort_buf = try allocator.alloc(SortableEntry, entry_count);
            defer allocator.free(sort_buf);
            var idx: usize = 0;
            while (idx < entry_count) : (idx += 1) {
                sort_buf[idx] = buildSortableEntry(
                    source,
                    doc_ast,
                    block,
                    @intCast(idx),
                    &sig_order,
                    options.entry_overlays,
                );
            }
            std.mem.sort(SortableEntry, sort_buf, {}, sortEntriesSlice);

            for (sort_buf) |sorted_item| {
                const entry = doc_ast.getEntry(@as(usize, block.first_entry) + @as(usize, sorted_item.entry_rel_idx));
                try appendFormattedDocEntry(
                    allocator,
                    &out_buf,
                    source,
                    block_lines,
                    entry,
                    findEntryOverlay(options.entry_overlays, sorted_item.entry_rel_idx),
                    options.link_overlays,
                    indent_spaces,
                    max_cols,
                    line_ending,
                    &is_first_emitted_line,
                );
            }
        }
        return out_buf.toOwnedSlice(allocator);
    }

    // Firewall-partitioned mode when an entry or post-entry prose line carries `// corex check:`:
    var run_entries: std.ArrayListUnmanaged(SortableEntry) = .empty;
    defer run_entries.deinit(allocator);

    const flushEntryRun = struct {
        /// Sorts and formats a contiguous directive-free slice of `SortableEntry` items into `dst`.
        fn run(
            alloc: std.mem.Allocator,
            dst: *std.ArrayListUnmanaged(u8),
            run_list: *std.ArrayListUnmanaged(SortableEntry),
            src: []const u8,
            lines_s: []const DocLineSpan,
            ast_ref: *const DocAst,
            blk: DocBlock,
            overlays: []const EntryPatchOverlay,
            link_ovs: []const LinkPatchOverlay,
            ind_sp: usize,
            limit_cols: usize,
            nl: []const u8,
            is_first: *bool,
        ) !void {
            if (run_list.items.len == 0) return;
            std.mem.sort(SortableEntry, run_list.items, {}, sortEntriesSlice);
            for (run_list.items) |item| {
                const ent = ast_ref.getEntry(@as(usize, blk.first_entry) + @as(usize, item.entry_rel_idx));
                try appendFormattedDocEntry(
                    alloc,
                    dst,
                    src,
                    lines_s,
                    ent,
                    findEntryOverlay(overlays, item.entry_rel_idx),
                    link_ovs,
                    ind_sp,
                    limit_cols,
                    nl,
                    is_first,
                );
            }
            run_list.clearRetainingCapacity();
        }
    }.run;

    var line_cursor: usize = 0;
    var pending_blank = false;
    var has_any_output = false;
    var fw_prose_fence_char: u8 = 0;
    var fw_prose_fence_len: usize = 0;
    while (line_cursor < block_lines.len) {
        const line_item = block_lines[line_cursor];
        if (entry_at_line[line_cursor] != std.math.maxInt(u16)) {
            if (fw_prose_fence_char != 0) {
                if (!is_first_emitted_line) try out_buf.appendSlice(allocator, line_ending);
                is_first_emitted_line = false;
                try appendSpaces(allocator, &out_buf, indent_spaces);
                try out_buf.appendSlice(allocator, "/| ");
                try out_buf.appendNTimes(allocator, fw_prose_fence_char, fw_prose_fence_len);
                fw_prose_fence_char = 0;
                fw_prose_fence_len = 0;
                pending_blank = true;
            }
            const rel_idx = entry_at_line[line_cursor];
            const entry = doc_ast.getEntry(@as(usize, block.first_entry) + @as(usize, rel_idx));
            if ((pending_blank or (has_any_output and run_entries.items.len == 0 and line_cursor > 0 and
                !is_entry_line[line_cursor - 1])) and run_entries.items.len == 0)
            {
                if (!is_first_emitted_line) try out_buf.appendSlice(allocator, line_ending);
                is_first_emitted_line = false;
                try appendSpaces(allocator, &out_buf, indent_spaces);
                try out_buf.appendSlice(allocator, "/|");
                pending_blank = false;
            }
            if (entryHasTrailingDirective(block_lines, entry)) {
                try flushEntryRun(
                    allocator,
                    &out_buf,
                    &run_entries,
                    source,
                    block_lines,
                    doc_ast,
                    block,
                    options.entry_overlays,
                    options.link_overlays,
                    indent_spaces,
                    max_cols,
                    line_ending,
                    &is_first_emitted_line,
                );
                try appendFormattedDocEntry(
                    allocator,
                    &out_buf,
                    source,
                    block_lines,
                    entry,
                    findEntryOverlay(options.entry_overlays, rel_idx),
                    options.link_overlays,
                    indent_spaces,
                    max_cols,
                    line_ending,
                    &is_first_emitted_line,
                );
            } else {
                try run_entries.append(
                    allocator,
                    buildSortableEntry(source, doc_ast, block, rel_idx, &sig_order, options.entry_overlays),
                );
            }
            has_any_output = true;
            line_cursor += @max(@as(usize, entry.entry_line_count), 1);
            continue;
        }

        try flushEntryRun(
            allocator,
            &out_buf,
            &run_entries,
            source,
            block_lines,
            doc_ast,
            block,
            options.entry_overlays,
            options.link_overlays,
            indent_spaces,
            max_cols,
            line_ending,
            &is_first_emitted_line,
        );

        if (line_item.flags.is_blank and !line_item.flags.has_trailing_check_directive) {
            if (has_any_output) pending_blank = true;
            line_cursor += 1;
            continue;
        }
        if (pending_blank) {
            if (!is_first_emitted_line) try out_buf.appendSlice(allocator, line_ending);
            is_first_emitted_line = false;
            try appendSpaces(allocator, &out_buf, indent_spaces);
            try out_buf.appendSlice(allocator, "/|");
            pending_blank = false;
        }
        if (!is_first_emitted_line) try out_buf.appendSlice(allocator, line_ending);
        is_first_emitted_line = false;
        has_any_output = true;
        const fw_content = source[line_item.contentStartByte()..line_item.contentEndByte()];
        const fw_lead_sp = countLeadingSpaces(fw_content);
        const fw_trimmed_left = fw_content[fw_lead_sp..];
        if (fw_prose_fence_char == 0) {
            if (fw_lead_sp <= 3) {
                if (matchOpeningCodeFence(fw_trimmed_left)) |opened_fence| {
                    fw_prose_fence_char = opened_fence.fence_char;
                    fw_prose_fence_len = opened_fence.run_len;
                }
            }
        } else if (fw_lead_sp <= 3 and
            isClosingCodeFence(fw_trimmed_left, fw_prose_fence_char, fw_prose_fence_len))
        {
            fw_prose_fence_char = 0;
            fw_prose_fence_len = 0;
        }
        try appendSpaces(allocator, &out_buf, indent_spaces);
        if (line_item.flags.has_trailing_check_directive) {
            const raw_line_end = findRawPhysicalLineEnd(source, line_item.raw_start_byte);
            const content_s = line_item.contentStartByte();
            if (content_s < raw_line_end) {
                try out_buf.appendSlice(allocator, "/| ");
                try appendSourceSliceWithLinkOverlays(
                    allocator,
                    &out_buf,
                    source,
                    content_s,
                    raw_line_end,
                    options.link_overlays,
                );
            } else {
                try out_buf.appendSlice(allocator, "/|");
            }
        } else {
            try out_buf.appendSlice(allocator, "/| ");
            try appendSourceSliceWithLinkOverlays(
                allocator,
                &out_buf,
                source,
                line_item.contentStartByte(),
                line_item.contentEndByte(),
                options.link_overlays,
            );
        }
        line_cursor += 1;
    }

    try flushEntryRun(
        allocator,
        &out_buf,
        &run_entries,
        source,
        block_lines,
        doc_ast,
        block,
        options.entry_overlays,
        options.link_overlays,
        indent_spaces,
        max_cols,
        line_ending,
        &is_first_emitted_line,
    );
    return out_buf.toOwnedSlice(allocator);
}

/// Checks whether the physical line starting at `slash_byte` (`"/|"`) is a reflowable item `DocEntry` line
/// that active `W0215` (`formatNormalizedDocBlock`) wraps down to `<= max_cols` columns.
/// Returns the owning `DocBlock`'s line-0 `raw_start_byte` (matching `W0215`'s primary span start) when wrapped.
pub fn doesW0215WrapOverlongDocLine(
    allocator: std.mem.Allocator,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    parsed_doc_ast: *const DocAst,
    slash_byte: u32,
    max_cols: usize,
    cached_block_id: *DocBlockId,
    cached_w0215_fires: *bool,
) !?u32 {
    if (parsed_doc_ast.lines.items.len == 0 or parsed_doc_ast.blocks.items.len == 0) return null;

    var low: usize = 0;
    var high: usize = parsed_doc_ast.lines.items.len;
    var matched_global_line: ?usize = null;
    while (low < high) {
        const mid = low + (high - low) / 2;
        const mid_byte = parsed_doc_ast.lines.items[mid].raw_start_byte;
        if (mid_byte == slash_byte) {
            matched_global_line = mid;
            break;
        } else if (mid_byte < slash_byte) {
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    const global_line_idx = matched_global_line orelse return null;
    const line_span = parsed_doc_ast.lines.items[global_line_idx];
    if (line_span.flags.is_module_doc or
        line_span.flags.in_code_fence or
        line_span.flags.is_fence_delimiter or
        line_span.flags.has_trailing_check_directive or
        line_span.flags.is_blank)
    {
        return null;
    }

    var found_block_id: DocBlockId = .none;
    if (!cached_block_id.isNone()) {
        if (parsed_doc_ast.getBlock(cached_block_id.*)) |cached_blk| {
            const blk_start: usize = cached_blk.first_line;
            const blk_end: usize = blk_start + @as(usize, cached_blk.line_count);
            if (global_line_idx >= blk_start and global_line_idx < blk_end) {
                found_block_id = cached_block_id.*;
            }
        }
    }
    if (found_block_id.isNone()) {
        const blocks_slice = parsed_doc_ast.blocks.items;
        var blk_low: usize = 0;
        var blk_high: usize = blocks_slice.len;
        while (blk_low < blk_high) {
            const blk_mid = blk_low + (blk_high - blk_low) / 2;
            const mid_start: usize = blocks_slice[blk_mid].first_line;
            const mid_end: usize = mid_start + @as(usize, blocks_slice[blk_mid].line_count);
            if (global_line_idx < mid_start) {
                blk_high = blk_mid;
            } else if (global_line_idx >= mid_end) {
                blk_low = blk_mid + 1;
            } else {
                found_block_id = DocBlockId.fromInt(@intCast(blk_mid));
                break;
            }
        }
    }
    const block = parsed_doc_ast.getBlock(found_block_id) orelse return null;
    if (block.flags.is_module_doc or block.flags.has_u16_saturation or block.entry_count == 0) {
        return null;
    }

    const block_lines = parsed_doc_ast.blockLines(block);
    if (block_lines.len == 0) return null;
    const line_rel: usize = global_line_idx - @as(usize, block.first_line);

    const entry_count: usize = @min(
        @as(usize, block.entry_count),
        parsed_doc_ast.entries.len -| @as(usize, block.first_entry),
    );
    var matched_entry_opt: ?DocEntry = null;
    var ent_low: usize = 0;
    var ent_high: usize = entry_count;
    while (ent_low < ent_high) {
        const ent_mid = ent_low + (ent_high - ent_low) / 2;
        const cand_entry = parsed_doc_ast.getEntry(@as(usize, block.first_entry) + ent_mid);
        const ent_start: usize = cand_entry.first_line_rel;
        const ent_end: usize = ent_start + @as(usize, cand_entry.entry_line_count);
        if (line_rel < ent_start) {
            ent_high = ent_mid;
        } else if (line_rel >= ent_end) {
            ent_low = ent_mid + 1;
        } else {
            matched_entry_opt = cand_entry;
            break;
        }
    }
    const entry = matched_entry_opt orelse return null;
    if (entryHasTrailingDirective(block_lines, entry)) return null;

    if (line_rel > entry.first_line_rel) {
        if (isEntryContinuationLineVerbatim(source, block_lines, entry, line_rel)) return null;
    }

    if (cached_block_id.* != found_block_id) {
        const raw_range = parsed_doc_ast.blockRawByteRange(source, found_block_id, true) orelse return null;
        const norm_block = try formatNormalizedDocBlock(
            allocator,
            source,
            token_buffer,
            cst_arena,
            parsed_doc_ast,
            found_block_id,
            .{},
        );
        defer allocator.free(norm_block);
        cached_block_id.* = found_block_id;
        cached_w0215_fires.* = !std.mem.eql(u8, norm_block, source[raw_range.start_byte..raw_range.end_byte]);
    }
    if (!cached_w0215_fires.*) return null;

    const indent_spaces = detectDocBlockIndentSpaces(
        source,
        token_buffer,
        cst_arena,
        parsed_doc_ast,
        found_block_id,
    );
    var entry_buf: std.ArrayListUnmanaged(u8) = .empty;
    defer entry_buf.deinit(allocator);
    var is_first_line = true;
    try appendFormattedDocEntry(
        allocator,
        &entry_buf,
        source,
        block_lines,
        entry,
        null,
        &.{},
        indent_spaces,
        MAX_DOC_COLS,
        "\n",
        &is_first_line,
    );

    var line_iter = std.mem.splitScalar(u8, entry_buf.items, '\n');
    while (line_iter.next()) |fmt_line| {
        if (countUtf8CodepointsLossy(fmt_line) > max_cols) return null;
    }
    return block_lines[0].raw_start_byte;
}

// ---------------------------------------- TESTS ----------------------------------------

test "test_doc_ast_soa_layouts_byte_mapping_links_and_normalizer" {
    const parser = @import("parser.zig");
    const diagnostic = @import("diag/diagnostic.zig");

    const sample_source =
        "/# Module summary linking [cx/fs.File] and [`Arena.with_capacity`].\r\n" ++
        "/# Ignores [u8], `code [Skipped]`, [docs](https://corex.dev), and vec[0].\r\n" ++
        "\r\n" ++
        "/| : second: Second param out of order.\r\n" ++
        "/| : first: Multi-byte UTF-8 αβγδ description.\r\n" ++
        "/| -> Legacy arrow return rewritten to equals.\r\n" ++
        "/| Opening summary placed below entries.\r\n" ++
        "pub fn compute[T](first: u32, second: T): u32 => first;\r\n";

    var interner = try mem_foundation.StringInterner.init(std.testing.allocator);
    defer interner.deinit();
    var tok_buf = TokenBuffer.init(std.testing.allocator);
    defer tok_buf.deinit();
    var cst_arena = LosslessCstArena.init(std.testing.allocator);
    defer cst_arena.deinit();
    var ast_arena = AstArena.init(std.testing.allocator);
    defer ast_arena.deinit();
    var sink = diagnostic.DiagnosticSink.init(std.testing.allocator);
    defer sink.deinit();

    const fid = FileId.fromInt(0);
    _ = try parser.parseSource(sample_source, fid, &tok_buf, &cst_arena, &ast_arena, &sink, &interner);

    var parsed_docs = try parseFileDocAst(
        std.testing.allocator,
        fid,
        sample_source,
        &tok_buf,
        &cst_arena,
        &ast_arena,
    );
    defer parsed_docs.deinit();

    try std.testing.expect(!parsed_docs.module_doc_block.isNone());
    const mod_blk = parsed_docs.getBlock(parsed_docs.module_doc_block).?;
    try std.testing.expectEqual(@as(u16, 2), mod_blk.link_count);
    const mod_links = parsed_docs.blockLinks(mod_blk);
    try std.testing.expectEqualStrings("cx/fs.File", mod_links[0].targetSlice(sample_source));
    try std.testing.expect(mod_links[0].meta.has_slash_module);
    try std.testing.expectEqualStrings("Arena.with_capacity", mod_links[1].targetSlice(sample_source));
    try std.testing.expect(mod_links[1].meta.has_inner_backticks);

    try std.testing.expectEqual(@as(usize, 2), parsed_docs.blocks.items.len);
    const fn_blk_id = DocBlockId.fromInt(1);
    const fn_blk = parsed_docs.getBlock(fn_blk_id).?;
    try std.testing.expectEqual(fn_blk_id, parsed_docs.blockForCst(fn_blk.attached_cst));
    try std.testing.expect(fn_blk.flags.has_non_canonical_order);

    // Bidirectional virtual <-> source round-trip across CRLF and multi-byte UTF-8:
    for (parsed_docs.blockLines(fn_blk)) |line_item| {
        var src_b = line_item.contentStartByte();
        while (src_b <= line_item.contentEndByte()) : (src_b += 1) {
            const virt_b = parsed_docs.sourceToVirtualByte(fn_blk_id, src_b).?;
            try std.testing.expectEqual(src_b, parsed_docs.virtualToSourceByte(fn_blk_id, virt_b).?);
        }
    }

    const normalized = try formatNormalizedDocBlock(
        std.testing.allocator,
        sample_source,
        &tok_buf,
        &cst_arena,
        &parsed_docs,
        fn_blk_id,
        .{},
    );
    defer std.testing.allocator.free(normalized);

    const expected_norm =
        "/| Opening summary placed below entries.\r\n" ++
        "/|\r\n" ++
        "/| : first: Multi-byte UTF-8 αβγδ description.\r\n" ++
        "/| : second: Second param out of order.\r\n" ++
        "/| = Legacy arrow return rewritten to equals.";
    try std.testing.expectEqualStrings(expected_norm, normalized);
}

test "test_doc_ast_phase114h_equals_return_sigil_and_two_space_continuations" {
    const parser = @import("parser.zig");
    const diagnostic = @import("diag/diagnostic.zig");

    const sample_source =
        "/| Summary Heading\n" ++
        "/| ===\n" ++
        "/| Guard == 0 and =foo stay plain prose.\n" ++
        "/|\n" ++
        "/| : mode: Dispatch selector where\n" ++
        "/|   = 1 enables fast mode and\n" ++
        "/|   ? indicates fallback:\n" ++
        "/|     - `fast`: SIMD path.\n" ++
        "/|       - `avx2`: 256-bit lanes.\n" ++
        "/|     ```cx\n" ++
        "/|     let lane_count = 8;\n" ++
        "/|         check_lanes(lane_count);\n" ++
        "/|     ```\n" ++
        "/| => Legacy fat-arrow return description\n" ++
        "/|     with legacy four-space prose continuation.\n" ++
        "pub fn select_mode(mode: u32): u32 => mode;\n";

    var interner = try mem_foundation.StringInterner.init(std.testing.allocator);
    defer interner.deinit();
    var tok_buf = TokenBuffer.init(std.testing.allocator);
    defer tok_buf.deinit();
    var cst_arena = LosslessCstArena.init(std.testing.allocator);
    defer cst_arena.deinit();
    var ast_arena = AstArena.init(std.testing.allocator);
    defer ast_arena.deinit();
    var sink = diagnostic.DiagnosticSink.init(std.testing.allocator);
    defer sink.deinit();

    const fid = FileId.fromInt(0);
    _ = try parser.parseSource(sample_source, fid, &tok_buf, &cst_arena, &ast_arena, &sink, &interner);

    var parsed_docs = try parseFileDocAst(
        std.testing.allocator,
        fid,
        sample_source,
        &tok_buf,
        &cst_arena,
        &ast_arena,
    );
    defer parsed_docs.deinit();

    try std.testing.expectEqual(@as(usize, 1), parsed_docs.blocks.items.len);
    const blk_id = DocBlockId.fromInt(0);
    const blk = parsed_docs.getBlock(blk_id).?;
    try std.testing.expectEqual(@as(u16, 2), blk.entry_count);
    try std.testing.expect(blk.flags.has_non_canonical_order);

    const param_entry = parsed_docs.getEntry(blk.first_entry);
    try std.testing.expectEqual(DocEntryKind.param, param_entry.kind);
    try std.testing.expectEqual(@as(u16, 9), param_entry.entry_line_count);

    const ret_entry = parsed_docs.getEntry(blk.first_entry + 1);
    try std.testing.expectEqual(DocEntryKind.returns, ret_entry.kind);
    try std.testing.expectEqual(ForeignRecoveryKind.legacy_fat_arrow_returns, ret_entry.recovery);

    const pass1_norm = try formatNormalizedDocBlock(
        std.testing.allocator,
        sample_source,
        &tok_buf,
        &cst_arena,
        &parsed_docs,
        blk_id,
        .{},
    );
    defer std.testing.allocator.free(pass1_norm);

    const expected_norm =
        "/| Summary Heading\n" ++
        "/| ===\n" ++
        "/| Guard == 0 and =foo stay plain prose.\n" ++
        "/|\n" ++
        "/| : mode: Dispatch selector where = 1 enables fast mode and ? indicates fallback:\n" ++
        "/|   - `fast`: SIMD path.\n" ++
        "/|     - `avx2`: 256-bit lanes.\n" ++
        "/|   ```cx\n" ++
        "/|   let lane_count = 8;\n" ++
        "/|       check_lanes(lane_count);\n" ++
        "/|   ```\n" ++
        "/| = Legacy fat-arrow return description with legacy four-space prose continuation.";
    try std.testing.expectEqualStrings(expected_norm, pass1_norm);

    // Verify Pass-2 idempotence and canonical flags on the normalized output:
    const pass2_source = try std.fmt.allocPrint(
        std.testing.allocator,
        "{s}\npub fn select_mode(mode: u32): u32 => mode;\n",
        .{pass1_norm},
    );
    defer std.testing.allocator.free(pass2_source);

    var tok_buf2 = TokenBuffer.init(std.testing.allocator);
    defer tok_buf2.deinit();
    var cst_arena2 = LosslessCstArena.init(std.testing.allocator);
    defer cst_arena2.deinit();
    var ast_arena2 = AstArena.init(std.testing.allocator);
    defer ast_arena2.deinit();
    var sink2 = diagnostic.DiagnosticSink.init(std.testing.allocator);
    defer sink2.deinit();
    _ = try parser.parseSource(pass2_source, fid, &tok_buf2, &cst_arena2, &ast_arena2, &sink2, &interner);

    var parsed_docs2 = try parseFileDocAst(
        std.testing.allocator,
        fid,
        pass2_source,
        &tok_buf2,
        &cst_arena2,
        &ast_arena2,
    );
    defer parsed_docs2.deinit();

    const blk2 = parsed_docs2.getBlock(DocBlockId.fromInt(0)).?;
    try std.testing.expect(!blk2.flags.has_non_canonical_order);
    const pass2_norm = try formatNormalizedDocBlock(
        std.testing.allocator,
        pass2_source,
        &tok_buf2,
        &cst_arena2,
        &parsed_docs2,
        DocBlockId.fromInt(0),
        .{},
    );
    defer std.testing.allocator.free(pass2_norm);
    try std.testing.expectEqualStrings(expected_norm, pass2_norm);
}
