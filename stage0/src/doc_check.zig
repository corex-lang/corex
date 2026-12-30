//! Semantic `/|` & `/#` Docstring Contract Verifier, Intra-Doc Link Resolver & Fix Fusion
//!
//! Evaluates CoreX structured docstring lint rules (`W0213`–`W0215` and `W0415`–`W0421` across `style`,
//! `clarity`, `suspicious`, and `correctness`; `DR-27` `ADR-27A`–`27C` & `DR-29` `ADR-29C`) over `DocAst`,
//! `SymbolTable`, and `InternPool` without touching function bodies (`Barrier-1` signature-level firewall).
//!
//! Exports reusable symbol-link and inductive `@from` / `@derive(From)` error-variant resolvers for
//! `corex lsp`, records cross-file `FileId` signature dependencies for `CompilerDb`, and fuses
//! co-firing `MachineApplicable` fixes into conflict-free 1-pass `TransactionalPatcher` edits.

const std = @import("std");
const mem_foundation = @import("mem_foundation.zig");
const syntax_arenas = @import("syntax_arenas.zig");
const doc_ast = @import("doc_ast.zig");
const lint_filter = @import("lint_filter.zig");
const symbol_resolver = @import("symbol_resolver.zig");
const type_system = @import("type_system.zig");
const query_db = @import("query_db.zig");
const diagnostic = @import("diag/diagnostic.zig");

pub const FileId = mem_foundation.FileId;
pub const Span = mem_foundation.Span;
pub const SymbolId = mem_foundation.SymbolId;
pub const StringInterner = mem_foundation.StringInterner;
pub const TokenIndex = mem_foundation.TokenIndex;
pub const CstNodeIndex = mem_foundation.CstNodeIndex;
pub const NodeIndex = mem_foundation.NodeIndex;
pub const ScopeId = mem_foundation.ScopeId;
pub const TypeId = mem_foundation.TypeId;
pub const TokenKind = syntax_arenas.TokenKind;
pub const CstNodeKind = syntax_arenas.CstNodeKind;
pub const TokenBuffer = syntax_arenas.TokenBuffer;
pub const LosslessCstArena = syntax_arenas.LosslessCstArena;
pub const AstArena = syntax_arenas.AstArena;
pub const SymbolIndex = symbol_resolver.SymbolIndex;
pub const SymbolKind = symbol_resolver.SymbolKind;
pub const SymbolRecord = symbol_resolver.SymbolRecord;
pub const SymbolTable = symbol_resolver.SymbolTable;
pub const NamespaceMask = symbol_resolver.NamespaceMask;
pub const InternPool = type_system.InternPool;
pub const DiagnosticCode = diagnostic.DiagnosticCode;
pub const DiagnosticSink = diagnostic.DiagnosticSink;
pub const LabeledSpan = diagnostic.LabeledSpan;
pub const SuggestedFix = diagnostic.SuggestedFix;
pub const TextEdit = diagnostic.TextEdit;
pub const RuleId = diagnostic.RuleId;

// ---------------------------------------- TYPES ----------------------------------------

/// Read-only syntax and optional `CompilerDb` view passed to docstring checks and LSP resolvers.
pub const DocSyntaxContext = struct {
    /// Owning source file handle.
    file_id: FileId,
    /// Full UTF-8 source text of `file_id`.
    source: []const u8,
    /// Lossless token stream of `file_id`.
    token_buffer: *const TokenBuffer,
    /// Pre-order lossless CST arena of `file_id`.
    cst_arena: *const LosslessCstArena,
    /// Optional lowered AST arena of `file_id`.
    ast_arena: ?*const AstArena = null,
    /// Optional live `CompilerDb` enabling cross-file CST inspection and module stem lookups.
    compiler_db: ?*query_db.CompilerDb = null,
};

/// Semantic category of a resolved intra-doc `[SymbolPath]` target.
pub const DocLinkTargetKind = enum(u8) {
    /// Resolved `SymbolIndex` inside `SymbolTable` (nominal, function, field, variant, constant, trait, module).
    symbol = 0,
    /// Generic `[T]` or `[const N: usize]` parameter declared on the item or enclosing container.
    type_param = 1,
    /// `Self` keyword referring to the enclosing nominal type, `trait`, or `impl` target.
    self_type = 2,
    /// Slash module path (`[cx/fs]`, `[./fs]`) resolved to a mounted module `FileId` / `ScopeId`.
    module_file = 3,
    /// Built-in primitive, runtime struct, Constrained Type Group, trait, or scalar associated constant.
    builtin_primitive_or_group = 4,
    /// `@cfg`-inactive declaration or member matched directly in a file's lossless CST.
    inactive_cfg_cst = 5,
};

/// Resolved target metadata returned by `resolveDocLinkTarget` for `W0421` and `corex lsp`.
pub const DocResolvedTarget = struct {
    /// Classification of the resolved target.
    kind: DocLinkTargetKind,
    /// Resolved `SymbolIndex` in `SymbolTable` (`.none` for CST-only or built-in scalar targets).
    sym_idx: SymbolIndex = .none,
    /// Source declaration span of the resolved target (`Span.ZERO` for built-in primitives).
    decl_span: Span = Span.ZERO,
    /// Defining `FileId` when targeting a mounted source file (`.none` for built-ins).
    target_file_id: FileId = .none,
    /// Owned member/module `ScopeId` when the target is a container or module.
    target_scope: ScopeId = .none,
    /// Associated `TypeId` when targeting a built-in primitive or type group (`.err_ty` otherwise).
    type_id: TypeId = .err_ty,
    /// Originating `CstNodeIndex` when resolved via `@cfg`-inactive CST fallback.
    cst_node: CstNodeIndex = .none,
};

/// Single direct or transitively `@from`-wrapped error enum variant entry for `W0418`/`W0419` and LSP.
pub const ErrorEnumVariantEntry = struct {
    /// Leaf variant identifier (e.g., `"Empty"` or `"UnexpectedEof"`).
    variant_name: []const u8,
    /// Outer wrapper variant path when transitively wrapped via `@from` / `@derive(From)` (`""` when direct).
    outer_name: []const u8 = "",
    /// Identifier of the `enum` directly declaring `variant_name`.
    enum_name: []const u8 = "",
    /// Resolved `.enum_variant_sym` `SymbolIndex` (`.none` when `@cfg`-inactive CST-only).
    sym_idx: SymbolIndex = .none,
    /// Declaration `Span` of the variant identifier.
    decl_span: Span = Span.ZERO,
    /// 0-based declaration ordinal on the top-level return error enum `E`.
    outer_ord: u16 = 0,
    /// 0-based nested ordinal + 1 (`0` for direct variants of `E`, `>= 1` for wrapped sub-variants).
    inner_ord: u16 = 0,
    /// `true` when declared directly on the top-level error enum `E`.
    is_direct: bool = true,
    /// `true` when `variant_name` can be written unqualified without colliding with another wrapped variant.
    is_unambiguous_unqualified: bool = true,

    /// Packs `(outer_ord, inner_ord)` into a monotonic 32-bit declaration-order sort key for `W0419`.
    pub inline fn orderKey(self: ErrorEnumVariantEntry) u32 {
        return (@as(u32, self.outer_ord) << 16) | @as(u32, self.inner_ord);
    }
};

/// Complete inductive error-variant catalog collected from `E` in `: T!E`.
pub const CollectedErrorVariants = struct {
    /// Identifier of the top-level error enum `E` (`""` when non-enum or unresolved).
    outer_enum_name: []const u8 = "",
    /// `SymbolIndex` of the top-level error enum `E` (`.none` when non-enum or unresolved).
    outer_enum_sym: SymbolIndex = .none,
    /// `true` when `enum E` literally declares a variant whose identifier equals `E`.
    has_literal_self_named_variant: bool = false,
    /// `true` when `E` is a generic type parameter or unresolved error type (suppresses `W0418`/`W0419`).
    is_generic_or_unresolved: bool = false,
    /// Ordered list of direct and transitive `@from` / `@derive(From)` variants.
    entries: std.ArrayListUnmanaged(ErrorEnumVariantEntry) = .empty,
    /// Owned string copies for cross-file `@cfg`-inactive CST variant names and chained outer prefixes.
    owned_strings: std.ArrayListUnmanaged([]u8) = .empty,

    /// Releases all owned buffers back to `allocator`.
    pub fn deinit(self: *CollectedErrorVariants, allocator: std.mem.Allocator) void {
        for (self.owned_strings.items) |str_buf| {
            allocator.free(str_buf);
        }
        self.owned_strings.deinit(allocator);
        self.entries.deinit(allocator);
        self.* = undefined;
    }
};

/// Result of resolving `! Variant:` or `! Outer.Inner:` against a `CollectedErrorVariants` catalog.
pub const ResolvedErrorVariant = struct {
    /// Index into `CollectedErrorVariants.entries`.
    entry_index: usize,
    /// Resolved `.enum_variant_sym` `SymbolIndex` (`.none` if `@cfg`-inactive CST-only).
    sym_idx: SymbolIndex,
    /// Declaration `Span` of the matched variant.
    decl_span: Span,
    /// Packed `(outer_ord << 16) | inner_ord` declaration sort key for `W0419`.
    order_key: u32,
    /// Canonical variant spelling (strips redundant `OuterEnum.` prefix when `is_redundant_outer_prefix`).
    canonical_name: []const u8,
    /// `true` when `! OuterEnum.Variant:` redundantly prefixed the return error enum's own name (`W0214`).
    is_redundant_outer_prefix: bool = false,
};

/// Heap-boxable Stage-19 `CompilerDb` memo artifact storing docstring diagnostics and cross-file touches.
pub const DocCheckArtifact = struct {
    /// Backing allocator owning `touched_files`, `inactive_cst_files`, and `diagnostics`.
    allocator: std.mem.Allocator,
    /// Checked source file handle.
    file_id: FileId,
    /// Unfiltered docstring lint diagnostics (`W0213`–`W0215`, `W0415`–`W0421`) prior to projection.
    diagnostics: DiagnosticSink,
    /// Sorted, deduplicated cross-file `FileId`s whose signatures were consulted during resolution.
    touched_files: []FileId = &.{},
    /// Sorted, deduplicated cross-file `FileId`s whose `@cfg`-inactive CST subtrees were consulted.
    inactive_cst_files: []FileId = &.{},
    /// 128-bit structural digest of emitted diagnostics and touched cross-file dependencies.
    output_fingerprint: query_db.Fingerprint128 = query_db.Fingerprint128.ZERO,

    /// Releases `diagnostics`, `touched_files`, and `inactive_cst_files` back to `self.allocator`.
    pub fn deinit(self: *DocCheckArtifact) void {
        if (self.touched_files.len > 0) {
            self.allocator.free(self.touched_files);
        }
        if (self.inactive_cst_files.len > 0) {
            self.allocator.free(self.inactive_cst_files);
        }
        self.diagnostics.deinit();
        self.* = undefined;
    }
};

/// Lexical and generic scope context verifying capitalized `<Atom>` types inside `<Atom>?` and `<Atom>!<Atom>`.
const DocTypeResolutionContext = struct {
    /// Active symbol table for lexical `TYPE_ONLY` and prelude lookups.
    sym_table: *const SymbolTable,
    /// String interner for identifier `SymbolId` lookups.
    interner: *const StringInterner,
    /// File syntax context for `@cfg`-inactive CST type and container generic lookups.
    syntax_ctx: DocSyntaxContext,
    /// Enclosing module scope of `syntax_ctx.file_id`.
    module_scope: ScopeId,
    /// Attached declaration CST node.
    item_cst: CstNodeIndex,
    /// Attached declaration `SymbolIndex` (`.none` if `@cfg`-inactive).
    item_sym_idx: SymbolIndex,
    /// Enclosing container CST node (`.none` at module top level).
    enclosing_container_cst: CstNodeIndex,
    /// Enclosing nominal/trait `SymbolIndex` (`.none` at module top level).
    enclosing_nominal_sym_idx: SymbolIndex,
    /// Extracted CST generic/value parameter order on `item_cst`.
    cst_sig_order: *const doc_ast.CstDocSignatureOrder,
};

/// Pre-order container frame tracking enclosing `struct`/`enum`/`union`/`bit_field`/`trait`/`impl` CST nodes.
const ContainerCstFrame = struct {
    /// Exclusive CST node index where this container subtree ends.
    end_cst_idx: usize,
    /// Container CST node handle.
    cst_node: CstNodeIndex,
    /// Container CST kind.
    cst_kind: CstNodeKind,
    /// Resolved nominal or trait `SymbolIndex` (`.none` when `@cfg`-inactive or primitive `impl`).
    sym_idx: SymbolIndex,
    /// `true` when the container header carries an explicit syntactic `unsafe` keyword.
    is_header_unsafe: bool,
    /// `true` when an `.impl_item` header contains `for` (`impl Trait for Type`).
    is_trait_impl: bool,
};

/// Enclosing container context attached to a documentable CST node in `file_id`.
const ItemContainerMeta = struct {
    /// Nearest enclosing container CST node (`.none` at module top level).
    container_cst: CstNodeIndex = .none,
    /// Nearest enclosing container CST kind (`.source_file` when top-level).
    container_kind: CstNodeKind = .source_file,
    /// Resolved enclosing nominal or trait `SymbolIndex` (`.none` at module top level).
    container_sym_idx: SymbolIndex = .none,
    /// `true` when enclosed inside an `unsafe trait`, `unsafe impl`, or `unsafe extern` block.
    has_enclosing_unsafe: bool = false,
    /// `true` when enclosed inside an `extern { … }` block.
    has_enclosing_extern: bool = false,
    /// `true` when enclosed inside a `trait` `impl` block (`impl Trait for Type`).
    is_in_trait_impl_cst: bool = false,
};

/// Deferred per-block diagnostic record allowing 1-pass `TransactionalPatcher` fix suppression on fusion.
const PendingBlockDiag = struct {
    /// Diagnostic code to emit.
    code: DiagnosticCode,
    /// Associated lint `RuleId`.
    rule_id: RuleId,
    /// Primary diagnostic span.
    primary_span: Span,
    /// Human-readable primary message allocated in `sink.arena`.
    message: []const u8,
    /// Labeled spans allocated in `sink.arena`.
    labels: []const LabeledSpan,
    /// Help/explanation notes allocated in `sink.arena`.
    notes: []const []const u8 = &.{},
    /// Standalone `SuggestedFix` slice (cleared to `&.{}` when folded into `W0215` or `W0419`).
    suggestions: []const SuggestedFix = &.{},
    /// `true` when this diagnostic's `MachineApplicable` fix can be folded into `W0215`.
    foldable_into_w0215: bool = false,
    /// `true` when this diagnostic lies inside an `!` entry and folds into standalone `W0419`.
    foldable_into_w0419: bool = false,
};

/// Classification of an item's return type shape for `W0417` contract marker validation.
const CallableReturnShape = struct {
    /// Full resolved return `TypeId` (unwrapping `Future[Out]` on `async fn`, `.err_ty` if unresolved).
    resolved_ret_ty: TypeId = .err_ty,
    /// Resolved error `TypeId` `E` when returning `T!E` (`.err_ty` otherwise).
    err_ty: TypeId = .err_ty,
    /// Resolved success/value `TypeId` (`T` in `T!E`, or `resolved_ret_ty` otherwise).
    ok_ty: TypeId = .err_ty,
    /// `true` when returning `unit`, `never`, or `unit!E` (forbids `=>`).
    forbids_returns_marker: bool = false,
    /// `true` when returning `T!E` (permits `! Variant:`).
    allows_error_marker: bool = false,
    /// `true` when returning `T?` or `T?!E` (permits `?`).
    allows_option_marker: bool = false,
};

// --------------------------------------- CONSTS ----------------------------------------

/// Maximum transitive `@from` / `@derive(From)` error enum nesting depth (`DR-27` §2.3).
pub const MAX_ERROR_UNION_DEPTH: usize = 16;

/// Jaro–Winkler prefix boost scaling factor (`p = 0.1`, up to `4` shared leading bytes).
const JARO_WINKLER_PREFIX_SCALE: f64 = 0.1;

/// Minimum Jaro–Winkler similarity required for `W0415` (`: param:`) and `W0418` (`! Variant:`) auto-fixes.
const JW_PARAM_AND_VARIANT_THRESHOLD: f64 = 0.88;

/// Minimum Jaro–Winkler similarity required for `W0421` (`[SymbolPath]`) auto-fixes.
const JW_DOC_LINK_THRESHOLD: f64 = 0.90;

/// Minimum Jaro–Winkler score margin above the runner-up candidate for `MachineApplicable` typo fixes.
const JW_UNIQUENESS_MARGIN: f64 = 0.04;

/// Maximum byte length of inputs compared with stack bitsets in `jaroWinklerSimilarity`.
const MAX_JW_IDENT_BYTES: usize = 128;

/// $O(1)$ lookup set of lowercase CoreX scalar primitives for unambiguous post-sigil `W0214` detection.
const LOWERCASE_SCALAR_PRIM_SET = std.StaticStringMap(void).initComptime(.{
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

/// $O(1)$ lookup set of integer primitive associated constants (`[u32.MAX]`, `[usize.BITS]`).
const INT_PRIM_ASSOC_CONST_SET = std.StaticStringMap(void).initComptime(.{
    .{ "BITS", {} },
    .{ "MAX", {} },
    .{ "MIN", {} },
});

/// $O(1)$ lookup set of floating-point primitive associated constants (`[f64.PI]`, `[f32.EPSILON]`).
const FLOAT_PRIM_ASSOC_CONST_SET = std.StaticStringMap(void).initComptime(.{
    .{ "BITS", {} },
    .{ "EPSILON", {} },
    .{ "INFINITY", {} },
    .{ "MAX", {} },
    .{ "MIN", {} },
    .{ "NAN", {} },
    .{ "NEG_INFINITY", {} },
    .{ "PI", {} },
    .{ "TAU", {} },
});

// -------------------------------------- INTERNALS --------------------------------------

// --------------- Jaro-Winkler & String Helpers ----------------

/// Returns `true` when `lhs` and `rhs` satisfy the `DR-27` §2.4 typo-length guard `|m - n| <= max(3, max(m, n) / 2)`.
inline fn passesTypoLengthGuard(lhs: []const u8, rhs: []const u8) bool {
    if (lhs.len == 0 or rhs.len == 0) return false;
    if (lhs.len > MAX_JW_IDENT_BYTES or rhs.len > MAX_JW_IDENT_BYTES) return false;
    const max_len = @max(lhs.len, rhs.len);
    const min_len = @min(lhs.len, rhs.len);
    return (max_len - min_len) <= @max(@as(usize, 3), max_len / 2);
}

/// Stateful accumulator selecting a unique highest-scoring Jaro–Winkler typo candidate.
const JwBestMatcher = struct {
    /// Query identifier being matched.
    query: []const u8,
    /// Minimum score threshold (`0.88` or `0.90`).
    threshold: f64,
    /// Best candidate slice seen so far (`null` if none reached `threshold`).
    best_name: ?[]const u8 = null,
    /// Highest Jaro–Winkler score observed across all distinct candidates.
    best_score: f64 = 0.0,
    /// Second-highest Jaro–Winkler score observed across distinct candidates.
    second_best_score: f64 = 0.0,

    /// Evaluates `candidate` against `self.query`, updating `best_name`, `best_score`, and `second_best_score`.
    fn consider(self: *JwBestMatcher, candidate: []const u8) void {
        if (candidate.len == 0 or std.mem.eql(u8, candidate, self.query)) return;
        if (std.mem.startsWith(u8, candidate, "_")) return;
        if (!passesTypoLengthGuard(self.query, candidate)) return;
        if (self.best_name) |existing_best| {
            if (std.mem.eql(u8, existing_best, candidate)) return;
        }
        const score = jaroWinklerSimilarity(self.query, candidate);
        if (score > self.best_score) {
            self.second_best_score = self.best_score;
            self.best_score = score;
            self.best_name = candidate;
        } else if (score > self.second_best_score) {
            self.second_best_score = score;
        }
    }

    /// Returns the winning candidate iff `best_score >= threshold` and `best_score - second_best_score >= 0.04`.
    fn winner(self: JwBestMatcher) ?[]const u8 {
        const chosen = self.best_name orelse return null;
        if (self.best_score < self.threshold) return null;
        if ((self.best_score - self.second_best_score) < JW_UNIQUENESS_MARGIN) return null;
        return chosen;
    }
};

/// Appends `target_fid` to `touched_files_out` if it is a valid cross-file handle not yet recorded.
fn recordTouchedFile(
    allocator: std.mem.Allocator,
    touched_files_out: ?*std.ArrayListUnmanaged(FileId),
    caller_file_id: FileId,
    target_fid: FileId,
) void {
    const out_list = touched_files_out orelse return;
    if (target_fid.isNone() or target_fid == caller_file_id) return;
    if (target_fid.asInt() >= query_db.VIRTUAL_C_IMPORT_FILE_ID_BASE) return;
    for (out_list.items) |existing_fid| {
        if (existing_fid == target_fid) return;
    }
    out_list.append(allocator, target_fid) catch {};
}

/// Ensures `target_fid`'s module signatures are verified at `db.current_revision` when not currently in-flight.
/// Calls `resolveSignatures` unconditionally (`fetchQuery` short-circuits in $O(1)$ when `verified_at == db.current_revision`)
/// so cross-file signature edits are never masked by stale prior-revision `resolved_signatures` entries.
fn ensureExternalSignaturesWarm(
    compiler_db_opt: ?*query_db.CompilerDb,
    caller_file_id: FileId,
    target_fid: FileId,
) void {
    const db = compiler_db_opt orelse return;
    if (target_fid.isNone() or target_fid == caller_file_id) return;
    if (!db.source_inputs.contains(target_fid.asInt())) return;
    const sig_key = query_db.QueryKey.forFile(.resolve_signatures, target_fid).asU64();
    if (!db.in_flight_keys.contains(sig_key)) {
        _ = db.resolveSignatures(target_fid) catch return;
    }
}

/// Resolves a potentially pre-edit cached `SymbolIndex` to its live `SymbolIndex` in `decl_span.file_id`
/// after warming external signatures on incremental `CompilerDb` updates.
fn resolveLiveSymbolIndex(
    sym_table: *const SymbolTable,
    syntax_ctx: DocSyntaxContext,
    raw_sym_idx: SymbolIndex,
) SymbolIndex {
    if (raw_sym_idx.isNone() or raw_sym_idx.asInt() >= sym_table.countSymbols()) return raw_sym_idx;
    const unwrapped_idx = sym_table.unwrapAliasSymbolIdx(raw_sym_idx);
    if (unwrapped_idx.isNone() or unwrapped_idx.asInt() >= sym_table.countSymbols()) return raw_sym_idx;
    const sym_record = sym_table.getSymbol(unwrapped_idx).*;
    if (sym_record.flags.is_builtin) return unwrapped_idx;

    const decl_file_id = sym_record.decl_span.file_id;
    if (decl_file_id.isNone()) return unwrapped_idx;
    ensureExternalSignaturesWarm(syntax_ctx.compiler_db, syntax_ctx.file_id, decl_file_id);

    if (!sym_record.def_id.isNone()) {
        if (sym_table.def_to_symbol.get(sym_record.def_id.asInt())) |live_def_idx| {
            if (!live_def_idx.isNone() and live_def_idx.asInt() < sym_table.countSymbols()) {
                const live_def_sym = sym_table.getSymbol(live_def_idx).*;
                if (live_def_sym.decl_span.file_id == decl_file_id and
                    live_def_sym.kind == sym_record.kind and
                    live_def_sym.name == sym_record.name)
                {
                    return live_def_idx;
                }
            }
        }
    }

    if (!sym_record.name.isNone()) {
        if (sym_table.file_module_scopes.get(decl_file_id.asInt())) |mod_scope| {
            const found_idx = sym_table.lookupInScopeDirect(mod_scope, sym_record.name, NamespaceMask.ALL);
            if (!found_idx.isNone()) {
                const live_mod_idx = sym_table.unwrapAliasSymbolIdx(found_idx);
                if (!live_mod_idx.isNone() and live_mod_idx.asInt() < sym_table.countSymbols()) {
                    const live_mod_sym = sym_table.getSymbol(live_mod_idx).*;
                    if (live_mod_sym.decl_span.file_id == decl_file_id and
                        live_mod_sym.kind == sym_record.kind)
                    {
                        return live_mod_idx;
                    }
                }
            }
        }
    }
    return unwrapped_idx;
}

/// Obtains the `(source, token_buffer, cst_arena)` syntax view for `target_fid` if mounted.
fn lookupFileSyntaxTriplet(
    syntax_ctx: DocSyntaxContext,
    target_fid: FileId,
) ?struct {
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
} {
    if (target_fid.isNone()) return null;
    if (target_fid == syntax_ctx.file_id) {
        return .{
            .source = syntax_ctx.source,
            .token_buffer = syntax_ctx.token_buffer,
            .cst_arena = syntax_ctx.cst_arena,
        };
    }
    const db = syntax_ctx.compiler_db orelse return null;
    ensureExternalSignaturesWarm(db, syntax_ctx.file_id, target_fid);
    const cst_key = query_db.QueryKey.forFile(.parse_cst, target_fid).asU64();
    if (!db.in_flight_keys.contains(cst_key)) {
        _ = db.parseCst(target_fid) catch return null;
    }
    const inp_ptr = db.source_inputs.getPtr(target_fid.asInt()) orelse return null;
    const parsed_ptr = db.parsed_artifacts.getPtr(target_fid.asInt()) orelse return null;
    return .{
        .source = inp_ptr.owned_text,
        .token_buffer = &parsed_ptr.token_buffer,
        .cst_arena = &parsed_ptr.cst_arena,
    };
}

/// Pure read-only check returning `true` when `rule_id` is enabled in `eff_rules` and NOT suppressed at `start_byte`.
fn isRuleActiveAndUnsuppressed(
    sup_table_opt: ?*const lint_filter.SuppressionTable,
    eff_rules: lint_filter.EffectiveFileRules,
    rule_id: RuleId,
    start_byte: u32,
) bool {
    if (!eff_rules.isEnabled(rule_id)) return false;
    if (sup_table_opt) |sup_table| {
        if (sup_table.is_generated_file) return false;
        if (lint_filter.isRuleSuppressedAtSpanReadOnly(sup_table, rule_id, start_byte)) return false;
    }
    return true;
}

/// Maps canonical and recovered `@tag` / `=>` / `->` entries to their effective canonical `DocEntryKind`.
fn effectiveDocEntryKind(entry: doc_ast.DocEntry) ?doc_ast.DocEntryKind {
    return switch (entry.kind) {
        .param => .param,
        .returns => .returns,
        .error_variant => .error_variant,
        .option_none => .option_none,
        .unsafe_contract => .unsafe_contract,
        .foreign_tag_recovery => switch (entry.recovery) {
            .at_param => if (entry.name_byte_len > 0) .param else null,
            .at_returns, .legacy_arrow_returns, .legacy_fat_arrow_returns => .returns,
            .at_throws => if (entry.name_byte_len > 0) .error_variant else null,
            .at_safety => .unsafe_contract,
            .none, .other_foreign_tag => null,
        },
    };
}

/// Returns `true` when `entry` is a foreign JSDoc/Doxygen `@tag` that cannot be canonicalized (`@note`, `@see`,
/// `@brief`, targetless `@param`, or multi-union `@throws {A|B}`).
fn isUnconvertibleForeignDocTag(entry: doc_ast.DocEntry) bool {
    if (entry.kind != .foreign_tag_recovery) return false;
    return switch (entry.recovery) {
        .other_foreign_tag, .none => true,
        .at_param, .at_throws => entry.name_byte_len == 0,
        .at_returns, .legacy_arrow_returns, .legacy_fat_arrow_returns, .at_safety => false,
    };
}

// --------------- CST Header & Signature Helpers ---------------

/// Inspects `item_cst`'s own header tokens (stopping before generics, params, return types, and body blocks)
/// and returns whether explicit syntactic `kw_unsafe`, `kw_extern`, `kw_for`, `kw_type`, or `kw_const` appear.
fn inspectCstHeaderKeywords(
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    item_cst: CstNodeIndex,
) struct {
    has_unsafe: bool = false,
    has_extern: bool = false,
    has_for: bool = false,
    has_type_kw: bool = false,
    has_const_kw: bool = false,
} {
    var result: @TypeOf(inspectCstHeaderKeywords(token_buffer, cst_arena, .none)) = .{};
    if (item_cst.isNone() or item_cst.asInt() >= cst_arena.countNodes()) return result;

    const start_idx: usize = item_cst.asInt();
    const root_node = cst_arena.getNode(item_cst);
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, root_node.subtree_size), 1),
        cst_arena.countNodes(),
    );
    const tok_count = token_buffer.countTokens();

    var cursor: usize = start_idx + 1;
    while (cursor < end_idx) {
        const sub_node = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
        const step_size: usize = @max(@as(usize, sub_node.subtree_size), 1);
        if (sub_node.kind == .attribute or sub_node.kind == .visibility_modifier) {
            cursor += step_size;
            continue;
        }
        if (sub_node.kind == .type_params or sub_node.kind == .param_list or
            sub_node.kind == .block or sub_node.kind == .fn_expr_body)
        {
            break;
        }
        if (sub_node.subtree_size <= 1 and !sub_node.flags.is_missing_or_injected and
            !sub_node.token.isNone() and sub_node.token.asInt() < tok_count)
        {
            const tok_kind = token_buffer.getToken(sub_node.token).kind;
            switch (tok_kind) {
                .kw_unsafe => result.has_unsafe = true,
                .kw_extern => result.has_extern = true,
                .kw_for => result.has_for = true,
                .kw_type => result.has_type_kw = true,
                .kw_const => result.has_const_kw = true,
                .lbrace, .semi => break,
                .lparen, .lbracket, .colon, .fat_arrow => {
                    if (root_node.kind != .impl_item) break;
                },
                else => {},
            }
        }
        cursor += 1;
    }
    return result;
}

/// Extracts the primary declared identifier token and slice from a CST declaration/member node.
fn extractCstItemDeclaredIdent(
    source: []const u8,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    item_cst: CstNodeIndex,
) ?struct { name: []const u8, span: Span } {
    if (item_cst.isNone() or item_cst.asInt() >= cst_arena.countNodes()) return null;
    const start_idx: usize = item_cst.asInt();
    const root_node = cst_arena.getNode(item_cst);
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, root_node.subtree_size), 1),
        cst_arena.countNodes(),
    );
    const tok_count = token_buffer.countTokens();

    const needs_introducer = switch (root_node.kind) {
        .mod_item,
        .fn_item,
        .struct_item,
        .enum_item,
        .union_item,
        .bit_field_item,
        .trait_item,
        .type_alias_item,
        .const_item,
        .trait_member,
        .impl_member,
        .extern_static_item,
        => true,
        .struct_field, .bit_field_member, .enum_variant => false,
        else => return null,
    };

    var has_seen_introducer = !needs_introducer;
    var cursor: usize = start_idx + 1;
    while (cursor < end_idx) {
        const sub_node = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
        const step_size: usize = @max(@as(usize, sub_node.subtree_size), 1);
        if (sub_node.kind == .attribute or sub_node.kind == .visibility_modifier) {
            cursor += step_size;
            continue;
        }
        if (sub_node.kind == .type_params or sub_node.kind == .param_list or
            sub_node.kind == .block or sub_node.kind == .fn_expr_body)
        {
            break;
        }
        if (sub_node.subtree_size <= 1 and !sub_node.flags.is_missing_or_injected and
            !sub_node.token.isNone() and sub_node.token.asInt() < tok_count)
        {
            const tok_rec = token_buffer.getToken(sub_node.token);
            if (!tok_rec.flags.is_synthesized) {
                switch (tok_rec.kind) {
                    .kw_fn,
                    .kw_struct,
                    .kw_enum,
                    .kw_union,
                    .kw_bit_field,
                    .kw_trait,
                    .kw_type,
                    .kw_const,
                    .kw_let,
                    .kw_var,
                    => {
                        has_seen_introducer = true;
                    },
                    .lparen, .lbracket, .lbrace, .colon, .eq, .semi => break,
                    else => {
                        if (!has_seen_introducer and root_node.kind == .mod_item and tok_rec.kind == .ident and
                            std.mem.eql(u8, symbol_resolver.extractTokenSlice(source, token_buffer, sub_node.token), "mod"))
                        {
                            has_seen_introducer = true;
                        } else if (has_seen_introducer and symbol_resolver.isIdentifierToken(tok_rec.kind)) {
                            const ident_slice = symbol_resolver.extractTokenSlice(source, token_buffer, sub_node.token);
                            if (ident_slice.len > 0) {
                                return .{
                                    .name = ident_slice,
                                    .span = token_buffer.getTokenSpan(file_id, sub_node.token),
                                };
                            }
                        }
                    },
                }
            }
        }
        cursor += 1;
    }
    return null;
}

/// Checks if `item_cst` carries an `@<wanted_attr>` attribute directly in its header.
fn hasDirectCstAttributeNamed(
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    item_cst: CstNodeIndex,
    wanted_attr: []const u8,
) bool {
    if (item_cst.isNone() or item_cst.asInt() >= cst_arena.countNodes()) return false;
    const start_idx: usize = item_cst.asInt();
    const root_node = cst_arena.getNode(item_cst);
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, root_node.subtree_size), 1),
        cst_arena.countNodes(),
    );
    const tok_count = token_buffer.countTokens();

    var cursor: usize = start_idx + 1;
    while (cursor < end_idx) {
        const sub_node = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
        const step_size: usize = @max(@as(usize, sub_node.subtree_size), 1);
        if (sub_node.kind == .attribute) {
            const attr_end = @min(cursor + step_size, end_idx);
            var attr_cur = cursor + 1;
            while (attr_cur < attr_end) : (attr_cur += 1) {
                const leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(attr_cur)));
                if (leaf.subtree_size <= 1 and !leaf.flags.is_missing_or_injected and
                    !leaf.token.isNone() and leaf.token.asInt() < tok_count)
                {
                    const tok_kind = token_buffer.getToken(leaf.token).kind;
                    if (symbol_resolver.isIdentifierToken(tok_kind)) {
                        if (std.mem.eql(
                            u8,
                            symbol_resolver.extractTokenSlice(source, token_buffer, leaf.token),
                            wanted_attr,
                        )) {
                            return true;
                        }
                        break;
                    }
                }
            }
            cursor = attr_end;
            continue;
        }
        if (sub_node.kind != .visibility_modifier) break;
        cursor += step_size;
    }
    return false;
}

/// Extracts the target nominal type name from an `.impl_item` CST header (`impl [T] Target` or `impl Trait for Target`).
fn extractImplTargetTypeNameFromCst(
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    impl_cst: CstNodeIndex,
) []const u8 {
    if (impl_cst.isNone() or impl_cst.asInt() >= cst_arena.countNodes()) return "";
    const start_idx: usize = impl_cst.asInt();
    const root_node = cst_arena.getNode(impl_cst);
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, root_node.subtree_size), 1),
        cst_arena.countNodes(),
    );
    const tok_count = token_buffer.countTokens();

    var first_type_name: []const u8 = "";
    var after_for_type_name: []const u8 = "";
    var has_seen_impl_kw = false;
    var has_seen_for_kw = false;
    var bracket_depth: u32 = 0;
    var paren_depth: u32 = 0;

    var cursor: usize = start_idx + 1;
    while (cursor < end_idx) {
        const sub_node = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
        const step_size: usize = @max(@as(usize, sub_node.subtree_size), 1);
        if (sub_node.kind == .attribute or sub_node.kind == .visibility_modifier or
            sub_node.kind == .type_params)
        {
            cursor += step_size;
            continue;
        }
        if (sub_node.kind == .block) break;
        if (sub_node.subtree_size <= 1 and !sub_node.flags.is_missing_or_injected and
            !sub_node.token.isNone() and sub_node.token.asInt() < tok_count)
        {
            const tok_kind = token_buffer.getToken(sub_node.token).kind;
            switch (tok_kind) {
                .kw_impl => has_seen_impl_kw = true,
                .lbrace => if (bracket_depth == 0 and paren_depth == 0) break,
                .lbracket => bracket_depth += 1,
                .rbracket => bracket_depth -|= 1,
                .lparen => paren_depth += 1,
                .rparen => paren_depth -|= 1,
                .kw_where => if (bracket_depth == 0 and paren_depth == 0) break,
                .kw_for => if (bracket_depth == 0 and paren_depth == 0) {
                    has_seen_for_kw = true;
                },
                else => {
                    if (has_seen_impl_kw and bracket_depth == 0 and paren_depth == 0 and
                        (symbol_resolver.isIdentifierToken(tok_kind) or tok_kind == .prim_type))
                    {
                        const lex = symbol_resolver.extractTokenSlice(source, token_buffer, sub_node.token);
                        if (has_seen_for_kw) {
                            if (after_for_type_name.len == 0) after_for_type_name = lex;
                        } else if (first_type_name.len == 0) {
                            first_type_name = lex;
                        }
                    }
                },
            }
        }
        cursor += 1;
    }
    return if (has_seen_for_kw) after_for_type_name else first_type_name;
}

/// Extracts the raw written CST type slice for parameter `wanted_param_name` inside `item_cst` (`""` if absent).
fn extractWrittenParamTypeSliceFromCst(
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    item_cst: CstNodeIndex,
    wanted_param_name: []const u8,
) []const u8 {
    if (item_cst.isNone() or item_cst.asInt() >= cst_arena.countNodes() or wanted_param_name.len == 0) return "";
    const start_idx: usize = item_cst.asInt();
    const root_node = cst_arena.getNode(item_cst);
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, root_node.subtree_size), 1),
        cst_arena.countNodes(),
    );
    const tok_count = token_buffer.countTokens();

    var cursor: usize = start_idx + 1;
    while (cursor < end_idx) {
        const sub_node = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
        const step_size: usize = @max(@as(usize, sub_node.subtree_size), 1);
        if (sub_node.kind == .block or sub_node.kind == .fn_expr_body) break;
        if (sub_node.kind == .param_list or sub_node.kind == .type_params) {
            const list_end = @min(cursor + step_size, end_idx);
            var param_cur = cursor + 1;
            while (param_cur < list_end) {
                const param_node = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(param_cur)));
                const param_step: usize = @max(@as(usize, param_node.subtree_size), 1);
                if (param_node.kind == .fn_param or param_node.kind == .type_param) {
                    const param_end = @min(param_cur + param_step, list_end);
                    var matched_name = false;
                    var has_seen_colon = false;
                    var ty_start_byte: ?u32 = null;
                    var ty_end_byte: u32 = 0;
                    var bracket_depth: u32 = 0;
                    var paren_depth: u32 = 0;

                    var leaf_i = param_cur + 1;
                    while (leaf_i < param_end) {
                        const leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(leaf_i)));
                        if (leaf.kind == .attribute) {
                            leaf_i += @max(@as(usize, leaf.subtree_size), 1);
                            continue;
                        }
                        if (leaf.subtree_size <= 1 and !leaf.flags.is_missing_or_injected and
                            !leaf.token.isNone() and leaf.token.asInt() < tok_count)
                        {
                            const tok_rec = token_buffer.getToken(leaf.token);
                            if (!tok_rec.flags.is_synthesized) {
                                if (!has_seen_colon) {
                                    if (tok_rec.kind == .colon) {
                                        has_seen_colon = true;
                                    } else if (symbol_resolver.isIdentifierToken(tok_rec.kind)) {
                                        const lex = symbol_resolver.extractTokenSlice(source, token_buffer, leaf.token);
                                        if (std.mem.eql(u8, lex, wanted_param_name)) matched_name = true;
                                    }
                                } else {
                                    if (bracket_depth == 0 and paren_depth == 0 and
                                        (tok_rec.kind == .eq or tok_rec.kind == .comma or
                                            tok_rec.kind == .rparen or tok_rec.kind == .rbracket))
                                    {
                                        break;
                                    }
                                    switch (tok_rec.kind) {
                                        .lbracket => bracket_depth += 1,
                                        .rbracket => bracket_depth -|= 1,
                                        .lparen => paren_depth += 1,
                                        .rparen => paren_depth -|= 1,
                                        else => {},
                                    }
                                    if (ty_start_byte == null) ty_start_byte = tok_rec.byte_offset;
                                    ty_end_byte = tok_rec.byte_offset + tok_rec.byte_len;
                                }
                            }
                        }
                        leaf_i += 1;
                    }
                    if (matched_name) {
                        if (ty_start_byte) |start_b| {
                            const s_u = @min(@as(usize, start_b), source.len);
                            const e_u = @min(@max(@as(usize, ty_end_byte), s_u), source.len);
                            return std.mem.trim(u8, source[s_u..e_u], " \t\r\n");
                        }
                        return "";
                    }
                    param_cur = param_end;
                    continue;
                }
                param_cur += 1;
            }
            cursor = list_end;
            continue;
        }
        cursor += 1;
    }
    return "";
}

/// Extracts the raw written CST return type slice after `:` (or legacy `->`) on a callable (`""` when omitted).
fn extractWrittenReturnTypeSliceFromCst(
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    item_cst: CstNodeIndex,
) []const u8 {
    if (item_cst.isNone() or item_cst.asInt() >= cst_arena.countNodes()) return "";
    const start_idx: usize = item_cst.asInt();
    const root_node = cst_arena.getNode(item_cst);
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, root_node.subtree_size), 1),
        cst_arena.countNodes(),
    );
    const tok_count = token_buffer.countTokens();

    var has_seen_param_list = false;
    var is_in_ret_type = false;
    var ret_start_byte: ?u32 = null;
    var ret_end_byte: u32 = 0;
    var paren_depth: u32 = 0;
    var bracket_depth: u32 = 0;

    var cursor: usize = start_idx + 1;
    while (cursor < end_idx) {
        const sub_node = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
        const step_size: usize = @max(@as(usize, sub_node.subtree_size), 1);
        if (sub_node.kind == .attribute or sub_node.kind == .visibility_modifier or
            sub_node.kind == .type_params)
        {
            cursor += step_size;
            continue;
        }
        if (sub_node.kind == .param_list) {
            has_seen_param_list = true;
            cursor += step_size;
            continue;
        }
        if (sub_node.kind == .block or sub_node.kind == .fn_expr_body) break;
        if (sub_node.subtree_size <= 1 and !sub_node.flags.is_missing_or_injected and
            !sub_node.token.isNone() and sub_node.token.asInt() < tok_count)
        {
            const tok_rec = token_buffer.getToken(sub_node.token);
            if (!tok_rec.flags.is_synthesized) {
                if (!has_seen_param_list) {
                    if (tok_rec.kind == .lparen) paren_depth += 1;
                    if (tok_rec.kind == .rparen) {
                        paren_depth -|= 1;
                        if (paren_depth == 0) has_seen_param_list = true;
                    }
                } else if (!is_in_ret_type) {
                    if (tok_rec.kind == .colon) {
                        is_in_ret_type = true;
                    } else if (tok_rec.kind == .lbrace or tok_rec.kind == .semi or
                        tok_rec.kind == .eq or tok_rec.kind == .fat_arrow or tok_rec.kind == .kw_where)
                    {
                        break;
                    }
                } else {
                    if (paren_depth == 0 and bracket_depth == 0 and
                        (tok_rec.kind == .lbrace or tok_rec.kind == .semi or
                            tok_rec.kind == .eq or tok_rec.kind == .fat_arrow or tok_rec.kind == .kw_where))
                    {
                        break;
                    }
                    switch (tok_rec.kind) {
                        .lparen => paren_depth += 1,
                        .rparen => paren_depth -|= 1,
                        .lbracket => bracket_depth += 1,
                        .rbracket => bracket_depth -|= 1,
                        else => {},
                    }
                    if (ret_start_byte == null) ret_start_byte = tok_rec.byte_offset;
                    ret_end_byte = tok_rec.byte_offset + tok_rec.byte_len;
                }
            }
        }
        cursor += 1;
    }
    if (ret_start_byte) |start_b| {
        const s_u = @min(@as(usize, start_b), source.len);
        const e_u = @min(@max(@as(usize, ret_end_byte), s_u), source.len);
        return std.mem.trim(u8, source[s_u..e_u], " \t\r\n");
    }
    return "";
}

/// Compares two type strings ignoring ASCII whitespace differences (`&mut [u8]` == `&mut [ u8 ]`).
fn eqlTypeSpellingNormalized(lhs: []const u8, rhs: []const u8) bool {
    var i: usize = 0;
    var j: usize = 0;
    while (true) {
        while (i < lhs.len and std.ascii.isWhitespace(lhs[i])) : (i += 1) {}
        while (j < rhs.len and std.ascii.isWhitespace(rhs[j])) : (j += 1) {}
        if (i >= lhs.len or j >= rhs.len) return i >= lhs.len and j >= rhs.len;
        if (lhs[i] != rhs[j]) return false;
        i += 1;
        j += 1;
    }
}

/// Returns `true` strictly when `cand` is an unambiguous CoreX scalar primitive or compound type sigil
/// (`&T`, `&mut T`, `*T`, `*mut T`, `[T; N]`, `Name[Arg]`, `T?`, `T!E`, `fn(…)`), never matching
/// plain capitalized English prose words like `Note`, `Warning`, `Empty?`, or `Ready?`.
fn isUnambiguousCorexTypeSyntax(cand: []const u8) bool {
    return isUnambiguousCorexTypeSyntaxWithContext(cand, null);
}

/// Evaluates `isUnambiguousCorexTypeSyntax` while verifying capitalized `<Atom>` identifiers inside
/// `<Atom>?` and `<Atom>!<Atom>` against built-in types, generic parameters, and in-scope `TYPE_ONLY` symbols.
fn isUnambiguousCorexTypeSyntaxWithContext(
    cand: []const u8,
    type_ctx_opt: ?DocTypeResolutionContext,
) bool {
    const trimmed = std.mem.trim(u8, cand, " \t");
    if (trimmed.len == 0 or trimmed.len > 64) return false;
    if (LOWERCASE_SCALAR_PRIM_SET.has(trimmed)) return true;

    if (std.mem.startsWith(u8, trimmed, "&mut ")) {
        return isPlausibleInnerTypeAtom(trimmed[5..], type_ctx_opt);
    }
    if (std.mem.startsWith(u8, trimmed, "&out ")) {
        return isPlausibleInnerTypeAtom(trimmed[5..], type_ctx_opt);
    }
    if (std.mem.startsWith(u8, trimmed, "&") and trimmed.len > 1 and trimmed[1] != '&') {
        return isPlausibleInnerTypeAtom(trimmed[1..], type_ctx_opt);
    }
    if (std.mem.startsWith(u8, trimmed, "*mut ")) {
        return isPlausibleInnerTypeAtom(trimmed[5..], type_ctx_opt);
    }
    if (std.mem.startsWith(u8, trimmed, "*") and trimmed.len > 1) {
        return isPlausibleInnerTypeAtom(trimmed[1..], type_ctx_opt);
    }
    if (trimmed[0] == '[' and trimmed[trimmed.len - 1] == ']' and trimmed.len >= 4) {
        // Bare `[T]` in `/|` is an `ADR-27B` intra-doc symbol link (`&[T]` matches `&` above); only `[T; N]` is a type:
        const inner = std.mem.trim(u8, trimmed[1 .. trimmed.len - 1], " \t");
        const semi_pos = std.mem.indexOfScalar(u8, inner, ';') orelse return false;
        return isPlausibleInnerTypeAtom(inner[0..semi_pos], type_ctx_opt);
    }
    if (std.mem.startsWith(u8, trimmed, "fn(") and std.mem.indexOfScalar(u8, trimmed, ')') != null) {
        return true;
    }
    if (trimmed[trimmed.len - 1] == '?' and trimmed.len >= 2) {
        return isVerifiedPostfixOrResultTypeAtom(trimmed[0 .. trimmed.len - 1], type_ctx_opt);
    }
    if (findTopLevelBangIndex(trimmed)) |bang_pos| {
        if (bang_pos > 0 and bang_pos + 1 < trimmed.len) {
            return isVerifiedPostfixOrResultTypeAtom(trimmed[0..bang_pos], type_ctx_opt) and
                isVerifiedPostfixOrResultTypeAtom(trimmed[bang_pos + 1 ..], type_ctx_opt);
        }
    }
    if (std.mem.indexOfScalar(u8, trimmed, '[')) |open_br| {
        if (open_br > 0 and trimmed[trimmed.len - 1] == ']') {
            const base_ident = trimmed[0..open_br];
            const inner_args = std.mem.trim(u8, trimmed[open_br + 1 .. trimmed.len - 1], " \t");
            return isTypeIdentSpelling(base_ident) and inner_args.len > 0;
        }
    }
    return false;
}

/// Finds a top-level `'!'` separator inside `text` outside `[]` and `()` (`null` for `!=` or absent `'!'`).
fn findTopLevelBangIndex(text: []const u8) ?usize {
    var bracket_depth: u32 = 0;
    var paren_depth: u32 = 0;
    for (text, 0..) |byte_val, idx| {
        switch (byte_val) {
            '[' => bracket_depth += 1,
            ']' => bracket_depth -|= 1,
            '(' => paren_depth += 1,
            ')' => paren_depth -|= 1,
            '!' => if (bracket_depth == 0 and paren_depth == 0) {
                if (idx + 1 < text.len and text[idx + 1] == '=') continue;
                return idx;
            },
            else => {},
        }
    }
    return null;
}

/// Returns `true` if `atom_raw` looks like a valid CoreX type atom inside `&T`, `*T`, or `[T; N]`.
fn isPlausibleInnerTypeAtom(atom_raw: []const u8, type_ctx_opt: ?DocTypeResolutionContext) bool {
    const atom = std.mem.trim(u8, atom_raw, " \t()");
    if (atom.len == 0) return false;
    if (LOWERCASE_SCALAR_PRIM_SET.has(atom)) return true;
    if (symbol_resolver.BUILTIN_TYPE_AND_GROUP_MAP.has(atom)) return true;
    if (isTypeIdentSpelling(atom)) return true;
    if (atom.len >= 3 and atom[0] == '[' and atom[atom.len - 1] == ']') {
        const slice_inner = std.mem.trim(u8, atom[1 .. atom.len - 1], " \t");
        if (std.mem.indexOfScalar(u8, slice_inner, ';')) |semi_pos| {
            return isPlausibleInnerTypeAtom(slice_inner[0..semi_pos], type_ctx_opt);
        }
        return isPlausibleInnerTypeAtom(slice_inner, type_ctx_opt);
    }
    return isUnambiguousCorexTypeSyntaxWithContext(atom, type_ctx_opt);
}

/// Verifies an `<Atom>` operand of `<Atom>?` or `<Atom>!<Atom>`, rejecting unresolved capitalized prose words
/// (`Empty?`, `Ready?`) unless `<Atom>` resolves to an actual primitive, built-in type/group, generic parameter,
/// or in-scope `TYPE_ONLY` symbol.
fn isVerifiedPostfixOrResultTypeAtom(atom_raw: []const u8, type_ctx_opt: ?DocTypeResolutionContext) bool {
    const atom = std.mem.trim(u8, atom_raw, " \t()");
    if (atom.len == 0) return false;
    if (LOWERCASE_SCALAR_PRIM_SET.has(atom)) return true;
    if (symbol_resolver.BUILTIN_TYPE_AND_GROUP_MAP.has(atom)) return true;
    if (isTypeIdentSpelling(atom)) {
        return isVerifiedInScopeTypeIdent(atom, type_ctx_opt);
    }
    if (atom.len >= 4 and atom[0] == '[' and atom[atom.len - 1] == ']') {
        const slice_inner = std.mem.trim(u8, atom[1 .. atom.len - 1], " \t");
        const semi_pos = std.mem.indexOfScalar(u8, slice_inner, ';') orelse return false;
        return isPlausibleInnerTypeAtom(slice_inner[0..semi_pos], type_ctx_opt);
    }
    return isUnambiguousCorexTypeSyntaxWithContext(atom, type_ctx_opt);
}

/// Checks whether capitalized identifier or dotted path `ident_path` resolves to a built-in type/group,
/// generic parameter on the item or container, or in-scope `TYPE_ONLY` declaration.
fn isVerifiedInScopeTypeIdent(
    ident_path: []const u8,
    type_ctx_opt: ?DocTypeResolutionContext,
) bool {
    if (ident_path.len == 0) return false;
    if (LOWERCASE_SCALAR_PRIM_SET.has(ident_path)) return true;
    if (symbol_resolver.BUILTIN_TYPE_AND_GROUP_MAP.has(ident_path)) return true;
    if (std.mem.eql(u8, ident_path, "Option") or std.mem.eql(u8, ident_path, "Result")) return true;
    for (symbol_resolver.BUILTIN_TRAIT_NAMES) |trait_name| {
        if (std.mem.eql(u8, ident_path, trait_name)) return true;
    }

    const type_ctx = type_ctx_opt orelse return false;

    if (std.mem.indexOfScalar(u8, ident_path, '.') == null) {
        if (std.mem.eql(u8, ident_path, "Self")) {
            const item_is_cont = !type_ctx.item_cst.isNone() and
                type_ctx.item_cst.asInt() < type_ctx.syntax_ctx.cst_arena.countNodes() and
                isContainerCstKind(type_ctx.syntax_ctx.cst_arena.getNode(type_ctx.item_cst).kind);
            return item_is_cont or
                !type_ctx.enclosing_nominal_sym_idx.isNone() or
                !type_ctx.enclosing_container_cst.isNone();
        }
        if (type_ctx.cst_sig_order.findGenericIndex(ident_path) != null) return true;
        if (!type_ctx.item_sym_idx.isNone() and type_ctx.item_sym_idx.asInt() < type_ctx.sym_table.countSymbols()) {
            for (type_ctx.sym_table.getGenericParamSpecs(type_ctx.item_sym_idx)) |gp| {
                if (std.mem.eql(u8, gp.name_text, ident_path)) return true;
            }
        }
        if (!type_ctx.enclosing_nominal_sym_idx.isNone() and
            type_ctx.enclosing_nominal_sym_idx.asInt() < type_ctx.sym_table.countSymbols())
        {
            for (type_ctx.sym_table.getGenericParamSpecs(type_ctx.enclosing_nominal_sym_idx)) |gp| {
                if (std.mem.eql(u8, gp.name_text, ident_path)) return true;
            }
        }
        if (findGenericParamInItemCst(
            type_ctx.syntax_ctx.source,
            type_ctx.syntax_ctx.file_id,
            type_ctx.syntax_ctx.token_buffer,
            type_ctx.syntax_ctx.cst_arena,
            type_ctx.enclosing_container_cst,
            ident_path,
        ) != null) {
            return true;
        }

        if (type_ctx.interner.lookup(ident_path)) |sym_id| {
            if (!type_ctx.module_scope.isNone()) {
                switch (type_ctx.sym_table.lookupLexical(
                    type_ctx.module_scope,
                    sym_id,
                    NamespaceMask.TYPE_ONLY,
                )) {
                    .found => |found_idx| {
                        const unwrapped = type_ctx.sym_table.unwrapAliasSymbolIdx(found_idx);
                        if (!unwrapped.isNone() and unwrapped.asInt() < type_ctx.sym_table.countSymbols()) {
                            const target_sym = type_ctx.sym_table.getSymbol(unwrapped).*;
                            if (!target_sym.flags.is_attribute_schema) return true;
                        }
                    },
                    else => {},
                }
            }
            if (!type_ctx.sym_table.cx_prelude_scope.isNone() and
                !type_ctx.sym_table.isCoreKernelFile(type_ctx.syntax_ctx.file_id))
            {
                const cx_found = type_ctx.sym_table.lookupInScopeDirect(
                    type_ctx.sym_table.cx_prelude_scope,
                    sym_id,
                    NamespaceMask.TYPE_ONLY,
                );
                if (!cx_found.isNone() and type_ctx.sym_table.getSymbol(cx_found).visibility == .public) {
                    return true;
                }
            }
            if (!type_ctx.sym_table.prelude_scope.isNone()) {
                const prel_found = type_ctx.sym_table.lookupInScopeDirect(
                    type_ctx.sym_table.prelude_scope,
                    sym_id,
                    NamespaceMask.TYPE_ONLY,
                );
                if (!prel_found.isNone()) {
                    const prel_sym = type_ctx.sym_table.getSymbol(type_ctx.sym_table.unwrapAliasSymbolIdx(prel_found)).*;
                    if (!prel_sym.flags.is_attribute_schema) return true;
                }
            }
        }

        if (findMatchingCstDeclarationInSubtree(
            type_ctx.syntax_ctx.source,
            type_ctx.syntax_ctx.file_id,
            type_ctx.syntax_ctx.token_buffer,
            type_ctx.syntax_ctx.cst_arena,
            .none,
            true,
            ident_path,
        )) |cst_hit| {
            if (!cst_hit.cst_node.isNone() and cst_hit.cst_node.asInt() < type_ctx.syntax_ctx.cst_arena.countNodes()) {
                switch (type_ctx.syntax_ctx.cst_arena.getNode(cst_hit.cst_node).kind) {
                    .struct_item,
                    .enum_item,
                    .union_item,
                    .bit_field_item,
                    .trait_item,
                    .type_alias_item,
                    => return true,
                    else => {},
                }
            }
        }
        return false;
    }

    // Dotted `Mod.Type` path: walk module qualifiers from `module_scope` and verify final segment in `TYPE_ONLY`:
    if (type_ctx.module_scope.isNone()) return false;
    var cur_scope = type_ctx.module_scope;
    var seg_it = std.mem.splitScalar(u8, ident_path, '.');
    while (seg_it.next()) |seg_text| {
        if (seg_text.len == 0 or cur_scope.isNone()) return false;
        const seg_id = type_ctx.interner.lookup(seg_text) orelse return false;
        if (seg_it.peek() != null) {
            const mod_idx = type_ctx.sym_table.unwrapAliasSymbolIdx(
                type_ctx.sym_table.lookupInScopeDirect(cur_scope, seg_id, NamespaceMask.ALL),
            );
            if (mod_idx.isNone() or mod_idx.asInt() >= type_ctx.sym_table.countSymbols()) return false;
            const mod_sym = type_ctx.sym_table.getSymbol(mod_idx).*;
            if (mod_sym.target_scope.isNone()) return false;
            if (mod_sym.target_scope.asInt() < type_ctx.sym_table.scope_arena.countScopes()) {
                const is_inline_mod_sym = mod_sym.kind == .module_sym and !mod_sym.ast_node.isNone();
                const mod_fid = type_ctx.sym_table.scope_arena.getScope(mod_sym.target_scope).file_id;
                ensureExternalSignaturesWarm(type_ctx.syntax_ctx.compiler_db, type_ctx.syntax_ctx.file_id, mod_fid);
                cur_scope = if (mod_sym.kind == .module_sym and !is_inline_mod_sym and !mod_fid.isNone())
                    (type_ctx.sym_table.file_module_scopes.get(mod_fid.asInt()) orelse mod_sym.target_scope)
                else
                    mod_sym.target_scope;
            } else {
                return false;
            }
        } else {
            const leaf_idx = type_ctx.sym_table.unwrapAliasSymbolIdx(
                type_ctx.sym_table.lookupInScopeDirect(cur_scope, seg_id, NamespaceMask.TYPE_ONLY),
            );
            if (leaf_idx.isNone() or leaf_idx.asInt() >= type_ctx.sym_table.countSymbols()) return false;
            return !type_ctx.sym_table.getSymbol(leaf_idx).flags.is_attribute_schema;
        }
    }
    return false;
}

/// Returns `true` if `ident` starts with an ASCII uppercase letter and contains only `[A-Za-z0-9_.]`.
fn isTypeIdentSpelling(ident: []const u8) bool {
    if (ident.len == 0 or !std.ascii.isUpper(ident[0])) return false;
    for (ident[1..]) |byte_val| {
        if (!std.ascii.isAlphanumeric(byte_val) and byte_val != '_' and byte_val != '.') return false;
    }
    return true;
}

/// Strips a single outer `` `…` `` backtick wrapper from `text` when no inner backtick exists.
fn stripOptionalSingleOuterBackticks(text: []const u8) []const u8 {
    if (text.len >= 3 and text[0] == '`' and text[text.len - 1] == '`' and
        std.mem.indexOfScalar(u8, text[1 .. text.len - 1], '`') == null)
    {
        return std.mem.trim(u8, text[1 .. text.len - 1], " \t");
    }
    return text;
}

/// Splits an optional top-level `= <default>` suffix from `cand` outside `[]`, `()`, `{}`, and quotes.
fn splitTypeCandidateDefaultSuffix(cand: []const u8) struct {
    type_part: []const u8,
    default_part: []const u8,
    has_default_eq: bool,
} {
    var bracket_depth: u32 = 0;
    var paren_depth: u32 = 0;
    var brace_depth: u32 = 0;
    var in_double_quote = false;
    var in_single_quote = false;

    var idx: usize = 0;
    while (idx < cand.len) : (idx += 1) {
        const ch_val = cand[idx];
        if (in_double_quote) {
            if (ch_val == '\\' and idx + 1 < cand.len) {
                idx += 1;
            } else if (ch_val == '"') {
                in_double_quote = false;
            }
            continue;
        }
        if (in_single_quote) {
            if (ch_val == '\\' and idx + 1 < cand.len) {
                idx += 1;
            } else if (ch_val == '\'') {
                in_single_quote = false;
            }
            continue;
        }
        switch (ch_val) {
            '"' => in_double_quote = true,
            '\'' => in_single_quote = true,
            '[' => bracket_depth += 1,
            ']' => bracket_depth -|= 1,
            '(' => paren_depth += 1,
            ')' => paren_depth -|= 1,
            '{' => brace_depth += 1,
            '}' => brace_depth -|= 1,
            '=' => if (bracket_depth == 0 and paren_depth == 0 and brace_depth == 0) {
                const prev_is_op = idx > 0 and
                    (cand[idx - 1] == '=' or cand[idx - 1] == '!' or
                        cand[idx - 1] == '<' or cand[idx - 1] == '>');
                const next_is_op = idx + 1 < cand.len and
                    (cand[idx + 1] == '=' or cand[idx + 1] == '>');
                if (!prev_is_op and !next_is_op) {
                    return .{
                        .type_part = std.mem.trim(u8, cand[0..idx], " \t"),
                        .default_part = std.mem.trim(u8, cand[idx + 1 ..], " \t"),
                        .has_default_eq = true,
                    };
                }
            },
            else => {},
        }
    }
    return .{
        .type_part = cand,
        .default_part = "",
        .has_default_eq = false,
    };
}

/// Detects a redundant post-sigil type or default-value annotation (`: x: <T> [= def] - desc`,
/// `: x: = def - desc`, or `= <T>: desc`), returning `(type_span_start, trim_after_sep_end, matched_type_slice)`
/// only when verified against the item's written/resolved type or unambiguous CoreX type syntax.
fn detectPostSigilRedundantType(
    source: []const u8,
    line_zero: doc_ast.DocLineSpan,
    entry: doc_ast.DocEntry,
    is_param_entry: bool,
    written_cst_type: []const u8,
    resolved_formatted_type: []const u8,
    alt_resolved_formatted_type: []const u8,
    type_ctx_opt: ?DocTypeResolutionContext,
) ?struct {
    type_start_byte: u32,
    trim_end_byte: u32,
    matched_type_text: []const u8,
} {
    const line_end: usize = @min(@as(usize, line_zero.contentEndByte()), source.len);
    var desc_start: usize = @min(@as(usize, entry.header_end_byte), line_end);
    while (desc_start < line_end and (source[desc_start] == ' ' or source[desc_start] == '\t')) : (desc_start += 1) {}
    if (desc_start >= line_end) return null;

    const rest = source[desc_start..line_end];
    var bracket_depth: u32 = 0;
    var paren_depth: u32 = 0;
    var in_tick = false;
    var sep_pos_opt: ?usize = null;
    var sep_byte_len: usize = 0;

    var scan_i: usize = 0;
    while (scan_i < rest.len and scan_i <= 96) : (scan_i += 1) {
        const ch_val = rest[scan_i];
        if (ch_val == '`') {
            in_tick = !in_tick;
            continue;
        }
        if (in_tick) continue;
        switch (ch_val) {
            '[' => bracket_depth += 1,
            ']' => bracket_depth -|= 1,
            '(' => paren_depth += 1,
            ')' => paren_depth -|= 1,
            else => {},
        }
        if (bracket_depth == 0 and paren_depth == 0 and scan_i > 0) {
            if (std.mem.startsWith(u8, rest[scan_i..], " - ")) {
                sep_pos_opt = scan_i;
                sep_byte_len = 3;
                break;
            }
            if (std.mem.startsWith(u8, rest[scan_i..], " \xE2\x80\x93 ")) {
                sep_pos_opt = scan_i;
                sep_byte_len = 5;
                break;
            }
            if (std.mem.startsWith(u8, rest[scan_i..], ": ")) {
                sep_pos_opt = scan_i;
                sep_byte_len = 2;
                break;
            }
        }
    }

    const sep_pos = sep_pos_opt orelse return null;
    var after_sep = desc_start + sep_pos + sep_byte_len;
    while (after_sep < line_end and (source[after_sep] == ' ' or source[after_sep] == '\t')) : (after_sep += 1) {}
    if (after_sep >= line_end) return null;

    const raw_cand = std.mem.trim(u8, rest[0..sep_pos], " \t");
    if (raw_cand.len == 0) return null;
    const stripped_cand = stripOptionalSingleOuterBackticks(raw_cand);
    if (stripped_cand.len == 0) return null;

    const split_def = splitTypeCandidateDefaultSuffix(stripped_cand);
    if (split_def.has_default_eq) {
        if (split_def.default_part.len == 0 or split_def.default_part.len > 48) return null;
        if (split_def.type_part.len == 0) {
            if (!is_param_entry) return null;
            return .{
                .type_start_byte = @intCast(desc_start),
                .trim_end_byte = @intCast(after_sep),
                .matched_type_text = stripped_cand,
            };
        }
    }

    const type_cand = if (split_def.has_default_eq)
        stripOptionalSingleOuterBackticks(split_def.type_part)
    else
        stripped_cand;
    if (type_cand.len == 0) return null;

    const matches_written = written_cst_type.len > 0 and eqlTypeSpellingNormalized(type_cand, written_cst_type);
    const matches_resolved = resolved_formatted_type.len > 0 and
        eqlTypeSpellingNormalized(type_cand, resolved_formatted_type);
    const matches_alt = alt_resolved_formatted_type.len > 0 and
        eqlTypeSpellingNormalized(type_cand, alt_resolved_formatted_type);
    const matches_syntax = isUnambiguousCorexTypeSyntaxWithContext(type_cand, type_ctx_opt);

    if (!matches_written and !matches_resolved and !matches_alt and !matches_syntax) return null;

    return .{
        .type_start_byte = @intCast(desc_start),
        .trim_end_byte = @intCast(after_sep),
        .matched_type_text = stripped_cand,
    };
}

/// Classifies the return type of a callable (`sym_idx` + CST fallback) for `W0417`, `W0214`, and `W0418`/`W0419`.
fn classifyCallableReturnShape(
    type_pool: *const InternPool,
    sym_table: *const SymbolTable,
    syntax_ctx: DocSyntaxContext,
    item_cst: CstNodeIndex,
    cst_kind: CstNodeKind,
    sym_idx: SymbolIndex,
) CallableReturnShape {
    var raw_ret_ty: TypeId = .err_ty;
    if (!sym_idx.isNone() and sym_idx.asInt() < sym_table.countSymbols()) {
        const sym_rec = sym_table.getSymbol(sym_idx).*;
        if (!sym_rec.type_id.isError()) {
            if (type_pool.getFnSignatureView(sym_rec.type_id)) |sig_view| {
                raw_ret_ty = sig_view.ret_ty;
            } else if (cst_kind == .subscript_item or sym_rec.extra_flags.is_subscript) {
                raw_ret_ty = sym_rec.type_id;
            }
        }
    }

    if (!raw_ret_ty.isError()) {
        var unwrapped = type_pool.unwrapUnderlyingType(raw_ret_ty);
        if (type_pool.isFutureType(unwrapped)) {
            if (type_pool.getFutureOutputType(unwrapped)) |fut_out| {
                raw_ret_ty = fut_out;
                unwrapped = type_pool.unwrapUnderlyingType(fut_out);
            }
        }
        if (unwrapped == .unit_ty or unwrapped == .never_ty) {
            return .{
                .resolved_ret_ty = raw_ret_ty,
                .ok_ty = raw_ret_ty,
                .forbids_returns_marker = true,
            };
        }
        const tag = type_pool.getTag(unwrapped);
        if (tag == .result_ty) {
            const node = type_pool.getNode(unwrapped);
            const ok_raw = TypeId.fromInt(node.lhs);
            const err_raw = TypeId.fromInt(node.rhs);
            const ok_unwrapped = type_pool.unwrapUnderlyingType(ok_raw);
            const is_ok_unit = ok_unwrapped == .unit_ty or ok_unwrapped == .never_ty;
            const is_ok_opt = !ok_unwrapped.isPrimitiveOrSentinel() and type_pool.getTag(ok_unwrapped) == .optional_ty;
            return .{
                .resolved_ret_ty = raw_ret_ty,
                .err_ty = err_raw,
                .ok_ty = ok_raw,
                .forbids_returns_marker = is_ok_unit,
                .allows_error_marker = true,
                .allows_option_marker = is_ok_opt,
            };
        }
        if (tag == .optional_ty) {
            const payload_raw = TypeId.fromInt(type_pool.getNode(unwrapped).lhs);
            return .{
                .resolved_ret_ty = raw_ret_ty,
                .ok_ty = payload_raw,
                .forbids_returns_marker = false,
                .allows_error_marker = false,
                .allows_option_marker = true,
            };
        }
        return .{
            .resolved_ret_ty = raw_ret_ty,
            .ok_ty = raw_ret_ty,
        };
    }

    // CST-only fallback for `@cfg`-inactive callables or unresolved return types:
    const written_ret = extractWrittenReturnTypeSliceFromCst(
        syntax_ctx.source,
        syntax_ctx.token_buffer,
        syntax_ctx.cst_arena,
        item_cst,
    );
    if (written_ret.len == 0 or std.mem.eql(u8, written_ret, "unit") or
        std.mem.eql(u8, written_ret, "()") or std.mem.eql(u8, written_ret, "never"))
    {
        return .{ .forbids_returns_marker = true };
    }
    const has_bang = std.mem.indexOfScalar(u8, written_ret, '!') != null;
    const has_question = std.mem.indexOfScalar(u8, written_ret, '?') != null;
    const is_unit_err = std.mem.startsWith(u8, written_ret, "unit!") or
        std.mem.startsWith(u8, written_ret, "unit !");
    return .{
        .forbids_returns_marker = is_unit_err,
        .allows_error_marker = has_bang,
        .allows_option_marker = has_question,
    };
}

// ---------- Error Enum Variant Inductive Collection -----------

/// Recursive worker collecting direct and `@from` / `@derive(From)` error enum variants up to `MAX_ERROR_UNION_DEPTH`.
fn collectErrorVariantsRecursive(
    allocator: std.mem.Allocator,
    sym_table: *const SymbolTable,
    type_pool: *const InternPool,
    syntax_ctx: DocSyntaxContext,
    raw_err_ty: TypeId,
    outer_prefix: []const u8,
    top_outer_ord: ?u16,
    next_inner_ord_ptr: *u16,
    depth: usize,
    visited_enums: *std.ArrayListUnmanaged(SymbolIndex),
    touched_files_out: ?*std.ArrayListUnmanaged(FileId),
    out: *CollectedErrorVariants,
) !void {
    if (depth >= MAX_ERROR_UNION_DEPTH) return;
    const base_err = type_pool.unwrapUnderlyingType(raw_err_ty);
    if (base_err.isError()) {
        if (depth == 0) out.is_generic_or_unresolved = true;
        return;
    }
    if (base_err.isPrimitiveOrSentinel()) return;

    const err_node = type_pool.getNode(base_err);
    switch (err_node.tag) {
        .type_param, .bind_once_group_var, .bind_many_any_var => {
            if (depth == 0) out.is_generic_or_unresolved = true;
            return;
        },
        .enum_ty => {},
        else => return,
    }

    const enum_sym_idx = resolveLiveSymbolIndex(
        sym_table,
        syntax_ctx,
        SymbolIndex.fromInt(err_node.rhs),
    );
    if (enum_sym_idx.isNone() or enum_sym_idx.asInt() >= sym_table.countSymbols()) return;
    for (visited_enums.items) |seen_sym| {
        if (seen_sym == enum_sym_idx) return;
    }
    try visited_enums.append(allocator, enum_sym_idx);
    defer _ = visited_enums.pop();

    const enum_sym = sym_table.getSymbol(enum_sym_idx).*;
    if (depth == 0) {
        out.outer_enum_name = enum_sym.name_text;
        out.outer_enum_sym = enum_sym_idx;
    }
    recordTouchedFile(allocator, touched_files_out, syntax_ctx.file_id, enum_sym.decl_span.file_id);

    const subst = type_system.NominalTypeSubst.init(type_pool, sym_table, base_err);

    // Index active `.enum_variant_sym` members in `enum_sym.target_scope`:
    const scope_members = if (!enum_sym.target_scope.isNone())
        sym_table.getScopeMembers(enum_sym.target_scope)
    else
        &[_]SymbolIndex{};

    var handled_active = std.AutoHashMapUnmanaged(u32, void).empty;
    defer handled_active.deinit(allocator);

    var cur_decl_ord: u16 = 0;

    // [1] Walk defining CST `.enum_variant` nodes in exact declaration order (including `@cfg`-inactive variants):
    if (!enum_sym.cst_node.isNone()) {
        if (lookupFileSyntaxTriplet(syntax_ctx, enum_sym.decl_span.file_id)) |def_view| {
            if (enum_sym.cst_node.asInt() < def_view.cst_arena.countNodes()) {
                const start_idx: usize = enum_sym.cst_node.asInt();
                const root_rec = def_view.cst_arena.getNode(enum_sym.cst_node);
                const end_idx: usize = @min(
                    start_idx + @max(@as(usize, root_rec.subtree_size), 1),
                    def_view.cst_arena.countNodes(),
                );
                var cursor: usize = start_idx + 1;
                while (cursor < end_idx) {
                    const sub_cst = CstNodeIndex.fromInt(@intCast(cursor));
                    const sub_rec = def_view.cst_arena.getNode(sub_cst);
                    const step_size: usize = @max(@as(usize, sub_rec.subtree_size), 1);
                    if (sub_rec.kind == .enum_variant) {
                        if (extractCstItemDeclaredIdent(
                            def_view.source,
                            enum_sym.decl_span.file_id,
                            def_view.token_buffer,
                            def_view.cst_arena,
                            sub_cst,
                        )) |var_ident| {
                            var active_var_idx: SymbolIndex = .none;
                            for (scope_members) |mem_idx| {
                                const mem_sym = sym_table.getSymbol(mem_idx);
                                if (mem_sym.kind == .enum_variant_sym and
                                    std.mem.eql(u8, mem_sym.name_text, var_ident.name))
                                {
                                    active_var_idx = mem_idx;
                                    break;
                                }
                            }

                            const stable_var_name = if (!active_var_idx.isNone())
                                sym_table.getSymbol(active_var_idx).name_text
                            else blk_copy: {
                                const owned = try allocator.dupe(u8, var_ident.name);
                                try out.owned_strings.append(allocator, owned);
                                break :blk_copy owned;
                            };

                            if (depth == 0 and std.mem.eql(u8, stable_var_name, enum_sym.name_text)) {
                                out.has_literal_self_named_variant = true;
                            }

                            const this_outer_ord: u16 = top_outer_ord orelse cur_decl_ord;
                            const this_inner_ord: u16 = if (depth == 0) 0 else blk_in: {
                                next_inner_ord_ptr.* = @min(next_inner_ord_ptr.* +| 1, std.math.maxInt(u16));
                                break :blk_in next_inner_ord_ptr.*;
                            };

                            try out.entries.append(allocator, .{
                                .variant_name = stable_var_name,
                                .outer_name = outer_prefix,
                                .enum_name = enum_sym.name_text,
                                .sym_idx = active_var_idx,
                                .decl_span = if (!active_var_idx.isNone())
                                    sym_table.getSymbol(active_var_idx).decl_span
                                else
                                    var_ident.span,
                                .outer_ord = this_outer_ord,
                                .inner_ord = this_inner_ord,
                                .is_direct = (depth == 0),
                            });

                            if (!active_var_idx.isNone()) {
                                try handled_active.put(allocator, active_var_idx.asInt(), {});
                                const var_sym = sym_table.getSymbol(active_var_idx).*;
                                const payload_ty = subst.lookupExisting(type_pool, var_sym.type_id);
                                const is_from_wrap = var_sym.flags.is_from_error or
                                    enum_sym.derive_mask.has_from or
                                    (type_pool.getDerivedFromVariant(payload_ty, base_err) != null);
                                if (is_from_wrap and !payload_ty.isError() and payload_ty != .unit_ty) {
                                    const next_prefix = if (outer_prefix.len == 0)
                                        stable_var_name
                                    else blk_pref: {
                                        const joined = try std.fmt.allocPrint(
                                            allocator,
                                            "{s}.{s}",
                                            .{ outer_prefix, stable_var_name },
                                        );
                                        try out.owned_strings.append(allocator, joined);
                                        break :blk_pref joined;
                                    };
                                    var local_inner_counter: u16 = 0;
                                    const inner_counter_ptr = if (depth == 0)
                                        &local_inner_counter
                                    else
                                        next_inner_ord_ptr;
                                    try collectErrorVariantsRecursive(
                                        allocator,
                                        sym_table,
                                        type_pool,
                                        syntax_ctx,
                                        payload_ty,
                                        next_prefix,
                                        this_outer_ord,
                                        inner_counter_ptr,
                                        depth + 1,
                                        visited_enums,
                                        touched_files_out,
                                        out,
                                    );
                                }
                            } else if (enum_sym.derive_mask.has_from or
                                hasDirectCstAttributeNamed(
                                    def_view.source,
                                    def_view.token_buffer,
                                    def_view.cst_arena,
                                    sub_cst,
                                    "from",
                                ))
                            {
                                // Inactive `@cfg` `@from` variant: resolve single tuple payload enum by name if present:
                                if (extractSingleVariantPayloadTypeIdent(
                                    def_view.source,
                                    def_view.token_buffer,
                                    def_view.cst_arena,
                                    sub_cst,
                                )) |payload_name| {
                                    if (lookupEnumTypeInScopeByName(sym_table, enum_sym.scope_id, payload_name)) |inner_ty| {
                                        const next_prefix = if (outer_prefix.len == 0)
                                            stable_var_name
                                        else blk_pref: {
                                            const joined = try std.fmt.allocPrint(
                                                allocator,
                                                "{s}.{s}",
                                                .{ outer_prefix, stable_var_name },
                                            );
                                            try out.owned_strings.append(allocator, joined);
                                            break :blk_pref joined;
                                        };
                                        var local_inner_counter: u16 = 0;
                                        const inner_counter_ptr = if (depth == 0)
                                            &local_inner_counter
                                        else
                                            next_inner_ord_ptr;
                                        try collectErrorVariantsRecursive(
                                            allocator,
                                            sym_table,
                                            type_pool,
                                            syntax_ctx,
                                            inner_ty,
                                            next_prefix,
                                            this_outer_ord,
                                            inner_counter_ptr,
                                            depth + 1,
                                            visited_enums,
                                            touched_files_out,
                                            out,
                                        );
                                    }
                                }
                            }
                            cur_decl_ord = @min(cur_decl_ord +| 1, std.math.maxInt(u16));
                        }
                        cursor += step_size;
                        continue;
                    }
                    cursor += 1;
                }
            }
        }
    }

    // [2] Append any remaining active `.enum_variant_sym` members ONLY for synthetic/built-in enums without CST variants:
    if (cur_decl_ord == 0 or enum_sym.flags.is_builtin) {
        for (scope_members) |mem_idx| {
            if (handled_active.contains(mem_idx.asInt())) continue;
            const var_sym = sym_table.getSymbol(mem_idx).*;
            if (var_sym.kind != .enum_variant_sym) continue;

            if (depth == 0 and std.mem.eql(u8, var_sym.name_text, enum_sym.name_text)) {
                out.has_literal_self_named_variant = true;
            }
            const eff_ord: u16 = if (cur_decl_ord > 0) cur_decl_ord else var_sym.member_ordinal;
            const this_outer_ord: u16 = top_outer_ord orelse eff_ord;
            const this_inner_ord: u16 = if (depth == 0) 0 else blk_in: {
                next_inner_ord_ptr.* = @min(next_inner_ord_ptr.* +| 1, std.math.maxInt(u16));
                break :blk_in next_inner_ord_ptr.*;
            };

            try out.entries.append(allocator, .{
                .variant_name = var_sym.name_text,
                .outer_name = outer_prefix,
                .enum_name = enum_sym.name_text,
                .sym_idx = mem_idx,
                .decl_span = var_sym.decl_span,
                .outer_ord = this_outer_ord,
                .inner_ord = this_inner_ord,
                .is_direct = (depth == 0),
            });

            const payload_ty = subst.lookupExisting(type_pool, var_sym.type_id);
            const is_from_wrap = var_sym.flags.is_from_error or
                enum_sym.derive_mask.has_from or
                (type_pool.getDerivedFromVariant(payload_ty, base_err) != null);
            if (is_from_wrap and !payload_ty.isError() and payload_ty != .unit_ty) {
                const next_prefix = if (outer_prefix.len == 0)
                    var_sym.name_text
                else blk_pref: {
                    const joined = try std.fmt.allocPrint(allocator, "{s}.{s}", .{ outer_prefix, var_sym.name_text });
                    try out.owned_strings.append(allocator, joined);
                    break :blk_pref joined;
                };
                var local_inner_counter: u16 = 0;
                const inner_counter_ptr = if (depth == 0) &local_inner_counter else next_inner_ord_ptr;
                try collectErrorVariantsRecursive(
                    allocator,
                    sym_table,
                    type_pool,
                    syntax_ctx,
                    payload_ty,
                    next_prefix,
                    this_outer_ord,
                    inner_counter_ptr,
                    depth + 1,
                    visited_enums,
                    touched_files_out,
                    out,
                );
            }
            cur_decl_ord = @min(eff_ord +| 1, std.math.maxInt(u16));
        }
    }
}

/// Extracts a single identifier inside `Variant(PayloadType)` from an `.enum_variant` CST subtree.
fn extractSingleVariantPayloadTypeIdent(
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    variant_cst: CstNodeIndex,
) ?[]const u8 {
    if (variant_cst.isNone() or variant_cst.asInt() >= cst_arena.countNodes()) return null;
    const start_idx: usize = variant_cst.asInt();
    const root_rec = cst_arena.getNode(variant_cst);
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, root_rec.subtree_size), 1),
        cst_arena.countNodes(),
    );
    const tok_count = token_buffer.countTokens();

    var in_parens = false;
    var payload_ident: ?[]const u8 = null;
    var cursor: usize = start_idx + 1;
    while (cursor < end_idx) : (cursor += 1) {
        const sub = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
        if (sub.kind == .attribute) {
            if (sub.subtree_size > 1) cursor += @as(usize, sub.subtree_size) - 1;
            continue;
        }
        if (sub.subtree_size <= 1 and !sub.flags.is_missing_or_injected and
            !sub.token.isNone() and sub.token.asInt() < tok_count)
        {
            const tok_kind = token_buffer.getToken(sub.token).kind;
            if (!in_parens) {
                if (tok_kind == .lparen) in_parens = true;
            } else {
                if (tok_kind == .rparen) return payload_ident;
                if (tok_kind == .comma) return null;
                if (symbol_resolver.isIdentifierToken(tok_kind)) {
                    if (payload_ident != null) return null;
                    payload_ident = symbol_resolver.extractTokenSlice(source, token_buffer, sub.token);
                }
            }
        }
    }
    return null;
}

/// Looks up an `.enum_sym` named `type_name` inside `scope_id`'s lexical chain and returns its `TypeId`.
fn lookupEnumTypeInScopeByName(
    sym_table: *const SymbolTable,
    scope_id: ScopeId,
    type_name: []const u8,
) ?TypeId {
    var cur_scope = scope_id;
    var steps: usize = 0;
    while (!cur_scope.isNone() and cur_scope.asInt() < sym_table.scope_arena.countScopes() and
        steps < 16) : (steps += 1)
    {
        for (sym_table.getScopeMembers(cur_scope)) |mem_idx| {
            const resolved_idx = sym_table.unwrapAliasSymbolIdx(mem_idx);
            if (resolved_idx.isNone() or resolved_idx.asInt() >= sym_table.countSymbols()) continue;
            const sym = sym_table.getSymbol(resolved_idx).*;
            if (sym.kind == .enum_sym and std.mem.eql(u8, sym.name_text, type_name) and !sym.type_id.isError()) {
                return sym.type_id;
            }
        }
        cur_scope = sym_table.scope_arena.getScope(cur_scope).parent;
    }
    return null;
}

// ---------- 4-Tier Intra-Doc `[SymbolPath]` Helpers -----------

/// Searches `@cfg`-inactive or active top-level/member CST declarations inside `container_cst` (or root `0`) for `wanted_name`.
fn findMatchingCstDeclarationInSubtree(
    source: []const u8,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    container_cst: CstNodeIndex,
    is_file_root: bool,
    wanted_name: []const u8,
) ?DocResolvedTarget {
    const total_cst = cst_arena.countNodes();
    if (total_cst == 0 or wanted_name.len == 0) return null;
    if (!is_file_root and (container_cst.isNone() or container_cst.asInt() >= total_cst)) return null;

    const root_idx: usize = if (is_file_root) 0 else container_cst.asInt();
    const root_rec = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(root_idx)));
    const end_idx: usize = if (is_file_root)
        total_cst
    else
        @min(root_idx + @max(@as(usize, root_rec.subtree_size), 1), total_cst);

    const is_mod_scope = is_file_root or root_rec.kind == .mod_item;
    var cursor: usize = root_idx + 1;
    while (cursor < end_idx) {
        const sub_cst = CstNodeIndex.fromInt(@intCast(cursor));
        const sub_rec = cst_arena.getNode(sub_cst);
        const step_size: usize = @max(@as(usize, sub_rec.subtree_size), 1);

        if (is_mod_scope and sub_rec.kind == .extern_block_item) {
            cursor += 1;
            continue;
        }
        if (!is_file_root and sub_rec.kind == .block and cursor == root_idx + 1) {
            cursor += 1;
            continue;
        }

        const is_matchable_child = if (is_mod_scope)
            switch (sub_rec.kind) {
                .mod_item,
                .fn_item,
                .struct_item,
                .enum_item,
                .union_item,
                .bit_field_item,
                .trait_item,
                .type_alias_item,
                .const_item,
                .extern_static_item,
                => true,
                else => false,
            }
        else switch (sub_rec.kind) {
            .struct_field,
            .bit_field_member,
            .enum_variant,
            .trait_member,
            .impl_member,
            .fn_item,
            .const_item,
            .type_alias_item,
            => true,
            else => false,
        };

        if (is_matchable_child) {
            if (extractCstItemDeclaredIdent(source, file_id, token_buffer, cst_arena, sub_cst)) |decl_id| {
                if (std.mem.eql(u8, decl_id.name, wanted_name)) {
                    return .{
                        .kind = .inactive_cfg_cst,
                        .decl_span = decl_id.span,
                        .target_file_id = file_id,
                        .cst_node = sub_cst,
                    };
                }
            }
            cursor += step_size;
            continue;
        }

        if (is_mod_scope and (sub_rec.kind == .impl_item or sub_rec.kind == .test_item or
            sub_rec.kind == .bench_item or sub_rec.kind == .subscript_item or
            sub_rec.kind == .compile_assert_item))
        {
            cursor += step_size;
            continue;
        }
        cursor += 1;
    }
    return null;
}

/// Checks if `wanted_name` matches a generic parameter in `item_cst`'s `.type_params`, returning its `Span`.
fn findGenericParamInItemCst(
    source: []const u8,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    item_cst: CstNodeIndex,
    wanted_name: []const u8,
) ?Span {
    if (item_cst.isNone() or item_cst.asInt() >= cst_arena.countNodes() or wanted_name.len == 0) return null;
    const start_idx: usize = item_cst.asInt();
    const root_rec = cst_arena.getNode(item_cst);
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, root_rec.subtree_size), 1),
        cst_arena.countNodes(),
    );
    const tok_count = token_buffer.countTokens();

    var cursor: usize = start_idx + 1;
    while (cursor < end_idx) {
        const sub_rec = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
        const step_size: usize = @max(@as(usize, sub_rec.subtree_size), 1);
        if (sub_rec.kind == .param_list or sub_rec.kind == .block or sub_rec.kind == .fn_expr_body) break;
        if (sub_rec.kind == .type_params) {
            const list_end = @min(cursor + step_size, end_idx);
            var tp_cur = cursor + 1;
            while (tp_cur < list_end) {
                const tp_rec = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(tp_cur)));
                const tp_step: usize = @max(@as(usize, tp_rec.subtree_size), 1);
                if (tp_rec.kind == .type_param) {
                    const tp_end = @min(tp_cur + tp_step, list_end);
                    var leaf_i = tp_cur + 1;
                    while (leaf_i < tp_end) : (leaf_i += 1) {
                        const leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(leaf_i)));
                        if (leaf.kind == .attribute) {
                            if (leaf.subtree_size > 1) leaf_i += @as(usize, leaf.subtree_size) - 1;
                            continue;
                        }
                        if (leaf.subtree_size <= 1 and !leaf.flags.is_missing_or_injected and
                            !leaf.token.isNone() and leaf.token.asInt() < tok_count)
                        {
                            const tok_kind = token_buffer.getToken(leaf.token).kind;
                            if (tok_kind == .colon or tok_kind == .eq) break;
                            if (tok_kind == .kw_const) continue;
                            if (symbol_resolver.isIdentifierToken(tok_kind)) {
                                if (std.mem.eql(
                                    u8,
                                    symbol_resolver.extractTokenSlice(source, token_buffer, leaf.token),
                                    wanted_name,
                                )) {
                                    return token_buffer.getTokenSpan(file_id, leaf.token);
                                }
                                break;
                            }
                        }
                    }
                    tp_cur = tp_end;
                    continue;
                }
                tp_cur += 1;
            }
            break;
        }
        cursor += 1;
    }
    return null;
}

/// Checks if `builtin_tid` supports associated constant `member_name` (`[u32.MAX]`, `[f64.PI]`, `[Option.None]`).
fn resolveBuiltinTypeMemberOrAssocConst(
    sym_table: *const SymbolTable,
    interner: *const StringInterner,
    builtin_tid: TypeId,
    member_name: []const u8,
) ?DocResolvedTarget {
    const member_scope = sym_table.getBuiltinTypeMemberScope(builtin_tid);
    if (!member_scope.isNone()) {
        if (interner.lookup(member_name)) |mem_id| {
            const found_idx = sym_table.lookupInScopeDirect(member_scope, mem_id, NamespaceMask.ALL);
            if (!found_idx.isNone()) {
                const unwrapped = sym_table.unwrapAliasSymbolIdx(found_idx);
                const sym = sym_table.getSymbol(unwrapped).*;
                return .{
                    .kind = .symbol,
                    .sym_idx = unwrapped,
                    .decl_span = sym.decl_span,
                    .target_file_id = sym.decl_span.file_id,
                    .target_scope = sym.target_scope,
                    .type_id = sym.type_id,
                };
            }
        }
    }

    const is_int_prim = switch (builtin_tid) {
        .i8_ty,
        .i16_ty,
        .i32_ty,
        .i64_ty,
        .i128_ty,
        .isize_ty,
        .u8_ty,
        .u16_ty,
        .u32_ty,
        .u64_ty,
        .u128_ty,
        .usize_ty,
        => true,
        else => false,
    };
    if (is_int_prim and INT_PRIM_ASSOC_CONST_SET.has(member_name)) {
        return .{ .kind = .builtin_primitive_or_group, .type_id = builtin_tid };
    }
    if ((builtin_tid == .f32_ty or builtin_tid == .f64_ty) and FLOAT_PRIM_ASSOC_CONST_SET.has(member_name)) {
        return .{ .kind = .builtin_primitive_or_group, .type_id = builtin_tid };
    }
    return null;
}

/// Steps `.Seg1.Seg2…` member projections starting from `base_target` across `SymbolTable` and `@cfg`-inactive CSTs.
fn stepDocLinkMemberSegments(
    sym_table: *const SymbolTable,
    type_pool: *const InternPool,
    interner: *const StringInterner,
    syntax_ctx: DocSyntaxContext,
    base_target: DocResolvedTarget,
    rem_segments: []const []const u8,
    touched_files_out: ?*std.ArrayListUnmanaged(FileId),
) ?DocResolvedTarget {
    var cur = base_target;
    for (rem_segments) |seg_name| {
        if (seg_name.len == 0) return null;

        if ((cur.kind == .builtin_primitive_or_group or
            (cur.kind == .self_type and cur.sym_idx.isNone())) and !cur.type_id.isError())
        {
            if (resolveBuiltinTypeMemberOrAssocConst(sym_table, interner, cur.type_id, seg_name)) |prim_mem| {
                cur = prim_mem;
                if (!cur.target_file_id.isNone()) {
                    recordTouchedFile(sym_table.allocator, touched_files_out, syntax_ctx.file_id, cur.target_file_id);
                }
                continue;
            }
            if (cur.kind == .builtin_primitive_or_group) return null;
        }

        if (!cur.sym_idx.isNone() and cur.sym_idx.asInt() < sym_table.countSymbols()) {
            var cur_sym_idx = resolveLiveSymbolIndex(sym_table, syntax_ctx, cur.sym_idx);
            var cur_sym = sym_table.getSymbol(cur_sym_idx).*;
            recordTouchedFile(sym_table.allocator, touched_files_out, syntax_ctx.file_id, cur_sym.decl_span.file_id);

            // Built-in `Option.{Some, None}` and `Result.{Ok, Err}` variants:
            if (cur_sym.flags.is_builtin) {
                if (std.mem.eql(u8, cur_sym.name_text, "Option") and
                    (std.mem.eql(u8, seg_name, "Some") or std.mem.eql(u8, seg_name, "None")))
                {
                    cur = .{ .kind = .builtin_primitive_or_group, .sym_idx = .none };
                    continue;
                }
                if (std.mem.eql(u8, cur_sym.name_text, "Result") and
                    (std.mem.eql(u8, seg_name, "Ok") or std.mem.eql(u8, seg_name, "Err")))
                {
                    cur = .{ .kind = .builtin_primitive_or_group, .sym_idx = .none };
                    continue;
                }
            }

            // Follow `type Alias = Target;` or `distinct` / refinement aliases to their underlying nominal or primitive:
            if ((cur_sym.kind == .type_alias_sym or cur_sym.kind == .distinct_type_sym or
                cur_sym.kind == .refined_type_sym) and !cur_sym.type_id.isError())
            {
                const underlying_ty = type_pool.unwrapUnderlyingType(cur_sym.type_id);
                if (underlying_ty.isSizedPrimitive()) {
                    cur = resolveBuiltinTypeMemberOrAssocConst(sym_table, interner, underlying_ty, seg_name) orelse
                        return null;
                    continue;
                }
                if (!underlying_ty.isError() and !underlying_ty.isPrimitiveOrSentinel()) {
                    const u_node = type_pool.getNode(underlying_ty);
                    if (u_node.tag == .struct_ty or u_node.tag == .enum_ty or
                        u_node.tag == .union_ty or u_node.tag == .bit_field_ty or u_node.tag == .trait_ty)
                    {
                        const nom_idx = resolveLiveSymbolIndex(
                            sym_table,
                            syntax_ctx,
                            SymbolIndex.fromInt(u_node.rhs),
                        );
                        if (!nom_idx.isNone() and nom_idx.asInt() < sym_table.countSymbols()) {
                            cur_sym_idx = nom_idx;
                            cur_sym = sym_table.getSymbol(cur_sym_idx).*;
                            recordTouchedFile(
                                sym_table.allocator,
                                touched_files_out,
                                syntax_ctx.file_id,
                                cur_sym.decl_span.file_id,
                            );
                        }
                    }
                }
            }

            var matched_next: ?DocResolvedTarget = null;
            var target_scope_fid: FileId = .none;
            const is_inline_mod_sym = cur_sym.kind == .module_sym and !cur_sym.ast_node.isNone();
            if (!cur_sym.target_scope.isNone() and cur_sym.target_scope.asInt() < sym_table.scope_arena.countScopes()) {
                target_scope_fid = sym_table.scope_arena.getScope(cur_sym.target_scope).file_id;
                if (!target_scope_fid.isNone()) {
                    recordTouchedFile(sym_table.allocator, touched_files_out, syntax_ctx.file_id, target_scope_fid);
                    ensureExternalSignaturesWarm(syntax_ctx.compiler_db, syntax_ctx.file_id, target_scope_fid);
                }
                const live_lookup_scope = if (cur_sym.kind == .module_sym and !is_inline_mod_sym and !target_scope_fid.isNone())
                    (sym_table.file_module_scopes.get(target_scope_fid.asInt()) orelse cur_sym.target_scope)
                else
                    cur_sym.target_scope;
                if (interner.lookup(seg_name)) |seg_id| {
                    const raw_found = sym_table.lookupInScopeDirect(live_lookup_scope, seg_id, NamespaceMask.ALL);
                    if (!raw_found.isNone()) {
                        if (cur_sym.kind == .module_sym and !syntax_ctx.file_id.isNone() and
                            !target_scope_fid.isNone() and target_scope_fid != syntax_ctx.file_id and
                            !sym_table.canAccessSymbolFromFile(syntax_ctx.file_id, raw_found))
                        {
                            return null;
                        }
                        const unwrapped = sym_table.unwrapAliasSymbolIdx(raw_found);
                        const next_sym = sym_table.getSymbol(unwrapped).*;
                        recordTouchedFile(
                            sym_table.allocator,
                            touched_files_out,
                            syntax_ctx.file_id,
                            next_sym.decl_span.file_id,
                        );
                        matched_next = .{
                            .kind = .symbol,
                            .sym_idx = unwrapped,
                            .decl_span = next_sym.decl_span,
                            .target_file_id = next_sym.decl_span.file_id,
                            .target_scope = next_sym.target_scope,
                            .type_id = next_sym.type_id,
                            .cst_node = next_sym.cst_node,
                        };
                    }
                }
            }

            // Fallback to `@cfg`-inactive CST member inside target module root (`module_sym`) or `cur_sym.cst_node`:
            if (matched_next == null and cur_sym.kind == .module_sym and !is_inline_mod_sym and !target_scope_fid.isNone()) {
                if (lookupFileSyntaxTriplet(syntax_ctx, target_scope_fid)) |ext_view| {
                    matched_next = findMatchingCstDeclarationInSubtree(
                        ext_view.source,
                        target_scope_fid,
                        ext_view.token_buffer,
                        ext_view.cst_arena,
                        .none,
                        true,
                        seg_name,
                    );
                }
            }
            if (matched_next == null and (cur_sym.kind != .module_sym or is_inline_mod_sym) and !cur_sym.cst_node.isNone()) {
                if (lookupFileSyntaxTriplet(syntax_ctx, cur_sym.decl_span.file_id)) |def_view| {
                    matched_next = findMatchingCstDeclarationInSubtree(
                        def_view.source,
                        cur_sym.decl_span.file_id,
                        def_view.token_buffer,
                        def_view.cst_arena,
                        cur_sym.cst_node,
                        false,
                        seg_name,
                    );
                }
            }

            cur = matched_next orelse return null;
            continue;
        }

        if ((cur.kind == .inactive_cfg_cst or
            (cur.kind == .self_type and cur.sym_idx.isNone())) and
            !cur.cst_node.isNone() and !cur.target_file_id.isNone())
        {
            const def_view = lookupFileSyntaxTriplet(syntax_ctx, cur.target_file_id) orelse return null;
            cur = findMatchingCstDeclarationInSubtree(
                def_view.source,
                cur.target_file_id,
                def_view.token_buffer,
                def_view.cst_arena,
                cur.cst_node,
                false,
                seg_name,
            ) orelse return null;
            continue;
        }

        if (!cur.target_scope.isNone()) {
            if (interner.lookup(seg_name)) |seg_id| {
                const raw_found = sym_table.lookupInScopeDirect(cur.target_scope, seg_id, NamespaceMask.ALL);
                if (!raw_found.isNone()) {
                    const unwrapped = sym_table.unwrapAliasSymbolIdx(raw_found);
                    const next_sym = sym_table.getSymbol(unwrapped).*;
                    recordTouchedFile(
                        sym_table.allocator,
                        touched_files_out,
                        syntax_ctx.file_id,
                        next_sym.decl_span.file_id,
                    );
                    cur = .{
                        .kind = .symbol,
                        .sym_idx = unwrapped,
                        .decl_span = next_sym.decl_span,
                        .target_file_id = next_sym.decl_span.file_id,
                        .target_scope = next_sym.target_scope,
                        .type_id = next_sym.type_id,
                        .cst_node = next_sym.cst_node,
                    };
                    continue;
                }
            }
        }
        return null;
    }
    return cur;
}

/// Parses a slash-containing `[ModPath]` or `[ModPath.Symbol.Member]` intra-doc link and resolves it.
fn resolveSlashModuleDocLink(
    sym_table: *SymbolTable,
    type_pool: *const InternPool,
    interner: *StringInterner,
    syntax_ctx: DocSyntaxContext,
    link_target: []const u8,
    touched_files_out: ?*std.ArrayListUnmanaged(FileId),
) ?DocResolvedTarget {
    // Classification of module-path anchor prefix inside a slash-delimited intra-doc link:
    const PathKind = enum {
        /// Current-directory relative path (`./…`).
        relative_current,
        /// Parent-directory relative path (`../…`).
        relative_parent,
        /// Package-root or dependency-alias path (`pkg/…`, `cx/…`, `dep/…`).
        rooted,
    };
    var path_kind: PathKind = .rooted;
    var up_hops: usize = 0;
    var cursor: usize = 0;

    if (std.mem.startsWith(u8, link_target, "./")) {
        path_kind = .relative_current;
        cursor = 2;
    } else if (std.mem.startsWith(u8, link_target, "../")) {
        path_kind = .relative_parent;
        while (std.mem.startsWith(u8, link_target[cursor..], "../")) {
            up_hops += 1;
            cursor += 3;
        }
    }
    if (cursor >= link_target.len) return null;

    const after_prefix = link_target[cursor..];
    const last_slash_rel = std.mem.lastIndexOfScalar(u8, after_prefix, '/');
    const tail_mod_start: usize = if (last_slash_rel) |sl_idx| sl_idx + 1 else 0;
    if (tail_mod_start >= after_prefix.len) return null;

    const tail_slice = after_prefix[tail_mod_start..];
    const dot_in_tail = std.mem.indexOfScalar(u8, tail_slice, '.');
    const mod_part_end: usize = if (dot_in_tail) |d_idx| tail_mod_start + d_idx else after_prefix.len;
    const mod_subpath = after_prefix[0..mod_part_end];
    if (mod_subpath.len == 0) return null;

    var mod_segs: [16][]const u8 = undefined;
    var mod_seg_count: usize = 0;
    var mod_it = std.mem.splitScalar(u8, mod_subpath, '/');
    while (mod_it.next()) |piece| {
        if (piece.len == 0 or std.mem.eql(u8, piece, ".") or std.mem.eql(u8, piece, "..")) return null;
        if (mod_seg_count >= mod_segs.len) return null;
        mod_segs[mod_seg_count] = piece;
        mod_seg_count += 1;
    }
    if (mod_seg_count == 0) return null;

    var sym_segs: [16][]const u8 = undefined;
    var sym_seg_count: usize = 0;
    if (dot_in_tail) |d_idx| {
        const sym_tail = tail_slice[d_idx + 1 ..];
        if (sym_tail.len == 0) return null;
        var sym_it = std.mem.splitScalar(u8, sym_tail, '.');
        while (sym_it.next()) |s_piece| {
            if (s_piece.len == 0 or sym_seg_count >= sym_segs.len) return null;
            sym_segs[sym_seg_count] = s_piece;
            sym_seg_count += 1;
        }
    }

    var target_fid: FileId = .none;
    var target_mod_scope: ScopeId = .none;
    const caller_fid = syntax_ctx.file_id;
    const caller_pkg = sym_table.getFilePackageId(caller_fid);

    switch (path_kind) {
        .relative_current, .relative_parent => {
            const caller_stem = sym_table.getFileModStem(caller_fid);
            var base_dir = symbol_resolver.computeSuperPrefix(caller_stem);
            if (path_kind == .relative_parent) {
                var hops = up_hops;
                while (hops > 0) : (hops -= 1) {
                    if (base_dir.len == 0) return null;
                    base_dir = symbol_resolver.computeSuperPrefix(base_dir);
                }
            }
            var stem_buf: [512]u8 = undefined;
            const wanted_stem = joinSlashPieces(&stem_buf, base_dir, mod_segs[0..mod_seg_count]) orelse return null;
            target_fid = findMountedPackageFileWithStem(syntax_ctx.compiler_db, sym_table, caller_pkg, wanted_stem, null);
        },
        .rooted => {
            const first_seg = mod_segs[0];
            if (std.mem.eql(u8, first_seg, "cx") or
                (std.mem.eql(u8, first_seg, "core") and sym_table.isCoreAllowedForFile(caller_fid)))
            {
                const is_core_req = std.mem.eql(u8, first_seg, "core");
                if (mod_seg_count == 1) {
                    if (syntax_ctx.compiler_db) |db| {
                        if (!is_core_req and !db.cx_stdlib_root_fid.isNone()) {
                            target_fid = db.cx_stdlib_root_fid;
                        } else if (interner.lookup(first_seg)) |root_id| {
                            target_fid = db.root_module_files.get(root_id.asInt()) orelse .none;
                        }
                    }
                    if (target_mod_scope.isNone()) {
                        target_mod_scope = if (!is_core_req and !sym_table.cx_prelude_scope.isNone())
                            sym_table.cx_prelude_scope
                        else
                            (sym_table.ensureCxRootScope(interner) catch .none);
                    }
                } else {
                    var stem_buf: [512]u8 = undefined;
                    const sub_stem = joinSlashPieces(&stem_buf, "", mod_segs[1..mod_seg_count]) orelse return null;
                    if (!is_core_req) {
                        target_fid = findMountedPackageFileWithStem(
                            syntax_ctx.compiler_db,
                            sym_table,
                            .std_core,
                            sub_stem,
                            false,
                        );
                        if (target_fid.isNone() and symbol_resolver.CX_KERNEL_OVERLAY_SEGMENTS.has(mod_segs[1])) {
                            target_fid = findMountedPackageFileWithStem(
                                syntax_ctx.compiler_db,
                                sym_table,
                                .std_core,
                                sub_stem,
                                true,
                            );
                        }
                    } else {
                        target_fid = findMountedPackageFileWithStem(
                            syntax_ctx.compiler_db,
                            sym_table,
                            .std_core,
                            sub_stem,
                            true,
                        );
                    }

                    // Fallback to built-in `SymbolTable.cx_root_scope` submodule hierarchy (`cx/fs.File`, `cx/meta.TypeInfo`):
                    if (target_fid.isNone() and !is_core_req) {
                        var cur_cx_scope = sym_table.ensureCxRootScope(interner) catch ScopeId.none;
                        for (mod_segs[1..mod_seg_count]) |sub_name| {
                            if (cur_cx_scope.isNone()) break;
                            const sub_id = interner.lookup(sub_name) orelse {
                                cur_cx_scope = .none;
                                break;
                            };
                            const mod_idx = sym_table.unwrapAliasSymbolIdx(
                                sym_table.lookupInScopeDirect(cur_cx_scope, sub_id, NamespaceMask.VALUE_ONLY),
                            );
                            if (mod_idx.isNone()) {
                                cur_cx_scope = .none;
                                break;
                            }
                            cur_cx_scope = sym_table.getSymbol(mod_idx).target_scope;
                        }
                        target_mod_scope = cur_cx_scope;
                    }
                }
            } else {
                const is_own_pkg = std.mem.eql(u8, first_seg, "pkg") or blk_own: {
                    if (syntax_ctx.compiler_db) |db| {
                        if (interner.lookup(first_seg)) |first_id| {
                            break :blk_own db.package_names.get(caller_pkg) == first_id;
                        }
                    }
                    break :blk_own false;
                };
                if (is_own_pkg) {
                    var stem_buf: [512]u8 = undefined;
                    const wanted_stem = if (mod_seg_count == 1)
                        ""
                    else
                        (joinSlashPieces(&stem_buf, "", mod_segs[1..mod_seg_count]) orelse return null);
                    target_fid = findMountedPackageFileWithStem(
                        syntax_ctx.compiler_db,
                        sym_table,
                        caller_pkg,
                        wanted_stem,
                        null,
                    );
                    if (target_fid.isNone() and mod_seg_count == 1) {
                        target_mod_scope = sym_table.lookupPackageRootScope(caller_pkg) orelse .none;
                    }
                } else if (syntax_ctx.compiler_db) |db| {
                    if (interner.lookup(first_seg)) |dep_id| {
                        if (db.package_dep_files.get(.{ .caller_pkg = caller_pkg, .alias_sym = dep_id })) |dep_root_fid| {
                            const dep_pkg = sym_table.getFilePackageId(dep_root_fid);
                            if (mod_seg_count == 1) {
                                target_fid = dep_root_fid;
                            } else {
                                var stem_buf: [512]u8 = undefined;
                                const dep_stem = joinSlashPieces(&stem_buf, "", mod_segs[1..mod_seg_count]) orelse
                                    return null;
                                target_fid = findMountedPackageFileWithStem(db, sym_table, dep_pkg, dep_stem, null);
                            }
                        } else if (!db.is_package_graph_mounted) {
                            if (db.root_module_files.get(dep_id.asInt())) |ws_root_fid| {
                                const ws_pkg = sym_table.getFilePackageId(ws_root_fid);
                                if (mod_seg_count == 1) {
                                    target_fid = ws_root_fid;
                                } else {
                                    var stem_buf: [512]u8 = undefined;
                                    const ws_stem = joinSlashPieces(&stem_buf, "", mod_segs[1..mod_seg_count]) orelse
                                        return null;
                                    target_fid = findMountedPackageFileWithStem(db, sym_table, ws_pkg, ws_stem, null);
                                }
                            }
                        }
                    }
                }
            }
        },
    }

    if (!target_fid.isNone()) {
        if (!caller_fid.isNone() and target_fid != caller_fid and !sym_table.canImportModule(caller_fid, target_fid)) {
            return null;
        }
        recordTouchedFile(sym_table.allocator, touched_files_out, caller_fid, target_fid);
        ensureExternalSignaturesWarm(syntax_ctx.compiler_db, caller_fid, target_fid);
        if (target_mod_scope.isNone()) {
            target_mod_scope = sym_table.file_module_scopes.get(target_fid.asInt()) orelse .none;
        }
    }

    if (target_fid.isNone() and target_mod_scope.isNone()) return null;

    if (sym_seg_count == 0) {
        return .{
            .kind = .module_file,
            .target_file_id = target_fid,
            .target_scope = target_mod_scope,
        };
    }

    // Resolve `sym_segs[0]` inside `target_mod_scope` or `target_fid`'s `@cfg`-inactive CST:
    var base_resolved: ?DocResolvedTarget = null;
    if (!target_mod_scope.isNone()) {
        if (interner.lookup(sym_segs[0])) |seg0_id| {
            const found_idx = sym_table.lookupInScopeDirect(target_mod_scope, seg0_id, NamespaceMask.ALL);
            if (!found_idx.isNone()) {
                if (!target_fid.isNone() and target_fid != caller_fid and
                    !sym_table.canAccessSymbolFromFile(caller_fid, found_idx))
                {
                    return null;
                }
                const unwrapped = sym_table.unwrapAliasSymbolIdx(found_idx);
                const sym = sym_table.getSymbol(unwrapped).*;
                recordTouchedFile(sym_table.allocator, touched_files_out, caller_fid, sym.decl_span.file_id);
                base_resolved = .{
                    .kind = .symbol,
                    .sym_idx = unwrapped,
                    .decl_span = sym.decl_span,
                    .target_file_id = sym.decl_span.file_id,
                    .target_scope = sym.target_scope,
                    .type_id = sym.type_id,
                    .cst_node = sym.cst_node,
                };
            }
        }
    }

    if (base_resolved == null and !target_fid.isNone()) {
        if (lookupFileSyntaxTriplet(syntax_ctx, target_fid)) |ext_view| {
            base_resolved = findMatchingCstDeclarationInSubtree(
                ext_view.source,
                target_fid,
                ext_view.token_buffer,
                ext_view.cst_arena,
                .none,
                true,
                sym_segs[0],
            );
        }
    }

    const base_ok = base_resolved orelse return null;
    if (sym_seg_count == 1) return base_ok;
    return stepDocLinkMemberSegments(
        sym_table,
        type_pool,
        interner,
        syntax_ctx,
        base_ok,
        sym_segs[1..sym_seg_count],
        touched_files_out,
    );
}

/// Joins an optional `prefix` and `pieces` with `'/'` into `out_buf`.
fn joinSlashPieces(out_buf: []u8, prefix: []const u8, pieces: []const []const u8) ?[]const u8 {
    var pos: usize = 0;
    if (prefix.len > 0) {
        if (prefix.len >= out_buf.len) return null;
        @memcpy(out_buf[0..prefix.len], prefix);
        pos = prefix.len;
    }
    for (pieces) |piece| {
        if (pos > 0) {
            if (pos + 1 >= out_buf.len) return null;
            out_buf[pos] = '/';
            pos += 1;
        }
        if (pos + piece.len > out_buf.len) return null;
        @memcpy(out_buf[pos .. pos + piece.len], piece);
        pos += piece.len;
    }
    return out_buf[0..pos];
}

/// Finds a mounted `FileId` in `db` belonging to `pkg_id` whose `DR-30` logical module stem equals `wanted_stem`.
fn findMountedPackageFileWithStem(
    compiler_db_opt: ?*const query_db.CompilerDb,
    sym_table: *const SymbolTable,
    pkg_id: symbol_resolver.PackageId,
    wanted_stem: []const u8,
    require_core_kernel_opt: ?bool,
) FileId {
    const db = compiler_db_opt orelse return .none;
    if (wanted_stem.len == 0) {
        if (db.package_root_files.get(pkg_id)) |root_fid| return root_fid;
    }
    var best_fid: FileId = .none;
    var key_it = db.source_inputs.keyIterator();
    while (key_it.next()) |raw_fid_ptr| {
        if (raw_fid_ptr.* >= query_db.VIRTUAL_C_IMPORT_FILE_ID_BASE) continue;
        const cand_fid = FileId.fromInt(raw_fid_ptr.*);
        if (sym_table.getFilePackageId(cand_fid) != pkg_id) continue;
        if (require_core_kernel_opt) |req_core| {
            if (sym_table.isCoreKernelFile(cand_fid) != req_core) continue;
        }
        if (std.mem.eql(u8, sym_table.getFileModStem(cand_fid), wanted_stem)) {
            if (best_fid.isNone() or cand_fid.asInt() < best_fid.asInt()) {
                best_fid = cand_fid;
            }
        }
    }
    return best_fid;
}

/// Suggests a `MachineApplicable` replacement (`JW >= 0.90`, margin `>= 0.04`) for an unresolved `[SymbolPath]`.
fn suggestDocLinkTypoReplacement(
    arena_alloc: std.mem.Allocator,
    sym_table: *SymbolTable,
    type_pool: *const InternPool,
    interner: *StringInterner,
    syntax_ctx: DocSyntaxContext,
    item_cst: CstNodeIndex,
    item_sym_idx: SymbolIndex,
    enclosing_container_cst: CstNodeIndex,
    enclosing_nominal_sym_idx: SymbolIndex,
    module_scope: ScopeId,
    link_target: []const u8,
    touched_files_out: ?*std.ArrayListUnmanaged(FileId),
) !?[]const u8 {
    // [1] Qualified `Prefix.LeafTypo` (including `cx/fs.LeafTypo` or `Arena.LeafTypo`):
    if (std.mem.lastIndexOfScalar(u8, link_target, '.')) |last_dot| {
        const prefix_slice = link_target[0..last_dot];
        const leaf_query = link_target[last_dot + 1 ..];
        if (prefix_slice.len == 0 or leaf_query.len < 2 or std.mem.startsWith(u8, prefix_slice, ".")) return null;

        const prefix_resolved = resolveDocLinkTargetWithContainerCst(
            sym_table,
            type_pool,
            interner,
            syntax_ctx,
            item_cst,
            item_sym_idx,
            enclosing_container_cst,
            enclosing_nominal_sym_idx,
            module_scope,
            prefix_slice,
            touched_files_out,
        ) orelse return null;

        var matcher = JwBestMatcher{
            .query = leaf_query,
            .threshold = JW_DOC_LINK_THRESHOLD,
        };

        var target_scope = prefix_resolved.target_scope;
        var target_cst = prefix_resolved.cst_node;
        var target_fid = prefix_resolved.target_file_id;
        if (!prefix_resolved.sym_idx.isNone() and prefix_resolved.sym_idx.asInt() < sym_table.countSymbols()) {
            const p_sym = sym_table.getSymbol(sym_table.unwrapAliasSymbolIdx(prefix_resolved.sym_idx)).*;
            if (target_scope.isNone()) target_scope = p_sym.target_scope;
            if (target_cst.isNone()) target_cst = p_sym.cst_node;
            if (target_fid.isNone()) target_fid = p_sym.decl_span.file_id;
        }
        if (prefix_resolved.kind == .builtin_primitive_or_group and !prefix_resolved.type_id.isError()) {
            target_scope = sym_table.getBuiltinTypeMemberScope(prefix_resolved.type_id);
        }

        if (!target_scope.isNone()) {
            for (sym_table.getScopeMembers(target_scope)) |mem_idx| {
                const mem_sym = sym_table.getSymbol(mem_idx);
                if (mem_sym.is_derived or mem_sym.sym_extra_flags.is_tuple_struct_ctor) continue;
                if (!target_fid.isNone() and target_fid != syntax_ctx.file_id and
                    !sym_table.canAccessSymbolFromFile(syntax_ctx.file_id, mem_idx))
                {
                    continue;
                }
                matcher.consider(mem_sym.name_text);
            }
        }
        if (!target_fid.isNone()) {
            if (lookupFileSyntaxTriplet(syntax_ctx, target_fid)) |ext_view| {
                collectCstMemberNamesIntoMatcher(
                    ext_view.source,
                    target_fid,
                    ext_view.token_buffer,
                    ext_view.cst_arena,
                    target_cst,
                    prefix_resolved.kind == .module_file,
                    &matcher,
                );
            }
        }

        const best_leaf = matcher.winner() orelse return null;
        return try std.fmt.allocPrint(arena_alloc, "{s}.{s}", .{ prefix_slice, best_leaf });
    }

    // [2] Unqualified `[SingleIdent]` typo search across all 4 tiers:
    if (std.mem.indexOfScalar(u8, link_target, '/') != null or link_target.len < 2) return null;
    var matcher = JwBestMatcher{
        .query = link_target,
        .threshold = JW_DOC_LINK_THRESHOLD,
    };

    // Tier 1: Generic parameters on item and enclosing container:
    if (!item_sym_idx.isNone()) {
        for (sym_table.getGenericParamSpecs(item_sym_idx)) |gp| matcher.consider(gp.name_text);
    }
    if (!enclosing_nominal_sym_idx.isNone()) {
        for (sym_table.getGenericParamSpecs(enclosing_nominal_sym_idx)) |gp| matcher.consider(gp.name_text);
    }

    // Tier 2: `Self` & active container members:
    const active_container_sym = if (!item_sym_idx.isNone() and item_sym_idx.asInt() < sym_table.countSymbols() and
        isContainerSymbolKind(sym_table.getSymbol(item_sym_idx).kind))
        item_sym_idx
    else
        enclosing_nominal_sym_idx;
    const active_container_cst = if (!item_cst.isNone() and isContainerCstKind(syntax_ctx.cst_arena.getNode(item_cst).kind))
        item_cst
    else
        enclosing_container_cst;

    if (!active_container_sym.isNone() or !active_container_cst.isNone()) {
        matcher.consider("Self");
    }
    if (!active_container_sym.isNone() and active_container_sym.asInt() < sym_table.countSymbols()) {
        const cont_scope = sym_table.getSymbol(active_container_sym).target_scope;
        if (!cont_scope.isNone()) {
            for (sym_table.getScopeMembers(cont_scope)) |mem_idx| {
                const mem_sym = sym_table.getSymbol(mem_idx);
                if (mem_sym.is_derived or mem_sym.sym_extra_flags.is_tuple_struct_ctor) continue;
                matcher.consider(mem_sym.name_text);
            }
        }
    }
    if (!active_container_cst.isNone()) {
        collectCstMemberNamesIntoMatcher(
            syntax_ctx.source,
            syntax_ctx.file_id,
            syntax_ctx.token_buffer,
            syntax_ctx.cst_arena,
            active_container_cst,
            false,
            &matcher,
        );
    }

    // Tier 3: Current module scope & `@cfg`-inactive CST top-level siblings:
    if (!module_scope.isNone()) {
        for (sym_table.getScopeMembers(module_scope)) |mem_idx| {
            const mem_sym = sym_table.getSymbol(mem_idx);
            if (mem_sym.flags.is_builtin and mem_sym.flags.is_attribute_schema) continue;
            if (mem_sym.extra_flags.is_test or mem_sym.extra_flags.is_bench) continue;
            matcher.consider(mem_sym.name_text);
        }
    }
    collectCstMemberNamesIntoMatcher(
        syntax_ctx.source,
        syntax_ctx.file_id,
        syntax_ctx.token_buffer,
        syntax_ctx.cst_arena,
        .none,
        true,
        &matcher,
    );

    // Tier 4: `cx` prelude & built-ins:
    if (!sym_table.cx_prelude_scope.isNone() and !sym_table.isCoreKernelFile(syntax_ctx.file_id)) {
        for (sym_table.getScopeMembers(sym_table.cx_prelude_scope)) |cx_idx| {
            const cx_sym = sym_table.getSymbol(cx_idx);
            if (cx_sym.visibility == .public and cx_sym.kind != .module_sym) {
                matcher.consider(cx_sym.name_text);
            }
        }
    }
    for (symbol_resolver.BUILTIN_TYPES_AND_GROUPS) |bt_entry| matcher.consider(bt_entry.name);
    for (symbol_resolver.BUILTIN_TRAIT_NAMES) |trait_name| matcher.consider(trait_name);
    matcher.consider("Option");
    matcher.consider("Result");

    const chosen = matcher.winner() orelse return null;
    return try arena_alloc.dupe(u8, chosen);
}

/// Feeds CST-declared member or top-level identifiers into `matcher` for `@cfg`-aware `W0421` suggestions.
fn collectCstMemberNamesIntoMatcher(
    source: []const u8,
    file_id: FileId,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    container_cst: CstNodeIndex,
    is_file_root: bool,
    matcher: *JwBestMatcher,
) void {
    const total_cst = cst_arena.countNodes();
    if (total_cst == 0) return;
    if (!is_file_root and (container_cst.isNone() or container_cst.asInt() >= total_cst)) return;

    const root_idx: usize = if (is_file_root) 0 else container_cst.asInt();
    const root_rec = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(root_idx)));
    const end_idx: usize = if (is_file_root)
        total_cst
    else
        @min(root_idx + @max(@as(usize, root_rec.subtree_size), 1), total_cst);

    const is_mod_scope = is_file_root or root_rec.kind == .mod_item;
    var cursor: usize = root_idx + 1;
    while (cursor < end_idx) {
        const sub_cst = CstNodeIndex.fromInt(@intCast(cursor));
        const sub_rec = cst_arena.getNode(sub_cst);
        const step_size: usize = @max(@as(usize, sub_rec.subtree_size), 1);

        if (is_mod_scope and sub_rec.kind == .extern_block_item) {
            cursor += 1;
            continue;
        }
        const is_decl = if (is_mod_scope)
            switch (sub_rec.kind) {
                .mod_item,
                .fn_item,
                .struct_item,
                .enum_item,
                .union_item,
                .bit_field_item,
                .trait_item,
                .type_alias_item,
                .const_item,
                .extern_static_item,
                => true,
                else => false,
            }
        else switch (sub_rec.kind) {
            .struct_field,
            .bit_field_member,
            .enum_variant,
            .trait_member,
            .impl_member,
            .fn_item,
            .const_item,
            .type_alias_item,
            => true,
            else => false,
        };
        if (is_decl) {
            if (extractCstItemDeclaredIdent(source, file_id, token_buffer, cst_arena, sub_cst)) |decl_id| {
                matcher.consider(decl_id.name);
            }
            cursor += step_size;
            continue;
        }
        if (is_mod_scope and (sub_rec.kind == .impl_item or sub_rec.kind == .test_item or
            sub_rec.kind == .bench_item or sub_rec.kind == .subscript_item or
            sub_rec.kind == .compile_assert_item))
        {
            cursor += step_size;
            continue;
        }
        cursor += 1;
    }
}

/// Returns `true` when `kind` is a nominal type or trait symbol owning a member scope.
inline fn isContainerSymbolKind(kind: SymbolKind) bool {
    return switch (kind) {
        .struct_sym, .enum_sym, .union_sym, .bit_field_sym, .trait_sym => true,
        else => false,
    };
}

/// Returns `true` when `kind` is a nominal type, trait, or `impl` CST container node.
inline fn isContainerCstKind(kind: CstNodeKind) bool {
    return switch (kind) {
        .struct_item, .enum_item, .union_item, .bit_field_item, .trait_item, .impl_item => true,
        else => false,
    };
}

// --------------- Standalone `W0419` Permutation ---------------

/// Builds a standalone `W0419` `SuggestedFix` permuting `!` entries into `(outer_ord, inner_ord)` declaration
/// order while folding active unsuppressed `W0214`, `W0418`, and `W0421` edits on those `!` entries.
fn buildStandaloneW0419PermutationFix(
    arena_alloc: std.mem.Allocator,
    interner: *StringInterner,
    file_id: FileId,
    source: []const u8,
    block_lines: []const doc_ast.DocLineSpan,
    err_entry_indices: []const u16,
    err_entries: []const doc_ast.DocEntry,
    order_keys: []const u32,
    entry_overlays: []const doc_ast.EntryPatchOverlay,
    link_overlays: []const doc_ast.LinkPatchOverlay,
) ![]const SuggestedFix {
    const count = err_entry_indices.len;
    if (count < 2 or block_lines.len == 0) return &.{};

    // Inclusive-start, exclusive-end raw byte span of a physical `! Variant:` entry slice:
    const RawRange = struct {
        /// Raw line-start byte offset in `source`.
        start_byte: u32,
        /// Raw line-end byte offset (before `\r`/`\n`) in `source`.
        end_byte: u32,
    };
    var slot_ranges = try arena_alloc.alloc(RawRange, count);
    for (err_entries, 0..) |entry_val, idx| {
        const first_rel: usize = @min(@as(usize, entry_val.first_line_rel), block_lines.len - 1);
        const last_rel: usize = @min(
            first_rel + @max(@as(usize, entry_val.entry_line_count), 1) - 1,
            block_lines.len - 1,
        );
        const first_line = block_lines[first_rel];
        var line_start: usize = @min(@as(usize, first_line.raw_start_byte), source.len);
        while (line_start > 0 and source[line_start - 1] != '\n') : (line_start -= 1) {}

        const last_line = block_lines[last_rel];
        var line_end: usize = @min(@as(usize, last_line.raw_start_byte), source.len);
        while (line_end < source.len and source[line_end] != '\n' and source[line_end] != '\r') : (line_end += 1) {}

        slot_ranges[idx] = .{
            .start_byte = @intCast(line_start),
            .end_byte = @intCast(line_end),
        };
    }

    var sorted_perm = try arena_alloc.alloc(usize, count);
    for (0..count) |i| sorted_perm[i] = i;
    // Stable comparator context ordering `! Variant:` indices by semantic `order_keys`:
    const SortCtx = struct {
        /// Per-entry semantic `(outer_ord << 16) | inner_ord` keys.
        keys: []const u32,
        /// Returns `true` when `lhs_i` precedes `rhs_i` in canonical error-enum declaration order.
        fn lessThan(ctx: @This(), lhs_i: usize, rhs_i: usize) bool {
            if (ctx.keys[lhs_i] != ctx.keys[rhs_i]) return ctx.keys[lhs_i] < ctx.keys[rhs_i];
            return lhs_i < rhs_i;
        }
    };
    std.mem.sort(usize, sorted_perm, SortCtx{ .keys = order_keys }, SortCtx.lessThan);

    var rendered_entries = try arena_alloc.alloc([]const u8, count);
    for (0..count) |i| {
        const rel_idx = err_entry_indices[i];
        const entry_val = err_entries[i];
        const orig_range = slot_ranges[i];
        var overlay_opt: ?doc_ast.EntryPatchOverlay = null;
        for (entry_overlays) |ov| {
            if (ov.entry_rel_idx == rel_idx) {
                overlay_opt = ov;
                break;
            }
        }
        rendered_entries[i] = try renderPatchedRawErrorEntrySlice(
            arena_alloc,
            source,
            orig_range.start_byte,
            orig_range.end_byte,
            entry_val,
            overlay_opt,
            link_overlays,
        );
    }

    var edits: std.ArrayListUnmanaged(TextEdit) = .empty;
    for (0..count) |slot_i| {
        const src_i = sorted_perm[slot_i];
        const dst_range = slot_ranges[slot_i];
        const orig_slice = source[dst_range.start_byte..dst_range.end_byte];
        const replacement_text = rendered_entries[src_i];
        if (!std.mem.eql(u8, orig_slice, replacement_text)) {
            try edits.append(arena_alloc, .{
                .file_id = file_id,
                .start_byte = dst_range.start_byte,
                .end_byte = dst_range.end_byte,
                .replacement_id = try interner.intern(replacement_text),
            });
        }
    }
    if (edits.items.len == 0) return &.{};

    const fixes = try arena_alloc.alloc(SuggestedFix, 1);
    fixes[0] = .{
        .message = "sort `! Variant:` entries to match error enum declaration order",
        .applicability = .machine_applicable,
        .priority = .lint_idiom,
        .edits = edits.items,
    };
    return fixes;
}

/// Applies `override_name` (`W0214`/`W0418`) and `LinkPatchOverlay`s (`W0421`) to a raw `! Variant:` entry slice.
fn renderPatchedRawErrorEntrySlice(
    allocator: std.mem.Allocator,
    source: []const u8,
    raw_start: u32,
    raw_end: u32,
    entry: doc_ast.DocEntry,
    overlay_opt: ?doc_ast.EntryPatchOverlay,
    link_overlays: []const doc_ast.LinkPatchOverlay,
) ![]const u8 {
    var out_buf: std.ArrayListUnmanaged(u8) = .empty;
    var cursor: u32 = raw_start;

    if (overlay_opt) |ov| {
        if (ov.override_name) |new_name| {
            if (entry.name_byte_len > 0 and entry.name_start_byte >= raw_start and
                entry.name_start_byte + entry.name_byte_len <= raw_end)
            {
                try appendSliceApplyingLinkOverlays(
                    allocator,
                    &out_buf,
                    source,
                    cursor,
                    entry.name_start_byte,
                    link_overlays,
                );
                try out_buf.appendSlice(allocator, new_name);
                cursor = entry.name_start_byte + entry.name_byte_len;
            }
        }
    }
    try appendSliceApplyingLinkOverlays(allocator, &out_buf, source, cursor, raw_end, link_overlays);
    return out_buf.items;
}

/// Appends `source[start_b .. end_b)` into `out_buf`, substituting any contained `LinkPatchOverlay`s.
fn appendSliceApplyingLinkOverlays(
    allocator: std.mem.Allocator,
    out_buf: *std.ArrayListUnmanaged(u8),
    source: []const u8,
    start_b: u32,
    end_b: u32,
    link_overlays: []const doc_ast.LinkPatchOverlay,
) !void {
    const clamped_end: u32 = @intCast(@min(@as(usize, end_b), source.len));
    var cursor: u32 = @min(start_b, clamped_end);
    while (cursor < clamped_end) {
        var earliest_opt: ?doc_ast.LinkPatchOverlay = null;
        for (link_overlays) |ov| {
            if (ov.start_byte >= cursor and ov.end_byte <= clamped_end and ov.start_byte <= ov.end_byte) {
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
            cursor = @max(ov.end_byte, cursor + 1);
        } else {
            try out_buf.appendSlice(allocator, source[cursor..clamped_end]);
            break;
        }
    }
}

/// Inserts or merges an `EntryPatchOverlay` for `entry_rel_idx` inside `overlays`.
fn upsertEntryOverlay(
    allocator: std.mem.Allocator,
    overlays: *std.ArrayListUnmanaged(doc_ast.EntryPatchOverlay),
    patch: doc_ast.EntryPatchOverlay,
) !void {
    for (overlays.items) |*existing| {
        if (existing.entry_rel_idx == patch.entry_rel_idx) {
            if (patch.override_name) |ov_name| existing.override_name = ov_name;
            if (patch.strip_pasted_type) existing.strip_pasted_type = true;
            if (patch.body_trim_start_byte > existing.body_trim_start_byte) {
                existing.body_trim_start_byte = patch.body_trim_start_byte;
            }
            if (patch.error_variant_order_key) |ord_k| existing.error_variant_order_key = ord_k;
            return;
        }
    }
    try overlays.append(allocator, patch);
}

/// Allocates a 1-element `LabeledSpan` slice in `arena_alloc`.
fn makeSinglePrimaryLabel(
    arena_alloc: std.mem.Allocator,
    span: Span,
    label_text: []const u8,
) ![]const LabeledSpan {
    const arr = try arena_alloc.alloc(LabeledSpan, 1);
    arr[0] = .{
        .span = span,
        .label = label_text,
        .style = .primary,
    };
    return arr;
}

/// Allocates a 1-edit `MachineApplicable` `SuggestedFix` slice in `arena_alloc`.
fn makeSingleEditFix(
    arena_alloc: std.mem.Allocator,
    interner: *StringInterner,
    file_id: FileId,
    start_byte: u32,
    end_byte: u32,
    replacement_text: []const u8,
    fix_message: []const u8,
) ![]const SuggestedFix {
    const edits = try arena_alloc.alloc(TextEdit, 1);
    edits[0] = .{
        .file_id = file_id,
        .start_byte = start_byte,
        .end_byte = end_byte,
        .replacement_id = try interner.intern(replacement_text),
    };
    const fixes = try arena_alloc.alloc(SuggestedFix, 1);
    fixes[0] = .{
        .message = fix_message,
        .applicability = .machine_applicable,
        .priority = .lint_idiom,
        .edits = edits,
    };
    return fixes;
}

/// Returns `true` if `entry` has non-whitespace body content across its lines in `block_lines`.
fn docEntryHasNonEmptyBody(
    source: []const u8,
    block_lines: []const doc_ast.DocLineSpan,
    entry: doc_ast.DocEntry,
) bool {
    const start_rel: usize = @min(@as(usize, entry.first_line_rel), block_lines.len);
    const end_rel: usize = @min(start_rel + @as(usize, entry.entry_line_count), block_lines.len);
    if (start_rel >= end_rel) return false;

    for (block_lines[start_rel..end_rel], 0..) |line_item, rel_i| {
        const start_b: usize = if (rel_i == 0)
            @min(@max(@as(usize, entry.header_end_byte), @as(usize, line_item.contentStartByte())), source.len)
        else
            @min(@as(usize, line_item.contentStartByte()), source.len);
        const end_b: usize = @min(@max(@as(usize, line_item.contentEndByte()), start_b), source.len);
        if (std.mem.trim(u8, source[start_b..end_b], " \t\r\n").len > 0) return true;
    }
    return false;
}

/// Checks all intra-doc `[SymbolPath]` links inside `block`, appending `W0421` records and `LinkPatchOverlay`s.
fn checkBlockDocLinks(
    arena_alloc: std.mem.Allocator,
    scratch_alloc: std.mem.Allocator,
    sym_table: *SymbolTable,
    type_pool: *const InternPool,
    interner: *StringInterner,
    syntax_ctx: DocSyntaxContext,
    parsed_doc_ast: *const doc_ast.DocAst,
    block: doc_ast.DocBlock,
    item_cst: CstNodeIndex,
    item_sym_idx: SymbolIndex,
    enclosing_container_cst: CstNodeIndex,
    enclosing_nominal_sym_idx: SymbolIndex,
    module_scope: ScopeId,
    sup_table_opt: ?*const lint_filter.SuppressionTable,
    eff_rules: lint_filter.EffectiveFileRules,
    err_byte_ranges: []const [2]u32,
    pending_diags: *std.ArrayListUnmanaged(PendingBlockDiag),
    active_link_overlays: *std.ArrayListUnmanaged(doc_ast.LinkPatchOverlay),
    touched_files_out: *std.ArrayListUnmanaged(FileId),
    inactive_cst_files_out: *std.ArrayListUnmanaged(FileId),
) !void {
    const start_l: usize = @min(@as(usize, block.first_link), parsed_doc_ast.links.items.len);
    const end_l: usize = @min(start_l + @as(usize, block.link_count), parsed_doc_ast.links.items.len);

    for (parsed_doc_ast.links.items[start_l..end_l]) |link_item| {
        const target_text = link_item.targetSlice(syntax_ctx.source);
        if (target_text.len == 0) continue;

        if (resolveDocLinkTargetWithContainerCst(
            sym_table,
            type_pool,
            interner,
            syntax_ctx,
            item_cst,
            item_sym_idx,
            enclosing_container_cst,
            enclosing_nominal_sym_idx,
            module_scope,
            target_text,
            touched_files_out,
        )) |resolved| {
            if (resolved.kind == .inactive_cfg_cst and !resolved.target_file_id.isNone()) {
                recordTouchedFile(
                    scratch_alloc,
                    touched_files_out,
                    syntax_ctx.file_id,
                    resolved.target_file_id,
                );
                recordTouchedFile(
                    scratch_alloc,
                    inactive_cst_files_out,
                    syntax_ctx.file_id,
                    resolved.target_file_id,
                );
            }
            continue;
        }

        const target_end = link_item.target_start_byte + @as(u32, link_item.target_byte_len);
        const link_span = Span.init(syntax_ctx.file_id, link_item.target_start_byte, target_end);

        const sug_opt = try suggestDocLinkTypoReplacement(
            arena_alloc,
            sym_table,
            type_pool,
            interner,
            syntax_ctx,
            item_cst,
            item_sym_idx,
            enclosing_container_cst,
            enclosing_nominal_sym_idx,
            module_scope,
            target_text,
            touched_files_out,
        );

        var fixes: []const SuggestedFix = &.{};
        var can_fold_w0215 = false;
        var can_fold_w0419 = false;

        if (sug_opt) |replacement_path| {
            const fix_msg = try std.fmt.allocPrint(arena_alloc, "replace broken doc link with `{s}`", .{replacement_path});
            fixes = try makeSingleEditFix(
                arena_alloc,
                interner,
                syntax_ctx.file_id,
                link_item.target_start_byte,
                target_end,
                replacement_path,
                fix_msg,
            );
            if (isRuleActiveAndUnsuppressed(sup_table_opt, eff_rules, .broken_doc_link, link_span.start_byte)) {
                can_fold_w0215 = !block.flags.is_module_doc;
                for (err_byte_ranges) |eb_range| {
                    if (link_item.target_start_byte >= eb_range[0] and target_end <= eb_range[1]) {
                        can_fold_w0419 = true;
                        break;
                    }
                }
                try active_link_overlays.append(scratch_alloc, .{
                    .start_byte = link_item.target_start_byte,
                    .end_byte = target_end,
                    .replacement = replacement_path,
                });
            }
        }

        const primary_lbl = if (sug_opt) |rep|
            try std.fmt.allocPrint(arena_alloc, "unresolved intra-doc link `{s}`; did you mean `{s}`?", .{ target_text, rep })
        else
            try std.fmt.allocPrint(arena_alloc, "cannot resolve `{s}` in scope", .{target_text});

        try pending_diags.append(scratch_alloc, .{
            .code = .w0421_broken_doc_link,
            .rule_id = .broken_doc_link,
            .primary_span = link_span,
            .message = try std.fmt.allocPrint(
                arena_alloc,
                "unresolved intra-doc symbol link `[{s}]` (`broken-doc-link`)",
                .{target_text},
            ),
            .labels = try makeSinglePrimaryLabel(arena_alloc, link_span, primary_lbl),
            .suggestions = fixes,
            .foldable_into_w0215 = can_fold_w0215,
            .foldable_into_w0419 = can_fold_w0419,
        });
    }
}

/// CST fallback checking whether parameter `wanted_param_name` on `item_cst` carries `@caller_location()` or `...`.
pub fn isCstParamCallerLocationOrVariadic(
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    item_cst: CstNodeIndex,
    wanted_param_name: []const u8,
) bool {
    if (item_cst.isNone() or item_cst.asInt() >= cst_arena.countNodes() or wanted_param_name.len == 0) return false;
    const start_idx: usize = item_cst.asInt();
    const root_node = cst_arena.getNode(item_cst);
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, root_node.subtree_size), 1),
        cst_arena.countNodes(),
    );
    const tok_count = token_buffer.countTokens();

    var cursor: usize = start_idx + 1;
    while (cursor < end_idx) {
        const sub_node = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
        const step_size: usize = @max(@as(usize, sub_node.subtree_size), 1);
        if (sub_node.kind == .block or sub_node.kind == .fn_expr_body) break;
        if (sub_node.kind == .param_list) {
            const list_end = @min(cursor + step_size, end_idx);
            var param_cur = cursor + 1;
            while (param_cur < list_end) {
                const param_node = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(param_cur)));
                const param_step: usize = @max(@as(usize, param_node.subtree_size), 1);
                if (param_node.kind == .fn_param or param_node.kind == .variadic_param) {
                    const param_end = @min(param_cur + param_step, list_end);
                    var matched_name = false;
                    var has_seen_colon = false;
                    var is_variadic = param_node.kind == .variadic_param;
                    var has_caller_loc = false;
                    var prev_was_at = false;

                    var leaf_i = param_cur + 1;
                    while (leaf_i < param_end) : (leaf_i += 1) {
                        const leaf = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(leaf_i)));
                        if (leaf.subtree_size > 1 or leaf.flags.is_missing_or_injected or
                            leaf.token.isNone() or leaf.token.asInt() >= tok_count)
                        {
                            continue;
                        }
                        const tok_rec = token_buffer.getToken(leaf.token);
                        if (tok_rec.flags.is_synthesized) continue;
                        if (tok_rec.kind == .dotdotdot) is_variadic = true;
                        if (!has_seen_colon) {
                            if (tok_rec.kind == .colon) {
                                has_seen_colon = true;
                            } else if (symbol_resolver.isIdentifierToken(tok_rec.kind) and !prev_was_at) {
                                const lex = symbol_resolver.extractTokenSlice(source, token_buffer, leaf.token);
                                if (std.mem.eql(u8, lex, wanted_param_name)) matched_name = true;
                            }
                        } else if (prev_was_at and symbol_resolver.isIdentifierToken(tok_rec.kind)) {
                            const attr_lex = symbol_resolver.extractTokenSlice(source, token_buffer, leaf.token);
                            if (std.mem.eql(u8, attr_lex, "caller_location")) has_caller_loc = true;
                        }
                        prev_was_at = tok_rec.kind == .at;
                    }
                    if (matched_name) return is_variadic or has_caller_loc;
                    param_cur = param_end;
                    continue;
                }
                param_cur += 1;
            }
            break;
        }
        cursor += 1;
    }
    return false;
}

// ------------------------------------- PUBLIC API --------------------------------------

/// Computes the Jaro–Winkler similarity (`0.0 .. 1.0`, `p = 0.1`, max prefix `4`) between `lhs` and `rhs`.
pub fn jaroWinklerSimilarity(lhs: []const u8, rhs: []const u8) f64 {
    if (std.mem.eql(u8, lhs, rhs)) return 1.0;
    if (lhs.len == 0 or rhs.len == 0) return 0.0;
    if (lhs.len > MAX_JW_IDENT_BYTES or rhs.len > MAX_JW_IDENT_BYTES) return 0.0;

    const max_len = @max(lhs.len, rhs.len);
    const match_window: usize = if (max_len >= 2) (max_len / 2) - 1 else 0;

    var lhs_matched: [MAX_JW_IDENT_BYTES]bool = @splat(false);
    var rhs_matched: [MAX_JW_IDENT_BYTES]bool = @splat(false);

    var match_count: usize = 0;
    for (lhs, 0..) |lhs_byte, i| {
        const win_start: usize = i -| match_window;
        const win_end: usize = @min(i + match_window + 1, rhs.len);
        if (win_start >= win_end) continue;
        var j: usize = win_start;
        while (j < win_end) : (j += 1) {
            if (!rhs_matched[j] and lhs_byte == rhs[j]) {
                lhs_matched[i] = true;
                rhs_matched[j] = true;
                match_count += 1;
                break;
            }
        }
    }
    if (match_count == 0) return 0.0;

    var half_transpositions: usize = 0;
    var rhs_cursor: usize = 0;
    for (lhs, 0..) |lhs_byte, i| {
        if (!lhs_matched[i]) continue;
        while (rhs_cursor < rhs.len and !rhs_matched[rhs_cursor]) : (rhs_cursor += 1) {}
        if (rhs_cursor < rhs.len) {
            if (lhs_byte != rhs[rhs_cursor]) half_transpositions += 1;
            rhs_cursor += 1;
        }
    }

    const matches_f: f64 = @floatFromInt(match_count);
    const lhs_len_f: f64 = @floatFromInt(lhs.len);
    const rhs_len_f: f64 = @floatFromInt(rhs.len);
    const transpositions_f: f64 = @floatFromInt(half_transpositions / 2);

    const jaro = ((matches_f / lhs_len_f) +
        (matches_f / rhs_len_f) +
        ((matches_f - transpositions_f) / matches_f)) / 3.0;

    var shared_prefix: usize = 0;
    const prefix_cap = @min(@as(usize, 4), @min(lhs.len, rhs.len));
    while (shared_prefix < prefix_cap and lhs[shared_prefix] == rhs[shared_prefix]) : (shared_prefix += 1) {}

    return jaro + (@as(f64, @floatFromInt(shared_prefix)) * JARO_WINKLER_PREFIX_SCALE * (1.0 - jaro));
}

/// Inductively collects direct and `@from` / `@derive(From)` error enum variants (`<= 16` hops) for `: T!E`.
pub fn collectErrorEnumVariants(
    allocator: std.mem.Allocator,
    sym_table: *const SymbolTable,
    type_pool: *const InternPool,
    syntax_ctx: DocSyntaxContext,
    err_type_id: TypeId,
    touched_files_out: ?*std.ArrayListUnmanaged(FileId),
) !CollectedErrorVariants {
    var collected = CollectedErrorVariants{};
    errdefer collected.deinit(allocator);

    var visited_enums: std.ArrayListUnmanaged(SymbolIndex) = .empty;
    defer visited_enums.deinit(allocator);

    var root_inner_counter: u16 = 0;
    try collectErrorVariantsRecursive(
        allocator,
        sym_table,
        type_pool,
        syntax_ctx,
        err_type_id,
        "",
        null,
        &root_inner_counter,
        0,
        &visited_enums,
        touched_files_out,
        &collected,
    );

    // Mark unqualified name collisions across direct and wrapped sub-error enums in O(V):
    const items = collected.entries.items;
    if (items.len > 0) {
        var variant_freq: std.StringHashMapUnmanaged(u32) = .empty;
        defer variant_freq.deinit(allocator);
        try variant_freq.ensureTotalCapacity(allocator, @intCast(items.len));
        for (items) |entry_item| {
            const gop = try variant_freq.getOrPut(allocator, entry_item.variant_name);
            if (gop.found_existing) {
                gop.value_ptr.* +|= 1;
            } else {
                gop.value_ptr.* = 1;
            }
        }
        for (items) |*entry_ptr| {
            entry_ptr.is_unambiguous_unqualified = entry_ptr.is_direct or
                (variant_freq.get(entry_ptr.variant_name) orelse 0) <= 1;
        }
    }
    return collected;
}

/// Matches a direct, qualified `@from` (`Wrapper.SubVariant`), or unambiguous unqualified `@from` error path
/// against `collected` without stripping any leading `outer_enum_name` prefix.
fn resolveDocErrorVariantPathDirect(
    collected: *const CollectedErrorVariants,
    variant_path: []const u8,
) ?ResolvedErrorVariant {
    if (variant_path.len == 0) return null;

    if (std.mem.lastIndexOfScalar(u8, variant_path, '.')) |last_dot| {
        const prefix_part = variant_path[0..last_dot];
        const leaf_part = variant_path[last_dot + 1 ..];
        if (prefix_part.len == 0 or leaf_part.len == 0) return null;

        for (collected.entries.items, 0..) |entry_item, idx| {
            if (!entry_item.is_direct and
                std.mem.eql(u8, entry_item.outer_name, prefix_part) and
                std.mem.eql(u8, entry_item.variant_name, leaf_part))
            {
                return .{
                    .entry_index = idx,
                    .sym_idx = entry_item.sym_idx,
                    .decl_span = entry_item.decl_span,
                    .order_key = entry_item.orderKey(),
                    .canonical_name = variant_path,
                    .is_redundant_outer_prefix = false,
                };
            }
        }
        return null;
    }

    for (collected.entries.items, 0..) |entry_item, idx| {
        if (entry_item.is_direct and std.mem.eql(u8, entry_item.variant_name, variant_path)) {
            return .{
                .entry_index = idx,
                .sym_idx = entry_item.sym_idx,
                .decl_span = entry_item.decl_span,
                .order_key = entry_item.orderKey(),
                .canonical_name = entry_item.variant_name,
                .is_redundant_outer_prefix = false,
            };
        }
    }
    for (collected.entries.items, 0..) |entry_item, idx| {
        if (!entry_item.is_direct and
            entry_item.is_unambiguous_unqualified and
            std.mem.eql(u8, entry_item.variant_name, variant_path))
        {
            return .{
                .entry_index = idx,
                .sym_idx = entry_item.sym_idx,
                .decl_span = entry_item.decl_span,
                .order_key = entry_item.orderKey(),
                .canonical_name = variant_path,
                .is_redundant_outer_prefix = false,
            };
        }
    }
    return null;
}

/// Resolves `! Variant:` or `! Outer.Inner:` against `collected` (detecting redundant `OuterEnum.` prefixes
/// on both direct variants and transitive `@from` chains like `! CliError.Io.PermissionDenied:` for `W0214`).
pub fn resolveDocErrorVariantPath(
    collected: *const CollectedErrorVariants,
    variant_path: []const u8,
) ?ResolvedErrorVariant {
    if (variant_path.len == 0) return null;

    if (resolveDocErrorVariantPathDirect(collected, variant_path)) |direct_hit| {
        return direct_hit;
    }

    if (collected.outer_enum_name.len > 0 and
        !collected.has_literal_self_named_variant and
        variant_path.len > collected.outer_enum_name.len + 1 and
        std.mem.startsWith(u8, variant_path, collected.outer_enum_name) and
        variant_path[collected.outer_enum_name.len] == '.')
    {
        const remainder = variant_path[collected.outer_enum_name.len + 1 ..];
        if (resolveDocErrorVariantPathDirect(collected, remainder)) |stripped_hit| {
            return .{
                .entry_index = stripped_hit.entry_index,
                .sym_idx = stripped_hit.sym_idx,
                .decl_span = stripped_hit.decl_span,
                .order_key = stripped_hit.order_key,
                .canonical_name = remainder,
                .is_redundant_outer_prefix = true,
            };
        }
    }
    return null;
}

/// Resolves an intra-doc `[SymbolPath]` across the 4-tier priority hierarchy (`TypeParams` -> `Self`/Container ->
/// Module/`use`/`@cfg`-inactive CST -> `cx` Prelude & Primitives), accepting an explicit `enclosing_container_cst`
/// for primitive `impl`, multi-target `impl T1 | T2`, and `@cfg`-inactive containers.
pub fn resolveDocLinkTargetWithContainerCst(
    sym_table: *SymbolTable,
    type_pool: *const InternPool,
    interner: *StringInterner,
    syntax_ctx: DocSyntaxContext,
    item_cst: CstNodeIndex,
    item_sym_idx: SymbolIndex,
    enclosing_container_cst: CstNodeIndex,
    enclosing_nominal_sym_idx: SymbolIndex,
    module_scope: ScopeId,
    link_target: []const u8,
    touched_files_out: ?*std.ArrayListUnmanaged(FileId),
) ?DocResolvedTarget {
    if (link_target.len == 0) return null;

    // Slash module path (`[cx/fs.File]`, `[./fs.File]`, `[../ir.MirBody]`, `[cx/fs]`):
    if (std.mem.indexOfScalar(u8, link_target, '/') != null) {
        return resolveSlashModuleDocLink(
            sym_table,
            type_pool,
            interner,
            syntax_ctx,
            link_target,
            touched_files_out,
        );
    }

    // Split `Seg0[.Seg1…]`:
    var segs: [16][]const u8 = undefined;
    var seg_count: usize = 0;
    var seg_it = std.mem.splitScalar(u8, link_target, '.');
    while (seg_it.next()) |piece| {
        if (piece.len == 0 or seg_count >= segs.len) return null;
        segs[seg_count] = piece;
        seg_count += 1;
    }
    if (seg_count == 0) return null;
    const seg0 = segs[0];
    const rem_segs = segs[1..seg_count];

    // Tier 1: Generic `TypeParams` on the item itself or its enclosing container (`[T]`, `[N]`):
    if (seg_count == 1) {
        if (!item_sym_idx.isNone() and item_sym_idx.asInt() < sym_table.countSymbols()) {
            for (sym_table.getGenericParamSpecs(item_sym_idx)) |gp| {
                if (std.mem.eql(u8, gp.name_text, seg0)) {
                    const tp_span = findGenericParamInItemCst(
                        syntax_ctx.source,
                        syntax_ctx.file_id,
                        syntax_ctx.token_buffer,
                        syntax_ctx.cst_arena,
                        item_cst,
                        seg0,
                    ) orelse sym_table.getSymbol(item_sym_idx).decl_span;
                    return .{
                        .kind = .type_param,
                        .decl_span = tp_span,
                        .target_file_id = syntax_ctx.file_id,
                    };
                }
            }
        }
        if (findGenericParamInItemCst(
            syntax_ctx.source,
            syntax_ctx.file_id,
            syntax_ctx.token_buffer,
            syntax_ctx.cst_arena,
            item_cst,
            seg0,
        )) |tp_span| {
            return .{
                .kind = .type_param,
                .decl_span = tp_span,
                .target_file_id = syntax_ctx.file_id,
            };
        }
        if (!enclosing_nominal_sym_idx.isNone() and enclosing_nominal_sym_idx.asInt() < sym_table.countSymbols()) {
            for (sym_table.getGenericParamSpecs(enclosing_nominal_sym_idx)) |gp| {
                if (std.mem.eql(u8, gp.name_text, seg0)) {
                    const tp_span = findGenericParamInItemCst(
                        syntax_ctx.source,
                        syntax_ctx.file_id,
                        syntax_ctx.token_buffer,
                        syntax_ctx.cst_arena,
                        enclosing_container_cst,
                        seg0,
                    ) orelse sym_table.getSymbol(enclosing_nominal_sym_idx).decl_span;
                    return .{
                        .kind = .type_param,
                        .decl_span = tp_span,
                        .target_file_id = syntax_ctx.file_id,
                    };
                }
            }
        }
        if (findGenericParamInItemCst(
            syntax_ctx.source,
            syntax_ctx.file_id,
            syntax_ctx.token_buffer,
            syntax_ctx.cst_arena,
            enclosing_container_cst,
            seg0,
        )) |tp_span| {
            return .{
                .kind = .type_param,
                .decl_span = tp_span,
                .target_file_id = syntax_ctx.file_id,
            };
        }
    }

    // Tier 2: `Self` & Enclosing Container Members (`[Self]`, `[Self.alloc]`, `[field_name]`, `[VariantName]`):
    const item_is_container = !item_sym_idx.isNone() and item_sym_idx.asInt() < sym_table.countSymbols() and
        isContainerSymbolKind(sym_table.getSymbol(item_sym_idx).kind);
    const item_cst_is_container = !item_cst.isNone() and item_cst.asInt() < syntax_ctx.cst_arena.countNodes() and
        isContainerCstKind(syntax_ctx.cst_arena.getNode(item_cst).kind);

    const active_container_sym: SymbolIndex = if (item_is_container) item_sym_idx else enclosing_nominal_sym_idx;
    const active_container_cst: CstNodeIndex = if (item_cst_is_container) item_cst else enclosing_container_cst;

    if (std.mem.eql(u8, seg0, "Self")) {
        if (!active_container_sym.isNone() and active_container_sym.asInt() < sym_table.countSymbols()) {
            const cont_sym = sym_table.getSymbol(active_container_sym).*;
            recordTouchedFile(sym_table.allocator, touched_files_out, syntax_ctx.file_id, cont_sym.decl_span.file_id);
            const self_base = DocResolvedTarget{
                .kind = .self_type,
                .sym_idx = active_container_sym,
                .decl_span = cont_sym.decl_span,
                .target_file_id = cont_sym.decl_span.file_id,
                .target_scope = cont_sym.target_scope,
                .type_id = cont_sym.type_id,
                .cst_node = cont_sym.cst_node,
            };
            if (rem_segs.len == 0) return self_base;
            if (stepDocLinkMemberSegments(
                sym_table,
                type_pool,
                interner,
                syntax_ctx,
                self_base,
                rem_segs,
                touched_files_out,
            )) |resolved_self_mem| {
                return resolved_self_mem;
            }
        } else if (!active_container_cst.isNone() and
            active_container_cst.asInt() < syntax_ctx.cst_arena.countNodes())
        {
            const cont_rec = syntax_ctx.cst_arena.getNode(active_container_cst);
            const self_decl_span = if (!cont_rec.token.isNone() and
                cont_rec.token.asInt() < syntax_ctx.token_buffer.countTokens())
                syntax_ctx.token_buffer.getTokenSpan(syntax_ctx.file_id, cont_rec.token)
            else
                Span.ZERO;
            var self_tid: TypeId = .err_ty;
            if (cont_rec.kind == .impl_item) {
                const impl_target_name = extractImplTargetTypeNameFromCst(
                    syntax_ctx.source,
                    syntax_ctx.token_buffer,
                    syntax_ctx.cst_arena,
                    active_container_cst,
                );
                if (symbol_resolver.BUILTIN_TYPE_AND_GROUP_MAP.get(impl_target_name)) |prim_tid| {
                    self_tid = prim_tid;
                }
            }
            const self_base = DocResolvedTarget{
                .kind = .self_type,
                .decl_span = self_decl_span,
                .target_file_id = syntax_ctx.file_id,
                .type_id = self_tid,
                .cst_node = active_container_cst,
            };
            if (rem_segs.len == 0) return self_base;
            if (stepDocLinkMemberSegments(
                sym_table,
                type_pool,
                interner,
                syntax_ctx,
                self_base,
                rem_segs,
                touched_files_out,
            )) |resolved_self_mem| {
                return resolved_self_mem;
            }
        }
    } else if (!active_container_sym.isNone() or !active_container_cst.isNone()) {
        var tier2_base: ?DocResolvedTarget = null;
        if (!active_container_sym.isNone() and active_container_sym.asInt() < sym_table.countSymbols()) {
            const cont_sym = sym_table.getSymbol(active_container_sym).*;
            if (!cont_sym.target_scope.isNone()) {
                if (interner.lookup(seg0)) |seg0_id| {
                    const found_mem = sym_table.lookupInScopeDirect(cont_sym.target_scope, seg0_id, NamespaceMask.ALL);
                    if (!found_mem.isNone()) {
                        const unwrapped = sym_table.unwrapAliasSymbolIdx(found_mem);
                        const mem_sym = sym_table.getSymbol(unwrapped).*;
                        recordTouchedFile(
                            sym_table.allocator,
                            touched_files_out,
                            syntax_ctx.file_id,
                            mem_sym.decl_span.file_id,
                        );
                        tier2_base = .{
                            .kind = .symbol,
                            .sym_idx = unwrapped,
                            .decl_span = mem_sym.decl_span,
                            .target_file_id = mem_sym.decl_span.file_id,
                            .target_scope = mem_sym.target_scope,
                            .type_id = mem_sym.type_id,
                            .cst_node = mem_sym.cst_node,
                        };
                    }
                }
            }
        }
        if (tier2_base == null and !active_container_cst.isNone() and
            active_container_cst.asInt() < syntax_ctx.cst_arena.countNodes())
        {
            if (syntax_ctx.cst_arena.getNode(active_container_cst).kind == .impl_item) {
                const impl_target_name = extractImplTargetTypeNameFromCst(
                    syntax_ctx.source,
                    syntax_ctx.token_buffer,
                    syntax_ctx.cst_arena,
                    active_container_cst,
                );
                if (symbol_resolver.BUILTIN_TYPE_AND_GROUP_MAP.get(impl_target_name)) |prim_tid| {
                    if (resolveBuiltinTypeMemberOrAssocConst(sym_table, interner, prim_tid, seg0)) |prim_mem| {
                        if (!prim_mem.target_file_id.isNone()) {
                            recordTouchedFile(
                                sym_table.allocator,
                                touched_files_out,
                                syntax_ctx.file_id,
                                prim_mem.target_file_id,
                            );
                        }
                        tier2_base = prim_mem;
                    }
                }
            }
            if (tier2_base == null) {
                tier2_base = findMatchingCstDeclarationInSubtree(
                    syntax_ctx.source,
                    syntax_ctx.file_id,
                    syntax_ctx.token_buffer,
                    syntax_ctx.cst_arena,
                    active_container_cst,
                    false,
                    seg0,
                );
            }
        }
        if (tier2_base) |base_val| {
            if (rem_segs.len == 0) return base_val;
            if (stepDocLinkMemberSegments(
                sym_table,
                type_pool,
                interner,
                syntax_ctx,
                base_val,
                rem_segs,
                touched_files_out,
            )) |resolved_mem| {
                return resolved_mem;
            }
        }
    }

    // Tier 3: Current Module Scope (inline `mod` & top-level siblings, `use` aliases, and `@cfg`-inactive CST siblings):
    {
        var tier3_base: ?DocResolvedTarget = null;
        if (!module_scope.isNone()) {
            if (interner.lookup(seg0)) |seg0_id| {
                const found_mod_sym = switch (sym_table.lookupLexical(module_scope, seg0_id, NamespaceMask.ALL)) {
                    .found => |found_idx| found_idx,
                    else => sym_table.lookupInScopeDirect(module_scope, seg0_id, NamespaceMask.ALL),
                };
                if (!found_mod_sym.isNone()) {
                    const unwrapped = sym_table.unwrapAliasSymbolIdx(found_mod_sym);
                    const target_sym = sym_table.getSymbol(unwrapped).*;
                    recordTouchedFile(
                        sym_table.allocator,
                        touched_files_out,
                        syntax_ctx.file_id,
                        target_sym.decl_span.file_id,
                    );
                    tier3_base = .{
                        .kind = .symbol,
                        .sym_idx = unwrapped,
                        .decl_span = target_sym.decl_span,
                        .target_file_id = target_sym.decl_span.file_id,
                        .target_scope = target_sym.target_scope,
                        .type_id = target_sym.type_id,
                        .cst_node = target_sym.cst_node,
                    };
                }
            }
        }
        if (tier3_base == null) {
            tier3_base = findMatchingCstDeclarationInSubtree(
                syntax_ctx.source,
                syntax_ctx.file_id,
                syntax_ctx.token_buffer,
                syntax_ctx.cst_arena,
                .none,
                true,
                seg0,
            );
        }
        if (tier3_base) |base_val| {
            if (rem_segs.len == 0) return base_val;
            if (stepDocLinkMemberSegments(
                sym_table,
                type_pool,
                interner,
                syntax_ctx,
                base_val,
                rem_segs,
                touched_files_out,
            )) |resolved_mod| {
                return resolved_mod;
            }
        }
    }

    // Tier 4: `cx` Standard Library Prelude & Built-In Primitives / Type Groups / Traits:
    if (!sym_table.cx_prelude_scope.isNone() and !sym_table.isCoreKernelFile(syntax_ctx.file_id)) {
        if (interner.lookup(seg0)) |seg0_id| {
            const cx_found = sym_table.lookupInScopeDirect(sym_table.cx_prelude_scope, seg0_id, NamespaceMask.ALL);
            if (!cx_found.isNone()) {
                const unwrapped = sym_table.unwrapAliasSymbolIdx(cx_found);
                const cx_sym = sym_table.getSymbol(unwrapped).*;
                if (sym_table.getSymbol(cx_found).visibility == .public and cx_sym.kind != .module_sym) {
                    recordTouchedFile(
                        sym_table.allocator,
                        touched_files_out,
                        syntax_ctx.file_id,
                        cx_sym.decl_span.file_id,
                    );
                    const base_cx = DocResolvedTarget{
                        .kind = .symbol,
                        .sym_idx = unwrapped,
                        .decl_span = cx_sym.decl_span,
                        .target_file_id = cx_sym.decl_span.file_id,
                        .target_scope = cx_sym.target_scope,
                        .type_id = cx_sym.type_id,
                        .cst_node = cx_sym.cst_node,
                    };
                    if (rem_segs.len == 0) return base_cx;
                    if (stepDocLinkMemberSegments(
                        sym_table,
                        type_pool,
                        interner,
                        syntax_ctx,
                        base_cx,
                        rem_segs,
                        touched_files_out,
                    )) |resolved_cx| {
                        return resolved_cx;
                    }
                }
            }
        }
    }

    if (symbol_resolver.BUILTIN_TYPE_AND_GROUP_MAP.get(seg0)) |builtin_tid| {
        const prim_base = DocResolvedTarget{
            .kind = .builtin_primitive_or_group,
            .type_id = builtin_tid,
        };
        if (rem_segs.len == 0) return prim_base;
        if (stepDocLinkMemberSegments(
            sym_table,
            type_pool,
            interner,
            syntax_ctx,
            prim_base,
            rem_segs,
            touched_files_out,
        )) |resolved_prim| {
            return resolved_prim;
        }
    }

    if (!sym_table.prelude_scope.isNone()) {
        if (interner.lookup(seg0)) |seg0_id| {
            const prel_found = sym_table.lookupInScopeDirect(sym_table.prelude_scope, seg0_id, NamespaceMask.ALL);
            if (!prel_found.isNone()) {
                const unwrapped = sym_table.unwrapAliasSymbolIdx(prel_found);
                const prel_sym = sym_table.getSymbol(unwrapped).*;
                if (!(prel_sym.flags.is_builtin and prel_sym.flags.is_attribute_schema) and
                    !std.mem.eql(u8, seg0, "cx") and !std.mem.eql(u8, seg0, "core"))
                {
                    const prel_base = DocResolvedTarget{
                        .kind = if (prel_sym.flags.is_builtin) .builtin_primitive_or_group else .symbol,
                        .sym_idx = unwrapped,
                        .decl_span = prel_sym.decl_span,
                        .target_file_id = prel_sym.decl_span.file_id,
                        .target_scope = prel_sym.target_scope,
                        .type_id = prel_sym.type_id,
                    };
                    if (rem_segs.len == 0) return prel_base;
                    if (stepDocLinkMemberSegments(
                        sym_table,
                        type_pool,
                        interner,
                        syntax_ctx,
                        prel_base,
                        rem_segs,
                        touched_files_out,
                    )) |resolved_prel| {
                        return resolved_prel;
                    }
                }
            }
        }
    }

    return null;
}

/// Resolves an intra-doc `[SymbolPath]` across the 4-tier priority hierarchy (`TypeParams` -> `Self`/Container ->
/// Module/`use`/`@cfg`-inactive CST -> `cx` Prelude & Primitives) for `W0421` and `corex lsp`.
pub fn resolveDocLinkTarget(
    sym_table: *SymbolTable,
    type_pool: *const InternPool,
    interner: *StringInterner,
    syntax_ctx: DocSyntaxContext,
    item_cst: CstNodeIndex,
    item_sym_idx: SymbolIndex,
    enclosing_nominal_sym_idx: SymbolIndex,
    module_scope: ScopeId,
    link_target: []const u8,
    touched_files_out: ?*std.ArrayListUnmanaged(FileId),
) ?DocResolvedTarget {
    const enclosing_cst = if (!enclosing_nominal_sym_idx.isNone() and
        enclosing_nominal_sym_idx.asInt() < sym_table.countSymbols())
        sym_table.getSymbol(enclosing_nominal_sym_idx).cst_node
    else
        CstNodeIndex.none;
    return resolveDocLinkTargetWithContainerCst(
        sym_table,
        type_pool,
        interner,
        syntax_ctx,
        item_cst,
        item_sym_idx,
        enclosing_cst,
        enclosing_nominal_sym_idx,
        module_scope,
        link_target,
        touched_files_out,
    );
}

/// Evaluates `W0213`–`W0215` and `W0415`–`W0421` across `parsed_doc_ast` and all documentable CST items in `syntax_ctx`.
pub fn checkFileItemDocs(
    allocator: std.mem.Allocator,
    sym_table: *SymbolTable,
    type_pool: *const InternPool,
    interner: *StringInterner,
    syntax_ctx: DocSyntaxContext,
    parsed_doc_ast: *const doc_ast.DocAst,
    sup_table_opt: ?*const lint_filter.SuppressionTable,
    eff_rules: lint_filter.EffectiveFileRules,
) !DocCheckArtifact {
    var sink = DiagnosticSink.init(allocator);
    errdefer sink.deinit();
    const arena_alloc = sink.arena.asAllocator();

    var touched_files: std.ArrayListUnmanaged(FileId) = .empty;
    defer touched_files.deinit(allocator);
    var inactive_cst_files: std.ArrayListUnmanaged(FileId) = .empty;
    defer inactive_cst_files.deinit(allocator);

    const file_id = syntax_ctx.file_id;
    const source = syntax_ctx.source;
    const token_buffer = syntax_ctx.token_buffer;
    const cst_arena = syntax_ctx.cst_arena;
    const module_scope = sym_table.file_module_scopes.get(file_id.asInt()) orelse ScopeId.none;

    // [1] Index `CstNodeIndex -> SymbolIndex` strictly over `file_id`'s live `module_scope` epoch:
    var cst_to_sym: std.AutoHashMapUnmanaged(u32, SymbolIndex) = .empty;
    defer cst_to_sym.deinit(allocator);

    const sym_total = sym_table.countSymbols();
    const scope_total = sym_table.scope_arena.countScopes();
    var sym_scan_i: u32 = 0;
    var sym_scan_end: u32 = sym_total;
    if (syntax_ctx.compiler_db) |db| {
        if (db.getFileLiveSymbolBounds(file_id)) |live_bounds| {
            sym_scan_i = @min(live_bounds.sym_start, sym_total);
            sym_scan_end = @min(live_bounds.sym_end, sym_total);
        }
    }
    while (sym_scan_i < sym_scan_end) : (sym_scan_i += 1) {
        const sym_idx = SymbolIndex.fromInt(sym_scan_i);
        const sym_rec = sym_table.getSymbol(sym_idx).*;
        if (sym_rec.flags.is_builtin or sym_rec.flags.is_imported or sym_rec.is_derived) continue;
        if (sym_rec.sym_extra_flags.is_tuple_struct_ctor or sym_rec.kind == .overload_group_sym) continue;
        if (sym_rec.decl_span.file_id != file_id or sym_rec.cst_node.isNone()) continue;
        if (!module_scope.isNone()) {
            if (sym_rec.scope_id.isNone() or sym_rec.scope_id.asInt() >= scope_total) continue;
            var walk_scope = sym_rec.scope_id;
            var belongs_to_file_mod = false;
            var scope_hops: usize = 0;
            while (!walk_scope.isNone() and walk_scope.asInt() < scope_total and scope_hops < 32) : (scope_hops += 1) {
                const scope_rec = sym_table.scope_arena.getScope(walk_scope);
                if (walk_scope == module_scope or scope_rec.enclosing_module == module_scope) {
                    belongs_to_file_mod = true;
                    break;
                }
                walk_scope = scope_rec.parent;
            }
            if (!belongs_to_file_mod) continue;
        }
        if ((sym_table.impl_member_target_ord.get(sym_scan_i) orelse 0) != 0) continue;
        try cst_to_sym.put(allocator, sym_rec.cst_node.asInt(), sym_idx);
    }

    // [2] Walk `cst_arena` in pre-order to record enclosing container metadata AND check `W0420` (`missing-unsafe-doc`):
    var item_containers: std.AutoHashMapUnmanaged(u32, ItemContainerMeta) = .empty;
    defer item_containers.deinit(allocator);

    var container_stack: [64]ContainerCstFrame = undefined;
    var container_depth: usize = 0;
    var extern_stack_ends: [32]usize = undefined;
    var extern_stack_unsafe: [32]bool = undefined;
    var extern_depth: usize = 0;

    const cst_total = cst_arena.countNodes();
    var cst_i: usize = 0;
    while (cst_i < cst_total) : (cst_i += 1) {
        while (container_depth > 0 and cst_i >= container_stack[container_depth - 1].end_cst_idx) {
            container_depth -= 1;
        }
        while (extern_depth > 0 and cst_i >= extern_stack_ends[extern_depth - 1]) {
            extern_depth -= 1;
        }

        const cur_cst = CstNodeIndex.fromInt(@intCast(cst_i));
        const cur_rec = cst_arena.getNode(cur_cst);
        const subtree_end = @min(cst_i + @max(@as(usize, cur_rec.subtree_size), 1), cst_total);

        if (cur_rec.kind == .extern_block_item) {
            if (extern_depth < extern_stack_ends.len) {
                const hdr_kw = inspectCstHeaderKeywords(token_buffer, cst_arena, cur_cst);
                extern_stack_ends[extern_depth] = subtree_end;
                extern_stack_unsafe[extern_depth] = hdr_kw.has_unsafe;
                extern_depth += 1;
            }
        }

        if (cur_rec.kind.isDocumentable()) {
            var meta = ItemContainerMeta{
                .has_enclosing_extern = (extern_depth > 0),
            };
            if (extern_depth > 0 and extern_stack_unsafe[extern_depth - 1]) {
                meta.has_enclosing_unsafe = true;
            }
            if (container_depth > 0) {
                const top_frame = container_stack[container_depth - 1];
                meta.container_cst = top_frame.cst_node;
                meta.container_kind = top_frame.cst_kind;
                meta.container_sym_idx = top_frame.sym_idx;
                if (top_frame.is_header_unsafe) meta.has_enclosing_unsafe = true;
                meta.is_in_trait_impl_cst = top_frame.is_trait_impl;
            }
            try item_containers.put(allocator, cur_cst.asInt(), meta);

            // `W0420` (`missing-unsafe-doc`) fires strictly on items carrying explicit syntactic
            // `kw_unsafe` on externally public boundaries (excluding trait `impl` methods and bodyless `extern` without `kw_unsafe`):
            const can_carry_w0420 = switch (cur_rec.kind) {
                .fn_item, .trait_item, .trait_member, .impl_member, .subscript_item => true,
                else => false,
            };
            if (can_carry_w0420 and !meta.is_in_trait_impl_cst) {
                if (cst_to_sym.get(cur_cst.asInt())) |item_sym_idx| {
                    const item_sym = sym_table.getSymbol(item_sym_idx).*;
                    const is_trait_impl_sym = sym_table.impl_method_trait.contains(item_sym_idx.asInt());
                    const is_pub_or_export = sym_table.isEffectivePubBoundary(item_sym_idx) or
                        item_sym.contract_flags.is_export;
                    if (!is_trait_impl_sym and is_pub_or_export) {
                        const hdr_kw = inspectCstHeaderKeywords(token_buffer, cst_arena, cur_cst);
                        if (hdr_kw.has_unsafe and !hdr_kw.has_type_kw and !hdr_kw.has_const_kw) {
                            var has_nonempty_unsafe_doc = false;
                            const attached_bid = parsed_doc_ast.blockForCst(cur_cst);
                            if (parsed_doc_ast.getBlock(attached_bid)) |blk_rec| {
                                const blk_lines = parsed_doc_ast.blockLines(blk_rec);
                                var e_rel: u16 = 0;
                                while (e_rel < blk_rec.entry_count) : (e_rel += 1) {
                                    const ent = parsed_doc_ast.getEntry(
                                        @as(usize, blk_rec.first_entry) + @as(usize, e_rel),
                                    );
                                    if (effectiveDocEntryKind(ent) == .unsafe_contract and
                                        docEntryHasNonEmptyBody(source, blk_lines, ent))
                                    {
                                        has_nonempty_unsafe_doc = true;
                                        break;
                                    }
                                }
                            }
                            if (!has_nonempty_unsafe_doc) {
                                const item_label = if (cur_rec.kind == .trait_item)
                                    "`pub unsafe trait` requires a `/| unsafe:` contract entry"
                                else if (cur_rec.kind == .subscript_item)
                                    "`pub unsafe subscript` requires a `/| unsafe:` contract entry"
                                else
                                    "`unsafe` boundary function requires a `/| unsafe:` precondition contract";
                                const notes = try arena_alloc.alloc([]const u8, 1);
                                notes[0] = "help: add `/| unsafe: <caller invariants required for sound invocation>` above this declaration";
                                try sink.emit(.{
                                    .code = .w0420_missing_unsafe_doc,
                                    .severity = .warning,
                                    .primary_span = item_sym.decl_span,
                                    .message = try std.fmt.allocPrint(
                                        arena_alloc,
                                        "public `unsafe` item `{s}` is missing a `/| unsafe:` safety contract (`missing-unsafe-doc`)",
                                        .{item_sym.name_text},
                                    ),
                                    .labels = try makeSinglePrimaryLabel(arena_alloc, item_sym.decl_span, item_label),
                                    .notes = notes,
                                });
                            }
                        }
                    }
                }
            }
        }

        if (isContainerCstKind(cur_rec.kind) and container_depth < container_stack.len) {
            const hdr_kw = inspectCstHeaderKeywords(token_buffer, cst_arena, cur_cst);
            var cont_sym_idx: SymbolIndex = cst_to_sym.get(cur_cst.asInt()) orelse .none;
            if (cur_rec.kind == .impl_item and cont_sym_idx.isNone()) {
                const target_name = extractImplTargetTypeNameFromCst(source, token_buffer, cst_arena, cur_cst);
                if (target_name.len > 0 and !module_scope.isNone()) {
                    if (interner.lookup(target_name)) |target_id| {
                        const found_nom = sym_table.lookupInScopeDirect(
                            module_scope,
                            target_id,
                            NamespaceMask.TYPE_ONLY,
                        );
                        if (!found_nom.isNone()) {
                            cont_sym_idx = sym_table.unwrapAliasSymbolIdx(found_nom);
                        }
                    }
                }
            }
            container_stack[container_depth] = .{
                .end_cst_idx = subtree_end,
                .cst_node = cur_cst,
                .cst_kind = cur_rec.kind,
                .sym_idx = cont_sym_idx,
                .is_header_unsafe = hdr_kw.has_unsafe,
                .is_trait_impl = (cur_rec.kind == .impl_item and hdr_kw.has_for),
            };
            container_depth += 1;
        }
    }

    // [3] Evaluate every `DocBlock` in `parsed_doc_ast.blocks`:
    var pending_diags: std.ArrayListUnmanaged(PendingBlockDiag) = .empty;
    defer pending_diags.deinit(allocator);
    var active_entry_overlays: std.ArrayListUnmanaged(doc_ast.EntryPatchOverlay) = .empty;
    defer active_entry_overlays.deinit(allocator);
    var active_link_overlays: std.ArrayListUnmanaged(doc_ast.LinkPatchOverlay) = .empty;
    defer active_link_overlays.deinit(allocator);

    for (parsed_doc_ast.blocks.items, 0..) |block, block_raw_i| {
        pending_diags.clearRetainingCapacity();
        active_entry_overlays.clearRetainingCapacity();
        active_link_overlays.clearRetainingCapacity();

        const block_id = doc_ast.DocBlockId.fromInt(@intCast(block_raw_i));
        const raw_range = parsed_doc_ast.blockRawByteRange(source, block_id, true) orelse continue;
        const block_lines = parsed_doc_ast.blockLines(block);
        const block_span = Span.init(
            file_id,
            if (block_lines.len > 0) block_lines[0].raw_start_byte else raw_range.start_byte,
            raw_range.end_byte,
        );

        // [3.A] File-top `/#` module docstring block: forbids all structured markers (`W0417`) and checks `[SymbolPath]` (`W0421`):
        if (block.flags.is_module_doc) {
            var e_rel: u16 = 0;
            while (e_rel < block.entry_count) : (e_rel += 1) {
                const ent = parsed_doc_ast.getEntry(@as(usize, block.first_entry) + @as(usize, e_rel));
                if (effectiveDocEntryKind(ent) != null or isUnconvertibleForeignDocTag(ent)) {
                    const ent_span = Span.init(file_id, ent.sigil_start_byte, @max(ent.header_end_byte, ent.sigil_start_byte + 1));
                    try pending_diags.append(allocator, .{
                        .code = .w0417_invalid_doc_marker,
                        .rule_id = .invalid_doc_marker,
                        .primary_span = ent_span,
                        .message = "structured contract markers (`:`, `=`, `!`, `?`, `unsafe:`) are not valid in `/#` " ++
                            "module docstrings (`invalid-doc-marker`)",
                        .labels = try makeSinglePrimaryLabel(
                            arena_alloc,
                            ent_span,
                            "module `/#` headers contain only Summary and Details prose",
                        ),
                    });
                }
            }
            try checkBlockDocLinks(
                arena_alloc,
                allocator,
                sym_table,
                type_pool,
                interner,
                syntax_ctx,
                parsed_doc_ast,
                block,
                .none,
                .none,
                .none,
                .none,
                module_scope,
                sup_table_opt,
                eff_rules,
                &.{},
                &pending_diags,
                &active_link_overlays,
                &touched_files,
                &inactive_cst_files,
            );
            for (pending_diags.items) |pd| {
                try sink.emit(.{
                    .code = pd.code,
                    .severity = .warning,
                    .primary_span = pd.primary_span,
                    .message = pd.message,
                    .labels = pd.labels,
                    .notes = pd.notes,
                    .suggestions = pd.suggestions,
                });
            }
            continue;
        }

        // [3.B] Item `/|` `DocBlock`: resolve attached CST node, `SymbolIndex`, and container context:
        const item_cst = block.attached_cst;
        if (item_cst.isNone() or item_cst.asInt() >= cst_total) continue;
        const raw_cst_kind = cst_arena.getNode(item_cst).kind;
        const item_sym_idx: SymbolIndex = cst_to_sym.get(item_cst.asInt()) orelse .none;
        const cont_meta = item_containers.get(item_cst.asInt()) orelse ItemContainerMeta{};
        const hdr_kw = inspectCstHeaderKeywords(token_buffer, cst_arena, item_cst);

        // Refine `trait_member` / `impl_member` associated `type` or `const` items:
        const eff_cst_kind: CstNodeKind = if ((raw_cst_kind == .trait_member or raw_cst_kind == .impl_member) and
            hdr_kw.has_type_kw)
            .type_alias_item
        else if ((raw_cst_kind == .trait_member or raw_cst_kind == .impl_member) and hdr_kw.has_const_kw)
            .const_item
        else
            raw_cst_kind;

        const is_callable = switch (eff_cst_kind) {
            .fn_item, .trait_member, .impl_member, .subscript_item => true,
            else => false,
        };
        const is_nominal_type = switch (eff_cst_kind) {
            .struct_item, .union_item, .bit_field_item, .enum_item => true,
            else => false,
        };
        const allows_generic_params_only = is_nominal_type or
            eff_cst_kind == .trait_item or
            eff_cst_kind == .type_alias_item;

        var cst_sig_order = try doc_ast.extractCstDocSignatureOrder(
            allocator,
            source,
            token_buffer,
            cst_arena,
            item_cst,
        );
        defer cst_sig_order.deinit(allocator);

        const generic_specs = if (!item_sym_idx.isNone())
            sym_table.getGenericParamSpecs(item_sym_idx)
        else
            &[_]symbol_resolver.GenericParamSpec{};
        const fn_param_specs = if (!item_sym_idx.isNone() and is_callable)
            sym_table.getFnParamSpecs(item_sym_idx)
        else
            &[_]symbol_resolver.FnParamSpec{};

        const has_any_generics = generic_specs.len > 0 or cst_sig_order.genericParams().len > 0;
        const ret_shape = if (is_callable)
            classifyCallableReturnShape(type_pool, sym_table, syntax_ctx, item_cst, eff_cst_kind, item_sym_idx)
        else
            CallableReturnShape{};

        const is_unsafe_or_extern_item = hdr_kw.has_unsafe or
            hdr_kw.has_extern or
            cont_meta.has_enclosing_unsafe or
            cont_meta.has_enclosing_extern or
            (!item_sym_idx.isNone() and sym_table.getSymbol(item_sym_idx).flags.is_extern);

        var collected_err_variants = if (is_callable and ret_shape.allows_error_marker and !ret_shape.err_ty.isError())
            try collectErrorEnumVariants(
                allocator,
                sym_table,
                type_pool,
                syntax_ctx,
                ret_shape.err_ty,
                &touched_files,
            )
        else
            CollectedErrorVariants{ .is_generic_or_unresolved = ret_shape.err_ty.isError() };
        defer collected_err_variants.deinit(allocator);

        // Pre-scan documented `: param:` names and `! Variant:` targets for duplicate detection (`W0213`)
        // and undocumented-only Jaro–Winkler typo pools (`W0415` / `W0418`):
        const gen_names = cst_sig_order.genericParams();
        const val_names = cst_sig_order.valueParams();
        var doc_gen_flags = try allocator.alloc(bool, gen_names.len);
        defer if (gen_names.len > 0) allocator.free(doc_gen_flags);
        @memset(doc_gen_flags, false);

        var doc_val_flags = try allocator.alloc(bool, val_names.len);
        defer if (val_names.len > 0) allocator.free(doc_val_flags);
        @memset(doc_val_flags, false);

        var doc_err_flags = try allocator.alloc(bool, collected_err_variants.entries.items.len);
        defer if (collected_err_variants.entries.items.len > 0) allocator.free(doc_err_flags);
        @memset(doc_err_flags, false);

        var entry_rel_pre: u16 = 0;
        while (entry_rel_pre < block.entry_count) : (entry_rel_pre += 1) {
            const ent = parsed_doc_ast.getEntry(@as(usize, block.first_entry) + @as(usize, entry_rel_pre));
            const eff_kind = effectiveDocEntryKind(ent) orelse continue;
            const name_txt = ent.nameSlice(source);
            if (eff_kind == .param and name_txt.len > 0) {
                if (cst_sig_order.findGenericIndex(name_txt)) |g_idx| doc_gen_flags[g_idx] = true;
                if (is_callable) {
                    if (cst_sig_order.findValueIndex(name_txt)) |v_idx| doc_val_flags[v_idx] = true;
                }
            } else if (eff_kind == .error_variant and name_txt.len > 0 and ret_shape.allows_error_marker) {
                if (resolveDocErrorVariantPath(&collected_err_variants, name_txt)) |res_v| {
                    doc_err_flags[res_v.entry_index] = true;
                }
            }
        }

        var first_returns_span: ?Span = null;
        var first_option_span: ?Span = null;
        var first_unsafe_span: ?Span = null;
        var seen_param_names: std.StringHashMapUnmanaged(Span) = .empty;
        defer seen_param_names.deinit(allocator);
        var seen_error_names: std.StringHashMapUnmanaged(Span) = .empty;
        defer seen_error_names.deinit(allocator);
        var has_duplicate_error_variant = false;
        var unknown_param_count: usize = 0;

        // Resolved `! Variant:` entry metadata accumulated for `W0419` declaration-order sorting:
        const ResolvedErrItem = struct {
            /// Entry index relative to `block.first_entry`.
            entry_rel_idx: u16,
            /// Copy of the parsed `DocEntry` record.
            entry: doc_ast.DocEntry,
            /// Resolved `(outer_ord << 16) | inner_ord` key when matched against `CollectedErrorVariants`.
            order_key: ?u32,
            /// Raw `[start_byte, end_byte]` range of this `! Variant:` entry inside `source`.
            raw_range: [2]u32,
        };
        var err_items: std.ArrayListUnmanaged(ResolvedErrItem) = .empty;
        defer err_items.deinit(allocator);
        var err_byte_ranges: std.ArrayListUnmanaged([2]u32) = .empty;
        defer err_byte_ranges.deinit(allocator);

        // [3.C] Single pass over `DocBlock` entries evaluating `W0417`, `W0213`, `W0214`, `W0415`, and `W0418`:
        var entry_rel: u16 = 0;
        while (entry_rel < block.entry_count) : (entry_rel += 1) {
            const ent = parsed_doc_ast.getEntry(@as(usize, block.first_entry) + @as(usize, entry_rel));
            const hdr_span = Span.init(
                file_id,
                ent.sigil_start_byte,
                @max(ent.header_end_byte, ent.sigil_start_byte + 1),
            );
            if (isUnconvertibleForeignDocTag(ent)) {
                const sig_start: usize = @min(@as(usize, ent.sigil_start_byte), source.len);
                const sig_end: usize = @min(sig_start + @max(@as(usize, ent.sigil_byte_len), 1), source.len);
                const tag_slice = source[sig_start..sig_end];
                const foreign_msg = switch (ent.recovery) {
                    .at_param => try std.fmt.allocPrint(
                        arena_alloc,
                        "foreign `{s}` tag is missing a target parameter identifier (`invalid-doc-marker`)",
                        .{tag_slice},
                    ),
                    .at_throws => try std.fmt.allocPrint(
                        arena_alloc,
                        "foreign `{s}` tag must name a single CoreX error variant (`/| ! Variant: …`) (`invalid-doc-marker`)",
                        .{tag_slice},
                    ),
                    else => try std.fmt.allocPrint(
                        arena_alloc,
                        "foreign JSDoc/Doxygen tag `{s}` is not a valid CoreX `/|` contract marker (`invalid-doc-marker`)",
                        .{tag_slice},
                    ),
                };
                const foreign_lbl: []const u8 = switch (ent.recovery) {
                    .at_param => "write `/| : param_name: …`",
                    .at_throws => "write one `/| ! Variant: …` entry per error variant",
                    else => "use plain `/|` prose or canonical `:`, `=`, `!`, `?`, `unsafe:` contract sigils",
                };
                try pending_diags.append(allocator, .{
                    .code = .w0417_invalid_doc_marker,
                    .rule_id = .invalid_doc_marker,
                    .primary_span = hdr_span,
                    .message = foreign_msg,
                    .labels = try makeSinglePrimaryLabel(arena_alloc, hdr_span, foreign_lbl),
                });
                continue;
            }
            const eff_kind = effectiveDocEntryKind(ent) orelse continue;
            const target_name = ent.nameSlice(source);
            const name_span = if (ent.name_byte_len > 0)
                Span.init(file_id, ent.name_start_byte, ent.name_start_byte + ent.name_byte_len)
            else
                hdr_span;

            // [3.C.1] Rule `W0417` (`invalid-doc-marker`):
            var is_invalid_marker = false;
            var invalid_msg: []const u8 = "";
            var invalid_lbl: []const u8 = "";

            if (is_callable) {
                switch (eff_kind) {
                    .param => {},
                    .returns => if (ret_shape.forbids_returns_marker) {
                        is_invalid_marker = true;
                        invalid_msg = "return contract marker `=` is not valid on callables returning `unit`, `never`, " ++
                            "or `unit!E` (`invalid-doc-marker`)";
                        invalid_lbl = "omit `=` when no non-`unit` success value is returned";
                    },
                    .error_variant => if (!ret_shape.allows_error_marker) {
                        is_invalid_marker = true;
                        invalid_msg = "error variant marker `!` is only valid on callables returning `T!E` (`invalid-doc-marker`)";
                        invalid_lbl = "this callable does not return a `T!E` result";
                    },
                    .option_none => if (!ret_shape.allows_option_marker) {
                        is_invalid_marker = true;
                        invalid_msg = "optional `.None` marker `?` is only valid on callables returning `T?` or `T?!E` (`invalid-doc-marker`)";
                        invalid_lbl = "this callable does not return an optional `T?` or `T?!E`";
                    },
                    .unsafe_contract => if (!is_unsafe_or_extern_item) {
                        is_invalid_marker = true;
                        invalid_msg = "`unsafe:` safety contract marker is only valid on `unsafe` or `extern` items (`invalid-doc-marker`)";
                        invalid_lbl = "declaration is neither `unsafe` nor `extern`";
                    },
                    .foreign_tag_recovery => {},
                }
            } else if (allows_generic_params_only) {
                switch (eff_kind) {
                    .param => {
                        const is_own_member_name = (is_nominal_type or eff_cst_kind == .trait_item) and
                            findMatchingCstDeclarationInSubtree(
                                source,
                                file_id,
                                token_buffer,
                                cst_arena,
                                item_cst,
                                false,
                                target_name,
                            ) != null and
                            cst_sig_order.findGenericIndex(target_name) == null;
                        if (!has_any_generics or is_own_member_name) {
                            is_invalid_marker = true;
                            invalid_msg = if (eff_cst_kind == .trait_item and is_own_member_name)
                                "trait methods and associated items are documented with `/|` directly on each member " ++
                                    "declaration rather than `: name:` on the trait (`invalid-doc-marker`)"
                            else if (is_nominal_type)
                                "fields and variants are documented with `/|` directly on each member declaration " ++
                                    "rather than `: name:` on the type (`invalid-doc-marker`)"
                            else
                                "`: param:` marker is not valid on a non-generic declaration (`invalid-doc-marker`)";
                            invalid_lbl = if (eff_cst_kind == .trait_item and is_own_member_name)
                                "move `/|` onto the trait member declaration itself"
                            else if (is_nominal_type)
                                "move `/|` onto the member declaration itself"
                            else
                                "this declaration has no generic `[T]` parameters";
                        }
                    },
                    .unsafe_contract => {
                        if (!(eff_cst_kind == .trait_item and hdr_kw.has_unsafe)) {
                            is_invalid_marker = true;
                            invalid_msg = "`unsafe:` contract marker is not valid on this declaration kind (`invalid-doc-marker`)";
                            invalid_lbl = "only `unsafe fn`, `unsafe subscript`, `unsafe trait`, and `extern` callables accept `unsafe:`";
                        }
                    },
                    .error_variant => {
                        is_invalid_marker = true;
                        invalid_msg = if (eff_cst_kind == .enum_item)
                            "document `enum` variants with `/|` directly above each variant declaration instead of " ++
                                "`! Variant:` on the enum (`invalid-doc-marker`)"
                        else
                            "`! Variant:` error marker is only valid on callables returning `T!E` (`invalid-doc-marker`)";
                        invalid_lbl = if (eff_cst_kind == .enum_item)
                            "place `/|` directly above each variant inside `enum { … }`"
                        else
                            "not a fallible `T!E` callable";
                    },
                    .returns, .option_none, .foreign_tag_recovery => {
                        is_invalid_marker = true;
                        invalid_msg = "return markers (`=`, `?`) are only valid on callable declarations (`invalid-doc-marker`)";
                        invalid_lbl = "not a function or `subscript` declaration";
                    },
                }
            } else {
                is_invalid_marker = true;
                invalid_msg = "structured contract markers (`:`, `=`, `!`, `?`, `unsafe:`) are not valid on this item kind (`invalid-doc-marker`)";
                invalid_lbl = "write free-form `/|` prose without contract markers here";
            }

            if (is_invalid_marker) {
                try pending_diags.append(allocator, .{
                    .code = .w0417_invalid_doc_marker,
                    .rule_id = .invalid_doc_marker,
                    .primary_span = hdr_span,
                    .message = invalid_msg,
                    .labels = try makeSinglePrimaryLabel(arena_alloc, hdr_span, invalid_lbl),
                });
                continue;
            }

            // [3.C.2] Rule `W0213` (`duplicate-doc-entry`):
            switch (eff_kind) {
                .returns => {
                    if (first_returns_span) |first_sp| {
                        const labels = try arena_alloc.alloc(LabeledSpan, 2);
                        labels[0] = .{ .span = hdr_span, .label = "duplicate `=` return entry", .style = .primary };
                        labels[1] = .{ .span = first_sp, .label = "first `=` entry declared here", .style = .secondary };
                        try pending_diags.append(allocator, .{
                            .code = .w0213_duplicate_doc_entry,
                            .rule_id = .duplicate_doc_entry,
                            .primary_span = hdr_span,
                            .message = "duplicate `/| =` return contract entry in docstring block (`duplicate-doc-entry`)",
                            .labels = labels,
                        });
                    } else {
                        first_returns_span = hdr_span;
                    }
                },
                .option_none => {
                    if (first_option_span) |first_sp| {
                        const labels = try arena_alloc.alloc(LabeledSpan, 2);
                        labels[0] = .{ .span = hdr_span, .label = "duplicate `?` `.None` entry", .style = .primary };
                        labels[1] = .{ .span = first_sp, .label = "first `?` entry declared here", .style = .secondary };
                        try pending_diags.append(allocator, .{
                            .code = .w0213_duplicate_doc_entry,
                            .rule_id = .duplicate_doc_entry,
                            .primary_span = hdr_span,
                            .message = "duplicate `/| ?` optional `.None` contract entry in docstring block (`duplicate-doc-entry`)",
                            .labels = labels,
                        });
                    } else {
                        first_option_span = hdr_span;
                    }
                },
                .unsafe_contract => {
                    if (first_unsafe_span) |first_sp| {
                        const labels = try arena_alloc.alloc(LabeledSpan, 2);
                        labels[0] = .{ .span = hdr_span, .label = "duplicate `unsafe:` contract entry", .style = .primary };
                        labels[1] = .{ .span = first_sp, .label = "first `unsafe:` entry declared here", .style = .secondary };
                        try pending_diags.append(allocator, .{
                            .code = .w0213_duplicate_doc_entry,
                            .rule_id = .duplicate_doc_entry,
                            .primary_span = hdr_span,
                            .message = "duplicate `/| unsafe:` safety contract entry in docstring block (`duplicate-doc-entry`)",
                            .labels = labels,
                        });
                    } else {
                        first_unsafe_span = hdr_span;
                    }
                },
                .param => if (target_name.len > 0) {
                    if (seen_param_names.get(target_name)) |first_sp| {
                        const labels = try arena_alloc.alloc(LabeledSpan, 2);
                        labels[0] = .{
                            .span = name_span,
                            .label = try std.fmt.allocPrint(arena_alloc, "duplicate `: {s}:` parameter entry", .{target_name}),
                            .style = .primary,
                        };
                        labels[1] = .{ .span = first_sp, .label = "first documented here", .style = .secondary };
                        try pending_diags.append(allocator, .{
                            .code = .w0213_duplicate_doc_entry,
                            .rule_id = .duplicate_doc_entry,
                            .primary_span = name_span,
                            .message = try std.fmt.allocPrint(
                                arena_alloc,
                                "duplicate docstring parameter entry `: {s}:` (`duplicate-doc-entry`)",
                                .{target_name},
                            ),
                            .labels = labels,
                        });
                    } else {
                        try seen_param_names.put(allocator, target_name, name_span);
                    }
                },
                .error_variant => if (target_name.len > 0) {
                    const dedup_key = if (resolveDocErrorVariantPath(&collected_err_variants, target_name)) |rv|
                        rv.canonical_name
                    else
                        target_name;
                    if (seen_error_names.get(dedup_key)) |first_sp| {
                        has_duplicate_error_variant = true;
                        const labels = try arena_alloc.alloc(LabeledSpan, 2);
                        labels[0] = .{
                            .span = name_span,
                            .label = try std.fmt.allocPrint(arena_alloc, "duplicate `! {s}:` error entry", .{target_name}),
                            .style = .primary,
                        };
                        labels[1] = .{ .span = first_sp, .label = "first documented here", .style = .secondary };
                        try pending_diags.append(allocator, .{
                            .code = .w0213_duplicate_doc_entry,
                            .rule_id = .duplicate_doc_entry,
                            .primary_span = name_span,
                            .message = try std.fmt.allocPrint(
                                arena_alloc,
                                "duplicate docstring error variant entry `! {s}:` (`duplicate-doc-entry`)",
                                .{target_name},
                            ),
                            .labels = labels,
                        });
                    } else {
                        try seen_error_names.put(allocator, dedup_key, name_span);
                    }
                },
                .foreign_tag_recovery => {},
            }

            // [3.C.3] Rule `W0415` (`unknown-doc-param`) and parameter type extraction for `W0214`:
            var effective_param_name = target_name;
            var has_active_w0415_rename = false;

            if (eff_kind == .param and target_name.len > 0) {
                const is_known_gen = cst_sig_order.findGenericIndex(target_name) != null;
                const is_known_val = is_callable and cst_sig_order.findValueIndex(target_name) != null;

                if (!is_known_gen and !is_known_val) {
                    const is_self_param = std.mem.eql(u8, target_name, "self");
                    if (!is_self_param) unknown_param_count += 1;
                    var w0415_fixes: []const SuggestedFix = &.{};
                    var best_param_opt: ?[]const u8 = null;

                    if (!is_self_param) {
                        var matcher = JwBestMatcher{
                            .query = target_name,
                            .threshold = JW_PARAM_AND_VARIANT_THRESHOLD,
                        };
                        for (gen_names, 0..) |g_name, g_i| {
                            if (!doc_gen_flags[g_i]) matcher.consider(g_name);
                        }
                        if (is_callable) {
                            for (val_names, 0..) |v_name, v_i| {
                                if (!doc_val_flags[v_i] and !std.mem.eql(u8, v_name, "_")) {
                                    matcher.consider(v_name);
                                }
                            }
                        }
                        best_param_opt = matcher.winner();
                        if (best_param_opt) |best_param| {
                            if (!block.flags.has_u16_saturation) {
                                w0415_fixes = try makeSingleEditFix(
                                    arena_alloc,
                                    interner,
                                    file_id,
                                    ent.name_start_byte,
                                    ent.name_start_byte + ent.name_byte_len,
                                    best_param,
                                    try std.fmt.allocPrint(arena_alloc, "rename docstring parameter to `{s}`", .{best_param}),
                                );
                            }
                            if (isRuleActiveAndUnsuppressed(
                                sup_table_opt,
                                eff_rules,
                                .unknown_doc_param,
                                name_span.start_byte,
                            )) {
                                effective_param_name = best_param;
                                has_active_w0415_rename = true;
                                try upsertEntryOverlay(allocator, &active_entry_overlays, .{
                                    .entry_rel_idx = entry_rel,
                                    .override_name = best_param,
                                });
                            }
                        }
                    }

                    const w0415_msg = if (is_self_param)
                        "receiver `self` must not be documented with `: self:`; describe receiver behavior in prose (`unknown-doc-param`)"
                    else
                        try std.fmt.allocPrint(
                            arena_alloc,
                            "docstring parameter `: {s}:` does not match any parameter in the item signature (`unknown-doc-param`)",
                            .{target_name},
                        );
                    const w0415_lbl = if (is_self_param)
                        "remove `: self:` and describe receiver semantics in the Summary/Details prose"
                    else if (best_param_opt) |bp|
                        try std.fmt.allocPrint(arena_alloc, "unknown parameter `{s}`; did you mean `{s}`?", .{ target_name, bp })
                    else
                        try std.fmt.allocPrint(arena_alloc, "no parameter named `{s}` on this declaration", .{target_name});

                    try pending_diags.append(allocator, .{
                        .code = .w0415_unknown_doc_param,
                        .rule_id = .unknown_doc_param,
                        .primary_span = name_span,
                        .message = w0415_msg,
                        .labels = try makeSinglePrimaryLabel(arena_alloc, name_span, w0415_lbl),
                        .suggestions = w0415_fixes,
                        .foldable_into_w0215 = (w0415_fixes.len > 0),
                    });
                }
            }

            // [3.C.4] Rule `W0214` (`redundant-doc-type`) on `: param:` and `=`:
            if (eff_kind == .param or eff_kind == .returns) {
                if (ent.flags.has_pasted_type_syntax and ent.kind == .param) {
                    var pre_fixes: []const SuggestedFix = &.{};
                    if (!block.flags.has_u16_saturation) {
                        if (has_active_w0415_rename) {
                            // Keep edits strictly disjoint from `W0415`'s `[name_start .. name_end)` edit:
                            var split_edits: std.ArrayListUnmanaged(TextEdit) = .empty;
                            const name_end = ent.name_start_byte + ent.name_byte_len;
                            if (ent.name_start_byte > ent.sigil_start_byte) {
                                try split_edits.append(arena_alloc, .{
                                    .file_id = file_id,
                                    .start_byte = ent.sigil_start_byte,
                                    .end_byte = ent.name_start_byte,
                                    .replacement_id = try interner.intern(": "),
                                });
                            }
                            if (ent.header_end_byte > name_end) {
                                try split_edits.append(arena_alloc, .{
                                    .file_id = file_id,
                                    .start_byte = name_end,
                                    .end_byte = ent.header_end_byte,
                                    .replacement_id = try interner.intern(":"),
                                });
                            }
                            if (split_edits.items.len > 0) {
                                const fix_arr = try arena_alloc.alloc(SuggestedFix, 1);
                                fix_arr[0] = .{
                                    .message = "remove redundant type/default annotation from docstring parameter",
                                    .applicability = .machine_applicable,
                                    .priority = .lint_idiom,
                                    .edits = split_edits.items,
                                };
                                pre_fixes = fix_arr;
                            }
                        } else {
                            const clean_hdr = try std.fmt.allocPrint(arena_alloc, ": {s}:", .{target_name});
                            pre_fixes = try makeSingleEditFix(
                                arena_alloc,
                                interner,
                                file_id,
                                ent.sigil_start_byte,
                                ent.header_end_byte,
                                clean_hdr,
                                "remove redundant type/default annotation from docstring parameter",
                            );
                        }
                    }

                    if (isRuleActiveAndUnsuppressed(sup_table_opt, eff_rules, .redundant_doc_type, hdr_span.start_byte)) {
                        try upsertEntryOverlay(allocator, &active_entry_overlays, .{
                            .entry_rel_idx = entry_rel,
                            .strip_pasted_type = true,
                        });
                    }
                    try pending_diags.append(allocator, .{
                        .code = .w0214_redundant_doc_type,
                        .rule_id = .redundant_doc_type,
                        .primary_span = hdr_span,
                        .message = "redundant type or default annotation in docstring parameter header (`redundant-doc-type`)",
                        .labels = try makeSinglePrimaryLabel(
                            arena_alloc,
                            hdr_span,
                            "CoreX signatures already carry static types; write `: name:`",
                        ),
                        .suggestions = pre_fixes,
                        .foldable_into_w0215 = (pre_fixes.len > 0),
                    });
                }

                // Check post-sigil `: x: <T> - …` or `= <T>: …` strictly matching actual or unambiguous type syntax:
                if (ent.first_line_rel < block_lines.len) {
                    const line_zero = block_lines[ent.first_line_rel];
                    const written_ty = if (eff_kind == .param)
                        extractWrittenParamTypeSliceFromCst(
                            source,
                            token_buffer,
                            cst_arena,
                            item_cst,
                            effective_param_name,
                        )
                    else
                        extractWrittenReturnTypeSliceFromCst(source, token_buffer, cst_arena, item_cst);

                    var fmt_buf_primary: [128]u8 = undefined;
                    var fmt_buf_alt: [128]u8 = undefined;
                    var resolved_fmt: []const u8 = "";
                    var alt_resolved_fmt: []const u8 = "";

                    if (eff_kind == .param and !item_sym_idx.isNone() and is_callable) {
                        const sym_rec = sym_table.getSymbol(item_sym_idx).*;
                        if (type_pool.getFnSignatureView(sym_rec.type_id)) |sig_view| {
                            for (fn_param_specs, 0..) |pspec, p_ord| {
                                if (std.mem.eql(u8, pspec.name_text, effective_param_name) and
                                    p_ord < sig_view.paramCount())
                                {
                                    resolved_fmt = type_pool.formatTypeDisplay(
                                        sig_view.getParamType(p_ord),
                                        sym_table,
                                        interner,
                                        &fmt_buf_primary,
                                    );
                                    break;
                                }
                            }
                        }
                    } else if (eff_kind == .returns and !ret_shape.resolved_ret_ty.isError()) {
                        resolved_fmt = type_pool.formatTypeDisplay(
                            ret_shape.resolved_ret_ty,
                            sym_table,
                            interner,
                            &fmt_buf_primary,
                        );
                        if (!ret_shape.ok_ty.isError() and ret_shape.ok_ty != ret_shape.resolved_ret_ty) {
                            alt_resolved_fmt = type_pool.formatTypeDisplay(
                                ret_shape.ok_ty,
                                sym_table,
                                interner,
                                &fmt_buf_alt,
                            );
                        }
                    }

                    const type_res_ctx = DocTypeResolutionContext{
                        .sym_table = sym_table,
                        .interner = interner,
                        .syntax_ctx = syntax_ctx,
                        .module_scope = module_scope,
                        .item_cst = item_cst,
                        .item_sym_idx = item_sym_idx,
                        .enclosing_container_cst = cont_meta.container_cst,
                        .enclosing_nominal_sym_idx = cont_meta.container_sym_idx,
                        .cst_sig_order = &cst_sig_order,
                    };
                    if (detectPostSigilRedundantType(
                        source,
                        line_zero,
                        ent,
                        eff_kind == .param,
                        written_ty,
                        resolved_fmt,
                        alt_resolved_fmt,
                        type_res_ctx,
                    )) |post_hit| {
                        const post_span = Span.init(file_id, post_hit.type_start_byte, post_hit.trim_end_byte);
                        var post_fixes: []const SuggestedFix = &.{};
                        if (!block.flags.has_u16_saturation) {
                            post_fixes = try makeSingleEditFix(
                                arena_alloc,
                                interner,
                                file_id,
                                post_hit.type_start_byte,
                                post_hit.trim_end_byte,
                                "",
                                "remove redundant post-sigil type annotation from docstring",
                            );
                        }
                        if (isRuleActiveAndUnsuppressed(
                            sup_table_opt,
                            eff_rules,
                            .redundant_doc_type,
                            post_span.start_byte,
                        )) {
                            try upsertEntryOverlay(allocator, &active_entry_overlays, .{
                                .entry_rel_idx = entry_rel,
                                .body_trim_start_byte = post_hit.trim_end_byte,
                            });
                        }
                        try pending_diags.append(allocator, .{
                            .code = .w0214_redundant_doc_type,
                            .rule_id = .redundant_doc_type,
                            .primary_span = post_span,
                            .message = try std.fmt.allocPrint(
                                arena_alloc,
                                "redundant type `{s}` repeated in docstring entry (`redundant-doc-type`)",
                                .{post_hit.matched_type_text},
                            ),
                            .labels = try makeSinglePrimaryLabel(
                                arena_alloc,
                                post_span,
                                "omit repeated type; the item signature is the single source of truth",
                            ),
                            .suggestions = post_fixes,
                            .foldable_into_w0215 = (post_fixes.len > 0),
                        });
                    }
                }
            }

            // [3.C.5] Rules `W0418` (`unknown-doc-error-variant`) and `W0214` outer error prefix:
            if (eff_kind == .error_variant and target_name.len > 0 and !collected_err_variants.is_generic_or_unresolved) {
                const first_l = block_lines[@min(@as(usize, ent.first_line_rel), block_lines.len - 1)];
                const last_l = block_lines[
                    @min(
                        @as(usize, ent.first_line_rel) + @max(@as(usize, ent.entry_line_count), 1) - 1,
                        block_lines.len - 1,
                    )
                ];
                const eb_range = [2]u32{ first_l.raw_start_byte, last_l.contentEndByte() };
                try err_byte_ranges.append(allocator, eb_range);

                if (resolveDocErrorVariantPath(&collected_err_variants, target_name)) |resolved_err| {
                    var eff_ord_key: ?u32 = resolved_err.order_key;
                    if (resolved_err.is_redundant_outer_prefix) {
                        var pref_fixes: []const SuggestedFix = &.{};
                        if (!block.flags.has_u16_saturation) {
                            pref_fixes = try makeSingleEditFix(
                                arena_alloc,
                                interner,
                                file_id,
                                ent.name_start_byte,
                                ent.name_start_byte + ent.name_byte_len,
                                resolved_err.canonical_name,
                                try std.fmt.allocPrint(
                                    arena_alloc,
                                    "strip redundant `{s}.` error enum prefix",
                                    .{collected_err_variants.outer_enum_name},
                                ),
                            );
                        }
                        if (isRuleActiveAndUnsuppressed(
                            sup_table_opt,
                            eff_rules,
                            .redundant_doc_type,
                            name_span.start_byte,
                        )) {
                            try upsertEntryOverlay(allocator, &active_entry_overlays, .{
                                .entry_rel_idx = entry_rel,
                                .override_name = resolved_err.canonical_name,
                                .error_variant_order_key = resolved_err.order_key,
                            });
                        } else {
                            try upsertEntryOverlay(allocator, &active_entry_overlays, .{
                                .entry_rel_idx = entry_rel,
                                .error_variant_order_key = resolved_err.order_key,
                            });
                        }
                        try pending_diags.append(allocator, .{
                            .code = .w0214_redundant_doc_type,
                            .rule_id = .redundant_doc_type,
                            .primary_span = name_span,
                            .message = try std.fmt.allocPrint(
                                arena_alloc,
                                "redundant outer error enum prefix `{s}.` on `! {s}:` (`redundant-doc-type`)",
                                .{ collected_err_variants.outer_enum_name, target_name },
                            ),
                            .labels = try makeSinglePrimaryLabel(
                                arena_alloc,
                                name_span,
                                try std.fmt.allocPrint(
                                    arena_alloc,
                                    "write `! {s}:` directly because the return error type is already `{s}`",
                                    .{ resolved_err.canonical_name, collected_err_variants.outer_enum_name },
                                ),
                            ),
                            .suggestions = pref_fixes,
                            .foldable_into_w0215 = (pref_fixes.len > 0),
                            .foldable_into_w0419 = (pref_fixes.len > 0),
                        });
                    } else {
                        try upsertEntryOverlay(allocator, &active_entry_overlays, .{
                            .entry_rel_idx = entry_rel,
                            .error_variant_order_key = resolved_err.order_key,
                        });
                    }
                    _ = &eff_ord_key;
                    try err_items.append(allocator, .{
                        .entry_rel_idx = entry_rel,
                        .entry = ent,
                        .order_key = resolved_err.order_key,
                        .raw_range = eb_range,
                    });
                } else {
                    // Unresolved `! Variant:` -> `W0418` with Jaro–Winkler `>= 0.88` auto-fix:
                    var best_variant_replacement: ?[]const u8 = null;
                    var best_order_key: ?u32 = null;

                    if (std.mem.lastIndexOfScalar(u8, target_name, '.')) |dot_idx| {
                        const raw_outer_q = target_name[0..dot_idx];
                        const leaf_q = target_name[dot_idx + 1 ..];
                        const outer_enum_prefix_stripped = if (collected_err_variants.outer_enum_name.len > 0 and
                            !collected_err_variants.has_literal_self_named_variant and
                            raw_outer_q.len > collected_err_variants.outer_enum_name.len + 1 and
                            std.mem.startsWith(u8, raw_outer_q, collected_err_variants.outer_enum_name) and
                            raw_outer_q[collected_err_variants.outer_enum_name.len] == '.')
                            raw_outer_q[collected_err_variants.outer_enum_name.len + 1 ..]
                        else
                            raw_outer_q;
                        const is_outer_self = collected_err_variants.outer_enum_name.len > 0 and
                            !collected_err_variants.has_literal_self_named_variant and
                            std.mem.eql(u8, raw_outer_q, collected_err_variants.outer_enum_name);

                        var matcher = JwBestMatcher{
                            .query = leaf_q,
                            .threshold = JW_PARAM_AND_VARIANT_THRESHOLD,
                        };
                        for (collected_err_variants.entries.items, 0..) |ev_item, ev_i| {
                            if (doc_err_flags[ev_i]) continue;
                            if (is_outer_self and ev_item.is_direct) {
                                matcher.consider(ev_item.variant_name);
                            } else if (!ev_item.is_direct and std.mem.eql(u8, ev_item.outer_name, outer_enum_prefix_stripped)) {
                                matcher.consider(ev_item.variant_name);
                            }
                        }
                        if (matcher.winner()) |won_leaf| {
                            best_variant_replacement = if (is_outer_self)
                                won_leaf
                            else
                                try std.fmt.allocPrint(arena_alloc, "{s}.{s}", .{ outer_enum_prefix_stripped, won_leaf });
                            if (resolveDocErrorVariantPath(&collected_err_variants, best_variant_replacement.?)) |rv| {
                                best_order_key = rv.order_key;
                            }
                        }
                    } else {
                        var matcher = JwBestMatcher{
                            .query = target_name,
                            .threshold = JW_PARAM_AND_VARIANT_THRESHOLD,
                        };
                        for (collected_err_variants.entries.items, 0..) |ev_item, ev_i| {
                            if (doc_err_flags[ev_i]) continue;
                            if (ev_item.is_direct or ev_item.is_unambiguous_unqualified) {
                                matcher.consider(ev_item.variant_name);
                            }
                        }
                        if (matcher.winner()) |won_var| {
                            best_variant_replacement = won_var;
                            if (resolveDocErrorVariantPath(&collected_err_variants, won_var)) |rv| {
                                best_order_key = rv.order_key;
                            }
                        }
                    }

                    var w0418_fixes: []const SuggestedFix = &.{};
                    var resolved_via_active_fix_key: ?u32 = null;
                    if (best_variant_replacement) |rep_var| {
                        if (!block.flags.has_u16_saturation) {
                            w0418_fixes = try makeSingleEditFix(
                                arena_alloc,
                                interner,
                                file_id,
                                ent.name_start_byte,
                                ent.name_start_byte + ent.name_byte_len,
                                rep_var,
                                try std.fmt.allocPrint(arena_alloc, "replace with error variant `{s}`", .{rep_var}),
                            );
                        }
                        if (isRuleActiveAndUnsuppressed(
                            sup_table_opt,
                            eff_rules,
                            .unknown_doc_error_variant,
                            name_span.start_byte,
                        )) {
                            resolved_via_active_fix_key = best_order_key;
                            try upsertEntryOverlay(allocator, &active_entry_overlays, .{
                                .entry_rel_idx = entry_rel,
                                .override_name = rep_var,
                                .error_variant_order_key = best_order_key,
                            });
                        }
                    }

                    const w0418_lbl = if (best_variant_replacement) |rv|
                        try std.fmt.allocPrint(arena_alloc, "unknown error variant `{s}`; did you mean `{s}`?", .{ target_name, rv })
                    else if (collected_err_variants.outer_enum_name.len > 0)
                        try std.fmt.allocPrint(
                            arena_alloc,
                            "`{s}` is not a variant or `@from` sub-variant of `{s}`",
                            .{ target_name, collected_err_variants.outer_enum_name },
                        )
                    else
                        try std.fmt.allocPrint(arena_alloc, "`{s}` is not a variant of the return error type", .{target_name});

                    try pending_diags.append(allocator, .{
                        .code = .w0418_unknown_doc_error_variant,
                        .rule_id = .unknown_doc_error_variant,
                        .primary_span = name_span,
                        .message = try std.fmt.allocPrint(
                            arena_alloc,
                            "docstring error variant `! {s}:` does not exist on the return error type (`unknown-doc-error-variant`)",
                            .{target_name},
                        ),
                        .labels = try makeSinglePrimaryLabel(arena_alloc, name_span, w0418_lbl),
                        .suggestions = w0418_fixes,
                        .foldable_into_w0215 = (w0418_fixes.len > 0),
                        .foldable_into_w0419 = (w0418_fixes.len > 0),
                    });

                    try err_items.append(allocator, .{
                        .entry_rel_idx = entry_rel,
                        .entry = ent,
                        .order_key = resolved_via_active_fix_key,
                        .raw_range = eb_range,
                    });
                }
            }
        }

        // [3.D] Rule `W0416` (`partial-doc-params`, Ruff `D417` zero-noise guard):
        if (is_callable) {
            var documented_val_count: usize = 0;
            for (doc_val_flags) |is_doc| {
                if (is_doc) documented_val_count += 1;
            }
            if (documented_val_count > 0) {
                var missing_names: std.ArrayListUnmanaged([]const u8) = .empty;
                defer missing_names.deinit(allocator);

                for (val_names, 0..) |v_name, v_i| {
                    if (doc_val_flags[v_i]) continue;
                    if (v_name.len == 0 or std.mem.startsWith(u8, v_name, "_") or std.mem.eql(u8, v_name, "self")) {
                        continue;
                    }
                    var is_caller_loc = false;
                    var is_variadic_p = false;
                    if (fn_param_specs.len > 0) {
                        for (fn_param_specs) |pspec| {
                            if (std.mem.eql(u8, pspec.name_text, v_name)) {
                                is_caller_loc = pspec.is_caller_location_default;
                                is_variadic_p = pspec.is_variadic;
                                break;
                            }
                        }
                    } else if (isCstParamCallerLocationOrVariadic(
                        source,
                        token_buffer,
                        cst_arena,
                        item_cst,
                        v_name,
                    )) {
                        is_caller_loc = true;
                    }
                    if (is_caller_loc or is_variadic_p) continue;
                    try missing_names.append(allocator, v_name);
                }

                if (missing_names.items.len > unknown_param_count) {
                    var list_buf: std.ArrayListUnmanaged(u8) = .empty;
                    for (missing_names.items, 0..) |m_name, m_i| {
                        if (m_i > 0) try list_buf.appendSlice(arena_alloc, ", ");
                        try list_buf.appendSlice(arena_alloc, "`: ");
                        try list_buf.appendSlice(arena_alloc, m_name);
                        try list_buf.appendSlice(arena_alloc, ":`");
                    }
                    const item_span = if (!item_sym_idx.isNone())
                        sym_table.getSymbol(item_sym_idx).decl_span
                    else
                        block_span;
                    try pending_diags.append(allocator, .{
                        .code = .w0416_partial_doc_params,
                        .rule_id = .partial_doc_params,
                        .primary_span = item_span,
                        .message = try std.fmt.allocPrint(
                            arena_alloc,
                            "partially documented parameter list; missing {s} (`partial-doc-params`)",
                            .{list_buf.items},
                        ),
                        .labels = try makeSinglePrimaryLabel(
                            arena_alloc,
                            item_span,
                            "document all non-`_` parameters or omit `: param:` entries for prose-only summary style",
                        ),
                    });
                }
            }
        }

        // [3.E] Rule `W0421` (`broken-doc-link`) across all `[SymbolPath]` links in `block`:
        const eff_link_scope: ScopeId = if (!item_sym_idx.isNone() and item_sym_idx.asInt() < sym_table.countSymbols()) blk_lscope: {
            const sym_scope = sym_table.getSymbol(item_sym_idx).scope_id;
            if (!sym_scope.isNone() and sym_scope.asInt() < scope_total) {
                const enc_mod = sym_table.scope_arena.getScope(sym_scope).enclosing_module;
                if (!enc_mod.isNone()) break :blk_lscope enc_mod;
            }
            break :blk_lscope module_scope;
        } else module_scope;
        try checkBlockDocLinks(
            arena_alloc,
            allocator,
            sym_table,
            type_pool,
            interner,
            syntax_ctx,
            parsed_doc_ast,
            block,
            item_cst,
            item_sym_idx,
            cont_meta.container_cst,
            cont_meta.container_sym_idx,
            eff_link_scope,
            sup_table_opt,
            eff_rules,
            err_byte_ranges.items,
            &pending_diags,
            &active_link_overlays,
            &touched_files,
            &inactive_cst_files,
        );

        // [3.F] Rule `W0419` (`unsorted-doc-error-variants`):
        var w0419_fires = false;
        var w0419_first_out_of_order_span = block_span;
        var all_err_have_order_key = err_items.items.len >= 2;
        if (!has_duplicate_error_variant and err_items.items.len >= 2) {
            var prev_resolved_key: ?u32 = null;
            for (err_items.items) |e_item| {
                if (e_item.order_key) |ord_k| {
                    if (prev_resolved_key) |prev_k| {
                        if (ord_k < prev_k and !w0419_fires) {
                            w0419_fires = true;
                            w0419_first_out_of_order_span = if (e_item.entry.name_byte_len > 0)
                                Span.init(
                                    file_id,
                                    e_item.entry.name_start_byte,
                                    e_item.entry.name_start_byte + e_item.entry.name_byte_len,
                                )
                            else
                                Span.init(file_id, e_item.entry.sigil_start_byte, e_item.entry.header_end_byte);
                        }
                    }
                    prev_resolved_key = ord_k;
                } else {
                    all_err_have_order_key = false;
                }
            }
        }

        // [3.G] Rule `W0215` (`non-canonical-doc-order`) and 1-pass fix fusion:
        const raw_block_slice = source[raw_range.start_byte..raw_range.end_byte];
        const pure_norm = try doc_ast.formatNormalizedDocBlock(
            allocator,
            source,
            token_buffer,
            cst_arena,
            parsed_doc_ast,
            block_id,
            .{},
        );
        defer allocator.free(pure_norm);

        const w0215_fires = !std.mem.eql(u8, pure_norm, raw_block_slice);
        const w0215_will_patch = w0215_fires and
            !block.flags.has_u16_saturation and
            isRuleActiveAndUnsuppressed(
                sup_table_opt,
                eff_rules,
                .non_canonical_doc_order,
                block_span.start_byte,
            );

        // Only fold `W0419`'s error-variant permutation into `W0215` when `W0419` itself is active & unsuppressed:
        const w0419_is_active = w0419_fires and
            isRuleActiveAndUnsuppressed(
                sup_table_opt,
                eff_rules,
                .unsorted_doc_error_variants,
                w0419_first_out_of_order_span.start_byte,
            );
        if (!w0419_is_active) {
            for (active_entry_overlays.items) |*ov| {
                ov.error_variant_order_key = null;
            }
        }

        var w0419_standalone_fixes: []const SuggestedFix = &.{};
        var w0419_will_patch = false;
        if (w0419_fires and !w0215_will_patch and w0419_is_active and
            all_err_have_order_key and !block.flags.has_u16_saturation and
            !block.flags.has_trailing_check_directive)
        {
            var err_rel_indices = try allocator.alloc(u16, err_items.items.len);
            defer allocator.free(err_rel_indices);
            var err_entries_slice = try allocator.alloc(doc_ast.DocEntry, err_items.items.len);
            defer allocator.free(err_entries_slice);
            var err_keys_slice = try allocator.alloc(u32, err_items.items.len);
            defer allocator.free(err_keys_slice);

            for (err_items.items, 0..) |ei, idx| {
                err_rel_indices[idx] = ei.entry_rel_idx;
                err_entries_slice[idx] = ei.entry;
                err_keys_slice[idx] = ei.order_key.?;
            }
            w0419_standalone_fixes = try buildStandaloneW0419PermutationFix(
                arena_alloc,
                interner,
                file_id,
                source,
                block_lines,
                err_rel_indices,
                err_entries_slice,
                err_keys_slice,
                active_entry_overlays.items,
                active_link_overlays.items,
            );
            w0419_will_patch = w0419_standalone_fixes.len > 0;
        }

        if (w0419_fires) {
            try pending_diags.append(allocator, .{
                .code = .w0419_unsorted_doc_error_variants,
                .rule_id = .unsorted_doc_error_variants,
                .primary_span = w0419_first_out_of_order_span,
                .message = "`! Variant:` entries are not sorted in error enum declaration order (`unsorted-doc-error-variants`)",
                .labels = try makeSinglePrimaryLabel(
                    arena_alloc,
                    w0419_first_out_of_order_span,
                    "out of declaration order relative to preceding `!` entry",
                ),
                .suggestions = if (w0215_will_patch) &.{} else w0419_standalone_fixes,
                .foldable_into_w0215 = false,
            });
        }

        // Emit all pending block diagnostics, stripping folded `suggestions` when `W0215` or `W0419` fused them
        // (and suppressing `W0421` fixes that overlap an active standalone `W0214` post-sigil type deletion):
        for (pending_diags.items) |pd| {
            var omit_folded = (w0215_will_patch and pd.foldable_into_w0215) or
                (w0419_will_patch and pd.foldable_into_w0419);
            if (!omit_folded and pd.code == .w0421_broken_doc_link and pd.suggestions.len > 0) {
                for (pending_diags.items) |other_pd| {
                    if (other_pd.code != .w0214_redundant_doc_type or other_pd.suggestions.len == 0) continue;
                    if ((w0215_will_patch and other_pd.foldable_into_w0215) or
                        (w0419_will_patch and other_pd.foldable_into_w0419))
                    {
                        continue;
                    }
                    for (other_pd.suggestions) |sug| {
                        for (sug.edits) |ed| {
                            if (pd.primary_span.start_byte < ed.end_byte and ed.start_byte < pd.primary_span.end_byte) {
                                omit_folded = true;
                                break;
                            }
                        }
                        if (omit_folded) break;
                    }
                    if (omit_folded) break;
                }
            }
            try sink.emit(.{
                .code = pd.code,
                .severity = .warning,
                .primary_span = pd.primary_span,
                .message = pd.message,
                .labels = pd.labels,
                .notes = pd.notes,
                .suggestions = if (omit_folded) &.{} else pd.suggestions,
            });
        }

        if (w0215_fires) {
            var w0215_fixes: []const SuggestedFix = &.{};
            if (!block.flags.has_u16_saturation) {
                const fused_norm = if (w0215_will_patch and
                    (active_entry_overlays.items.len > 0 or active_link_overlays.items.len > 0))
                    try doc_ast.formatNormalizedDocBlock(
                        allocator,
                        source,
                        token_buffer,
                        cst_arena,
                        parsed_doc_ast,
                        block_id,
                        .{
                            .entry_overlays = active_entry_overlays.items,
                            .link_overlays = active_link_overlays.items,
                        },
                    )
                else
                    null;
                defer if (fused_norm) |buf| allocator.free(buf);

                const replacement_block = fused_norm orelse pure_norm;
                w0215_fixes = try makeSingleEditFix(
                    arena_alloc,
                    interner,
                    file_id,
                    raw_range.start_byte,
                    raw_range.end_byte,
                    replacement_block,
                    "format `/|` docstring block into canonical section, parameter, and wrapping order",
                );
            }

            try sink.emit(.{
                .code = .w0215_non_canonical_doc_order,
                .severity = .warning,
                .primary_span = block_span,
                .message = "docstring `/|` block violates canonical section order, sigil spelling, or 150-column " ++
                    "entry wrapping (`non-canonical-doc-order`)",
                .labels = try makeSinglePrimaryLabel(
                    arena_alloc,
                    block_span,
                    "expected Summary -> Details -> blank `/|` -> `: param:` -> `=` -> `!` -> `?` -> `unsafe:`",
                ),
                .suggestions = w0215_fixes,
            });
        }
    }

    // [4] Sort touched cross-file `FileId`s deterministically and compute `output_fingerprint`:
    const fileIdAsc = struct {
        /// Orders touched `FileId` handles in ascending numeric order.
        fn lessThan(_: void, lhs: FileId, rhs: FileId) bool {
            return lhs.asInt() < rhs.asInt();
        }
    }.lessThan;
    std.mem.sort(FileId, touched_files.items, {}, fileIdAsc);
    std.mem.sort(FileId, inactive_cst_files.items, {}, fileIdAsc);

    const owned_touched: []FileId = if (touched_files.items.len > 0)
        try allocator.dupe(FileId, touched_files.items)
    else
        &.{};
    errdefer if (owned_touched.len > 0) allocator.free(owned_touched);

    const owned_inactive_cst: []FileId = if (inactive_cst_files.items.len > 0)
        try allocator.dupe(FileId, inactive_cst_files.items)
    else
        &.{};
    errdefer if (owned_inactive_cst.len > 0) allocator.free(owned_inactive_cst);

    var fp_hasher = query_db.StructuralHasher.init();
    fp_hasher.updateU32(file_id.asInt());
    fp_hasher.updateU32(@intCast(owned_touched.len));
    for (owned_touched) |tfid| fp_hasher.updateU32(tfid.asInt());
    fp_hasher.updateU32(@intCast(owned_inactive_cst.len));
    for (owned_inactive_cst) |cfid| fp_hasher.updateU32(cfid.asInt());
    fp_hasher.updateU32(@intCast(sink.diagnostics.items.len));
    for (sink.diagnostics.items) |diag_item| {
        fp_hasher.updateU16(diag_item.code.asInt());
        fp_hasher.updateU32(diag_item.primary_span.start_byte);
        fp_hasher.updateU32(diag_item.primary_span.end_byte);
        fp_hasher.updateBytes(diag_item.message);
        fp_hasher.updateU32(@intCast(diag_item.suggestions.len));
        for (diag_item.suggestions) |sug| {
            fp_hasher.updateU32(@intCast(sug.edits.len));
            for (sug.edits) |ed| {
                fp_hasher.updateU32(ed.start_byte);
                fp_hasher.updateU32(ed.end_byte);
                fp_hasher.updateBytes(interner.get(ed.replacement_id));
            }
        }
    }

    return .{
        .allocator = allocator,
        .file_id = file_id,
        .diagnostics = sink,
        .touched_files = owned_touched,
        .inactive_cst_files = owned_inactive_cst,
        .output_fingerprint = fp_hasher.final(),
    };
}

// ---------------------------------------- TESTS ----------------------------------------

test "test_doc_check_jaro_winkler_and_type_syntax_classifier" {
    try std.testing.expectApproxEqAbs(@as(f64, 1.0), jaroWinklerSimilarity("capacity", "capacity"), 1e-9);
    try std.testing.expect(jaroWinklerSimilarity("capactiy", "capacity") >= 0.90);
    try std.testing.expect(jaroWinklerSimilarity("foo", "completely_different") < 0.60);

    var matcher = JwBestMatcher{
        .query = "capactiy",
        .threshold = JW_PARAM_AND_VARIANT_THRESHOLD,
    };
    matcher.consider("capacity");
    matcher.consider("alignment");
    try std.testing.expectEqualStrings("capacity", matcher.winner().?);

    // Unambiguous CoreX types match, plain capitalized English prose words (`Empty?`, `Ready?`) and bare `[Link]` do NOT:
    try std.testing.expect(isUnambiguousCorexTypeSyntax("usize"));
    try std.testing.expect(isUnambiguousCorexTypeSyntax("&[u8]"));
    try std.testing.expect(isUnambiguousCorexTypeSyntax("&mut [u8]"));
    try std.testing.expect(isUnambiguousCorexTypeSyntax("&[Token]"));
    try std.testing.expect(isUnambiguousCorexTypeSyntax("[u8; 16]"));
    try std.testing.expect(isUnambiguousCorexTypeSyntax("Vec[Token]"));
    try std.testing.expect(isUnambiguousCorexTypeSyntax("u32?"));
    try std.testing.expect(isUnambiguousCorexTypeSyntax("Option?"));
    try std.testing.expect(isUnambiguousCorexTypeSyntax("u32!Unsigned"));
    try std.testing.expect(!isUnambiguousCorexTypeSyntax("Empty?"));
    try std.testing.expect(!isUnambiguousCorexTypeSyntax("Ready?"));
    try std.testing.expect(!isUnambiguousCorexTypeSyntax("u32!UnknownProseWord"));
    try std.testing.expect(!isUnambiguousCorexTypeSyntax("[Token]"));
    try std.testing.expect(!isUnambiguousCorexTypeSyntax("Note"));
    try std.testing.expect(!isUnambiguousCorexTypeSyntax("Warning"));
    try std.testing.expect(!isUnambiguousCorexTypeSyntax("Returns"));
}
