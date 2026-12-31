//! Sub-5 ms CLI Symbol, Inline Error-Set & Contract Introspection Engine (`corex doc`)
//!
//! Implements `ADR-28B` and `ADR-28C`: stack-only `< 35 µs` `corex doc --llm-guide` raw-DEFLATE
//! inflation, `< 1 ms` `.cxd` binary sidecar queries (`PkgCache`), `< 4 ms` `LosslessCstArena`
//! `subtree_size` body-skipping workspace queries with single-`DefId` `FnRegionSummary` SAST
//! projection, 1-turn inline `T!E` / `T?!E` / `Future[T!E]` error-variant expansion, Jaro–Winkler
//! `E0021` typo suggestions, and `pretty` / `md` / `json` (`cx-api-docs.json`) renderers.
//!
//! Preserves strict `<= 32 MiB` `.cxd` validation, `MAX_INLINE_ERR_VARIANTS = 16` cycle-safe `@from`
//! expansion, and `core/*` namespace gating behind `--internal-core`.

const std = @import("std");
const mem_foundation = @import("mem_foundation.zig");
const vfs_sourcemap = @import("vfs_sourcemap.zig");
const syntax_arenas = @import("syntax_arenas.zig");
const parser = @import("parser.zig");
const doc_ast = @import("doc_ast.zig");
const symbol_resolver = @import("symbol_resolver.zig");
const type_system = @import("type_system.zig");
const query_db = @import("query_db.zig");
const mir_sast = @import("mir_sast.zig");
const pkg_manifest = @import("pkg_manifest.zig");
const pkg_cache = @import("pkg_cache.zig");
const pkg_cxd_seam = @import("pkg_cxd_seam.zig");
const codegen_abi = @import("codegen_abi.zig");
const diagnostic = @import("diag/diagnostic.zig");
const json_renderer = @import("diag/json_renderer.zig");
const renderer = @import("diag/renderer.zig");
const style = @import("cli/style.zig");

const FileId = mem_foundation.FileId;
const Span = mem_foundation.Span;
const BumpArena = mem_foundation.BumpArena;
const StringInterner = mem_foundation.StringInterner;
const TokenIndex = mem_foundation.TokenIndex;
const CstNodeIndex = mem_foundation.CstNodeIndex;
const TokenKind = syntax_arenas.TokenKind;
const CstNodeKind = syntax_arenas.CstNodeKind;
const TokenBuffer = syntax_arenas.TokenBuffer;
const LosslessCstArena = syntax_arenas.LosslessCstArena;
const AstArena = syntax_arenas.AstArena;
const DocAst = doc_ast.DocAst;
const DocBlock = doc_ast.DocBlock;
const DocBlockId = doc_ast.DocBlockId;
const VfsSourceMap = vfs_sourcemap.VfsSourceMap;
const LineIndex = vfs_sourcemap.LineIndex;
const EffectCapabilityMask = mir_sast.EffectCapabilityMask;
const FnContractScratchMask = mir_sast.FnContractScratchMask;
const FnRegionSummary = mir_sast.FnRegionSummary;
const CxdView = pkg_cxd_seam.CxdView;
const CxdBuilder = pkg_cxd_seam.CxdBuilder;
const CxdSymbolKind = pkg_cxd_seam.CxdSymbolKind;
const CxdSymbolRecord = pkg_cxd_seam.CxdSymbolRecord;
const CxdDocEntryKind = pkg_cxd_seam.CxdDocEntryKind;
const CxdDocEntryInput = pkg_cxd_seam.CxdDocEntryInput;
const CxdParamZone = pkg_cxd_seam.CxdParamZone;
const CxdParamPassMode = pkg_cxd_seam.CxdParamPassMode;
const CxdParamMeta = pkg_cxd_seam.CxdParamMeta;
const CxdErrorVariantInput = pkg_cxd_seam.CxdErrorVariantInput;
const DiagnosticCode = diagnostic.DiagnosticCode;
const DiagnosticSink = diagnostic.DiagnosticSink;
const DiagnosticRenderer = renderer.DiagnosticRenderer;
const writeJsonString = json_renderer.writeJsonString;
const Glyphs = style.Glyphs;
const StyleConfig = style.StyleConfig;

// ---------------------------------------- TYPES ----------------------------------------

// ------------------- CLI Flags & Wire Modes -------------------

/// Output rendering format accepted by `corex doc --format=<fmt>`.
pub const DocOutputFormat = enum(u8) {
    /// Human-centric monochrome Unicode + ANSI rounded card (`0`, default).
    pretty = 0,
    /// Clean GitHub-Flavored Markdown for LLM prompts and static `.md` mirrors (`1`).
    md = 1,
    /// Machine-readable JSON v1 object or full `cx-api-docs.json` corpus (`2`).
    json = 2,

    /// Parses `"pretty"`, `"md"`, `"markdown"`, or `"json"` into a `DocOutputFormat`.
    pub fn parse(raw_val: []const u8) ?DocOutputFormat {
        if (std.mem.eql(u8, raw_val, "pretty")) return .pretty;
        if (std.mem.eql(u8, raw_val, "md") or std.mem.eql(u8, raw_val, "markdown")) return .md;
        if (std.mem.eql(u8, raw_val, "json")) return .json;
        return null;
    }

    /// Returns the canonical lowercase CLI token for `self`.
    pub fn asStr(self: DocOutputFormat) []const u8 {
        return switch (self) {
            .pretty => "pretty",
            .md => "md",
            .json => "json",
        };
    }
};

/// Subcommand-specific CLI option identifiers for `corex doc` (`DOC_FLAGS`).
pub const DocFlagId = enum(u8) {
    /// `--format=<fmt>` – select `pretty`, `md`, or `json` output (`0`).
    format = 0,
    /// `--internal-core` – expose internal `core/*` compiler kernel symbols (`1`).
    internal_core = 1,
    /// `--llm-guide` – print the embedded CoreX v1.0 LLM & Agent reference guide (`2`).
    llm_guide = 2,
    /// `--out=<path>` / `-o` – write output atomically to `<path>` (`3`).
    out = 3,
    /// `--pkg=<dep>` – query a specific workspace or locked dependency package (`4`).
    pkg = 4,
    /// `--search=<query>` – fuzzy/substring search across symbol names and summaries (`5`).
    search = 5,
    /// `--signatures[=<mod>]` – render compact `1`-line module signature surface (`6`).
    signatures = 6,
};

/// Static metadata entry in `DOC_FLAGS` driving both CLI flag parsing and `corex doc --help`.
pub const DocFlagDescriptor = struct {
    /// Strongly typed `corex doc` flag enum tag.
    id: DocFlagId,
    /// Optional single-letter short flag alias (e.g., `"-o"`).
    short_flag: ?[]const u8 = null,
    /// Canonical long flag token (e.g., `"--llm-guide"`).
    long_flag: []const u8,
    /// Optional value placeholder suffix (e.g., `"=<fmt>"`).
    value_suffix: ?[]const u8 = null,
    /// Concise one-line summary displayed in `corex doc --help`.
    summary: []const u8,
};

/// Parsed options governing a `corex doc` CLI invocation.
pub const DocCommandOptions = struct {
    /// Optional target `<symbol>`, `<module>`, or search string.
    query_arg: ?[]const u8 = null,
    /// Optional `--pkg <dep>` dependency selector.
    pkg_name: ?[]const u8 = null,
    /// Optional `--out <path>` / `-o <path>` atomic output destination.
    out_path: ?[]const u8 = null,
    /// Output format (`pretty`, `md`, or `json`).
    format: DocOutputFormat = .pretty,
    /// `true` when `--llm-guide` was requested.
    is_llm_guide: bool = false,
    /// `true` when `--signatures` was requested.
    is_signatures_mode: bool = false,
    /// `true` when `--search` was requested.
    is_search_mode: bool = false,
    /// `true` when `--internal-core` permits `core/*` symbol queries.
    allow_internal_core: bool = false,
    /// Toolchain version string mixed into the stdlib `.cxd` cache digest.
    corex_version: []const u8 = "0.1.0-dev",
    /// Active terminal ANSI/monochrome styling policy.
    style_config: StyleConfig = StyleConfig.MONOCHROME,
};

// ---------------- Query Resolution & Rendering ----------------

/// Logical package namespace targeted by a normalized `corex doc` symbol or module query.
pub const DocQueryNamespace = enum(u8) {
    /// Public `cx` / `cx/*` standard library namespace (`0`).
    stdlib_cx = 0,
    /// Internal `core` / `core/*` kernel namespace gated behind `--internal-core` (`1`).
    internal_core = 1,
    /// Explicit `--pkg <dep>` or `pkg/…` package target (`2`).
    external_or_root_pkg = 2,
    /// Local workspace source module (`./mod`, `src/mod.cx`, or bare local symbol, `3`).
    workspace_local = 3,
};

/// Canonicalized slash+dot `corex doc` query decomposed into module stem and symbol tail.
pub const NormalizedDocQuery = struct {
    /// Target namespace classification.
    namespace: DocQueryNamespace,
    /// Canonical FQN (`"cx/fs.File.open"`, `"cx/fs.write_atomic"`, `"cx/fs"`, `"net.Parser"`).
    canonical_fqn: []u8,
    /// Slash-separated module stem (`"cx/fs"`, `"cx/test/fuzz"`, `"net"`).
    module_stem: []u8,
    /// Dot-separated item/member tail inside `module_stem` (`"File.open"`, `"write_atomic"`, `""`).
    symbol_tail: []u8,

    /// Releases owned query strings back to `allocator`.
    pub fn deinit(self: *NormalizedDocQuery, allocator: std.mem.Allocator) void {
        allocator.free(self.canonical_fqn);
        allocator.free(self.module_stem);
        allocator.free(self.symbol_tail);
        self.* = undefined;
    }
};

/// Flattened inline-expanded `T!E` error variant row ready for `pretty`, `md`, or `json` emission.
pub const ExpandedErrorVariant = struct {
    /// Qualified or unqualified variant label (`"NotFound"`, `"Io.NotFound"`, `"Fs"`).
    variant_label: []u8,
    /// Optional payload type text (`"i32"`, `"FsError"`, or `""` for unit variants).
    payload_ty: []const u8,
    /// Merged callable `/| ! Variant:` override or enum variant `/|` declaration docstring.
    doc_text: []const u8,
};

/// Result of 1-turn inline `T!E` / `T?!E` / `Future[T!E]` error-variant expansion (`<= 16` items).
pub const InlineErrorExpansion = struct {
    /// Resolved error type display FQN (e.g., `"cx/io.IoError"`, `"SaveError"`).
    error_type_label: []const u8 = "",
    /// Up to `MAX_INLINE_ERR_VARIANTS` (`16`) expanded variants in declaration order.
    variants: std.ArrayListUnmanaged(ExpandedErrorVariant) = .empty,
    /// Number of additional variants omitted beyond `MAX_INLINE_ERR_VARIANTS`.
    overflow_count: usize = 0,

    /// Releases owned `variant_label` strings and list storage.
    pub fn deinit(self: *InlineErrorExpansion, allocator: std.mem.Allocator) void {
        for (self.variants.items) |item| {
            allocator.free(item.variant_label);
        }
        self.variants.deinit(allocator);
        self.* = undefined;
    }
};

/// Ranked typo suggestion candidate produced by Jaro–Winkler similarity scoring (`>= 0.78`).
const RankedSuggestion = struct {
    /// Borrowed canonical FQN string from a loaded `CxdView`.
    fqn: []const u8,
    /// Jaro–Winkler similarity score in `[0.78, 1.0]`.
    score: f64,
};

/// Loaded `.cxd` buffer paired with its validated zero-copy `CxdView` and ownership handle.
const LoadedCxdBundle = struct {
    /// Validated zero-copy view over the `.cxd` tables.
    view: CxdView,
    /// Heap-allocated 8-byte-aligned buffer backing `view`.
    owned_bytes: ?[]align(8) u8 = null,

    /// Releases `owned_bytes` if non-null.
    fn deinit(self: *LoadedCxdBundle, allocator: std.mem.Allocator) void {
        if (self.owned_bytes) |buf| {
            allocator.free(buf);
        }
        self.* = undefined;
    }
};

// --------------------------------------- CONSTS ----------------------------------------

/// Build-time raw-DEFLATE `.rodata` blob of `docs/llm_guide.md` (`<= 4,096 B`, `ADR-28C`).
pub const EMBEDDED_LLM_GUIDE_DEFLATE: []const u8 = @embedFile("llm_guide.deflate");

/// Maximum inline-expanded `T!E` error variants rendered on a single callable card (`ADR-28B`).
pub const MAX_INLINE_ERR_VARIANTS: usize = 16;

/// Maximum recursive `@from` / `@derive(From)` error-enum unwrapping depth (`ADR-28B`).
pub const MAX_ERROR_FROM_DEPTH: u8 = 2;

/// Maximum dot- or slash-separated segments accepted in a single `corex doc` symbol/module query.
pub const MAX_DOC_QUERY_SEGMENTS: usize = 12;

/// Hard upper bound on `.cx` files indexed from a single workspace or dependency package (`AGENTS.md` §2).
pub const MAX_DOC_PACKAGE_FILES: usize = 4096;

/// Hard upper bound (`128 MiB`) on cumulative `.cx` source bytes indexed across a single package (`AGENTS.md` §2).
pub const MAX_DOC_PACKAGE_TOTAL_BYTES: usize = 128 * 1024 * 1024;

/// Maximum sibling workspace `.cx` files lazily indexed for cross-file `T!E` inline error expansion.
const MAX_WORKSPACE_SIBLING_ERROR_FILES: usize = 8;

/// Minimum Jaro–Winkler similarity threshold (`0.78`) required for `E0021` `"did you mean"` hints.
pub const JARO_WINKLER_MIN_SCORE: f64 = 0.78;

/// Maximum Jaro–Winkler `"did you mean"` symbol suggestions attached to `E0021`.
pub const MAX_SUGGESTION_HINTS: usize = 3;

/// Maximum signature preview rows emitted by `corex doc --signatures` in human `pretty` mode before summary.
const MAX_PRETTY_SIGNATURE_ROWS: usize = 128;

/// Maximum search hits emitted by `corex doc --search` in a single invocation.
const MAX_SEARCH_RESULTS: usize = 40;

/// Schema domain tag mixed into the stdlib `.cxd` `BLAKE3` cache key.
const STDLIB_CXD_CACHE_DOMAIN: []const u8 = "corex.stdlib.cxd.v8.2026";

/// Canonical `corex doc` flag table sorted alphabetically by `long_flag`.
pub const DOC_FLAGS = [_]DocFlagDescriptor{
    .{
        .id = .format,
        .long_flag = "--format",
        .value_suffix = "=<fmt>",
        .summary = "Select output format: `pretty` (default), `md`, or `json`",
    },
    .{
        .id = .internal_core,
        .long_flag = "--internal-core",
        .summary = "Permit querying internal `core/*` compiler kernel modules and symbols",
    },
    .{
        .id = .llm_guide,
        .long_flag = "--llm-guide",
        .summary = "Print the embedded CoreX v1.0 LLM & Agent reference guide (`0` heap allocs)",
    },
    .{
        .id = .out,
        .short_flag = "-o",
        .long_flag = "--out",
        .value_suffix = "=<path>",
        .summary = "Write rendered documentation output atomically to `<path>`",
    },
    .{
        .id = .pkg,
        .long_flag = "--pkg",
        .value_suffix = "=<dep>",
        .summary = "Resolve symbol or module queries inside dependency package `<dep>`",
    },
    .{
        .id = .search,
        .long_flag = "--search",
        .value_suffix = "=<query>",
        .summary = "Search exported symbols and `/|` summaries matching `<query>`",
    },
    .{
        .id = .signatures,
        .long_flag = "--signatures",
        .value_suffix = "[=<mod>]",
        .summary = "Render compact 1-line public signature surface for `<mod>`",
    },
};

/// Canonical capability display order matching `DR-17` and `lsp_server.zig`.
const CAPABILITY_LABELS = [_]struct {
    /// Single capability bit inside `EffectCapabilityMask`.
    bit: u16,
    /// Canonical lowercase capability token.
    label: []const u8,
}{
    .{ .bit = 1 << 0, .label = "fs" },
    .{ .bit = 1 << 1, .label = "net" },
    .{ .bit = 1 << 2, .label = "env" },
    .{ .bit = 1 << 3, .label = "process" },
    .{ .bit = 1 << 4, .label = "ffi" },
    .{ .bit = 1 << 5, .label = "unsafe_op" },
    .{ .bit = 1 << 6, .label = "alloc" },
    .{ .bit = 1 << 7, .label = "may_panic" },
    .{ .bit = 1 << 8, .label = "clock" },
    .{ .bit = 1 << 9, .label = "entropy" },
    .{ .bit = 1 << 10, .label = "blocking_sync" },
    .{ .bit = 1 << 11, .label = "indirect_opaque" },
};

/// $O(1)$ lookup map of all canonical `cx/*` and `core/*` module stems (including `cx` re-exports of `core/*`).
const KNOWN_STD_MODULE_MAP = std.StaticStringMap(void).initComptime(.{
    .{ "core", {} },
    .{ "core/async", {} },
    .{ "core/atomic", {} },
    .{ "core/ffi", {} },
    .{ "core/mem", {} },
    .{ "core/panic", {} },
    .{ "core/primitives", {} },
    .{ "core/runtime", {} },
    .{ "core/simd", {} },
    .{ "core/sys", {} },
    .{ "core/sys/linux", {} },
    .{ "core/sys/macos", {} },
    .{ "core/sys/wasi", {} },
    .{ "core/sys/windows", {} },
    .{ "cx", {} },
    .{ "cx/ansi", {} },
    .{ "cx/async", {} },
    .{ "cx/atomic", {} },
    .{ "cx/bench", {} },
    .{ "cx/cli", {} },
    .{ "cx/cli/glyphs", {} },
    .{ "cx/col", {} },
    .{ "cx/color", {} },
    .{ "cx/crypto", {} },
    .{ "cx/crypto/aes128_gcm", {} },
    .{ "cx/crypto/blake3", {} },
    .{ "cx/crypto/chacha20_poly1305", {} },
    .{ "cx/crypto/csprng", {} },
    .{ "cx/crypto/ed25519", {} },
    .{ "cx/crypto/merkle", {} },
    .{ "cx/crypto/p256", {} },
    .{ "cx/crypto/sha256", {} },
    .{ "cx/crypto/sha512", {} },
    .{ "cx/crypto/tls_sig", {} },
    .{ "cx/crypto/wyhash", {} },
    .{ "cx/crypto/x25519", {} },
    .{ "cx/diff", {} },
    .{ "cx/encoding", {} },
    .{ "cx/env", {} },
    .{ "cx/ffi", {} },
    .{ "cx/fs", {} },
    .{ "cx/http", {} },
    .{ "cx/io", {} },
    .{ "cx/math", {} },
    .{ "cx/mem", {} },
    .{ "cx/net", {} },
    .{ "cx/path", {} },
    .{ "cx/process", {} },
    .{ "cx/runtime", {} },
    .{ "cx/serde", {} },
    .{ "cx/serde/bin", {} },
    .{ "cx/serde/json", {} },
    .{ "cx/serde/toml", {} },
    .{ "cx/simd", {} },
    .{ "cx/str", {} },
    .{ "cx/sync", {} },
    .{ "cx/sync/futex", {} },
    .{ "cx/sys", {} },
    .{ "cx/test", {} },
    .{ "cx/test/fuzz", {} },
    .{ "cx/test/sim", {} },
    .{ "cx/time", {} },
    .{ "cx/uri", {} },
});

/// $O(1)$ map from well-known stdlib error type short names to canonical FQNs for cross-module `T!E` resolution.
const WELL_KNOWN_STD_ERROR_MAP = std.StaticStringMap([]const u8).initComptime(.{
    .{ "AllocError", "cx/mem.AllocError" },
    .{ "Base64Error", "cx/encoding.Base64Error" },
    .{ "CliError", "cx/cli.CliError" },
    .{ "CryptoError", "cx/crypto.CryptoError" },
    .{ "EnvError", "cx/env.EnvError" },
    .{ "FmtError", "cx.FmtError" },
    .{ "FsError", "cx/fs.FsError" },
    .{ "GlobError", "cx/path.GlobError" },
    .{ "HexColorError", "cx/color.HexColorError" },
    .{ "HexError", "cx/encoding.HexError" },
    .{ "HttpError", "cx/http.HttpError" },
    .{ "IoError", "cx/io.IoError" },
    .{ "IoErrorKind", "cx/io.IoErrorKind" },
    .{ "JsonError", "cx/serde/json.JsonError" },
    .{ "NetError", "cx/net.NetError" },
    .{ "Osc52Error", "cx/ansi.Osc52Error" },
    .{ "ParseFloatError", "cx/str.ParseFloatError" },
    .{ "ParseIntError", "cx/str.ParseIntError" },
    .{ "ProcessError", "cx/process.ProcessError" },
    .{ "PromptError", "cx/cli.PromptError" },
    .{ "SerdeError", "cx/serde.SerdeError" },
    .{ "TimeParseError", "cx/time.TimeParseError" },
    .{ "TimeoutError", "cx/async.TimeoutError" },
    .{ "TomlError", "cx/serde/toml.TomlError" },
    .{ "UriError", "cx/uri.UriError" },
    .{ "Utf8Error", "cx/str.Utf8Error" },
});

/// $O(1)$ map from `core/*.cx` source paths to public `cx/*` re-export module FQNs in `stdlib/cx/lib.cx`.
const CORE_REEXPORTED_AS_CX_MAP = std.StaticStringMap([]const u8).initComptime(.{
    .{ "core/atomic.cx", "cx/atomic" },
    .{ "core/ffi.cx", "cx/ffi" },
    .{ "core/runtime.cx", "cx/runtime" },
    .{ "core/simd.cx", "cx/simd" },
    .{ "core/sys.cx", "cx/sys" },
});

// -------------------------------------- INTERNALS --------------------------------------

// ------------ BPE Estimator & Jaro-Winkler Scoring ------------

/// Returns `true` when `byte_val` is an ASCII identifier word character (`[A-Za-z0-9_]`).
inline fn isBpeWordByte(byte_val: u8) bool {
    return std.ascii.isAlphanumeric(byte_val) or byte_val == '_';
}

/// Packs two ASCII bytes into a 16-bit big-endian switch key at `comptime` or runtime.
inline fn packAsciiPair(first: u8, second: u8) u16 {
    return (@as(u16, first) << 8) | second;
}

/// Returns `true` when `(first, second)` forms one of the 15 single-token 2-byte operators in `estimateCalibratedBpeTokens`.
inline fn isSingleTokenTwoCharOp(first: u8, second: u8) bool {
    return switch (packAsciiPair(first, second)) {
        packAsciiPair('=', '>'),
        packAsciiPair('-', '>'),
        packAsciiPair(':', '='),
        packAsciiPair('=', '='),
        packAsciiPair('!', '='),
        packAsciiPair('<', '='),
        packAsciiPair('>', '='),
        packAsciiPair('&', '&'),
        packAsciiPair('|', '|'),
        packAsciiPair(':', ':'),
        packAsciiPair('.', '.'),
        packAsciiPair('/', '/'),
        packAsciiPair('/', '|'),
        packAsciiPair('/', '#'),
        packAsciiPair('|', ' '),
        => true,
        else => false,
    };
}

/// Returns `true` when `symbol_fqn` belongs to the internal `core/*` kernel namespace.
fn isInternalCoreSymbolFqn(symbol_fqn: []const u8) bool {
    return std.mem.eql(u8, symbol_fqn, "core") or
        std.mem.startsWith(u8, symbol_fqn, "core/") or
        std.mem.startsWith(u8, symbol_fqn, "core.");
}

/// Returns the unqualified tail of `fqn` after the module stem (e.g., `"File.open"` from `"cx/fs.File.open"`).
fn extractSymbolTailView(fqn: []const u8) []const u8 {
    const after_slash = if (std.mem.lastIndexOfScalar(u8, fqn, '/')) |slash_i|
        fqn[slash_i + 1 ..]
    else
        fqn;
    if (std.mem.indexOfScalar(u8, after_slash, '.')) |dot_i| {
        return after_slash[dot_i + 1 ..];
    }
    return after_slash;
}

/// Case-insensitive ASCII byte comparison helper.
inline fn eqlByteIgnoreCase(lhs: u8, rhs: u8) bool {
    return std.ascii.toLower(lhs) == std.ascii.toLower(rhs);
}

/// Returns `true` if `haystack` contains `needle` using ASCII case-insensitive matching.
fn containsIgnoreCase(haystack: []const u8, needle: []const u8) bool {
    if (needle.len == 0) return true;
    if (needle.len > haystack.len) return false;
    const limit = haystack.len - needle.len;
    var i: usize = 0;
    while (i <= limit) : (i += 1) {
        var matched = true;
        var j: usize = 0;
        while (j < needle.len) : (j += 1) {
            if (!eqlByteIgnoreCase(haystack[i + j], needle[j])) {
                matched = false;
                break;
            }
        }
        if (matched) return true;
    }
    return false;
}

/// Collects up to `MAX_SUGGESTION_HINTS` (`3`) Jaro–Winkler suggestions (`>= 0.78`) across `views`.
fn collectTopJaroWinklerHintsAlloc(
    allocator: std.mem.Allocator,
    raw_query: []const u8,
    normalized_fqn: []const u8,
    allow_internal_core: bool,
    views: []const CxdView,
) !?[]u8 {
    const query_tail = extractSymbolTailView(normalized_fqn);
    var top_items: [MAX_SUGGESTION_HINTS]RankedSuggestion = undefined;
    var top_len: usize = 0;

    for (views) |view| {
        var sym_i: u32 = 0;
        while (sym_i < view.symbols.len) : (sym_i += 1) {
            const cand_fqn = view.symbolFqn(sym_i);
            if (!allow_internal_core and isInternalCoreSymbolFqn(cand_fqn)) continue;

            // Avoid duplicate candidates across overlapping views:
            var already_listed = false;
            for (top_items[0..top_len]) |existing| {
                if (std.mem.eql(u8, existing.fqn, cand_fqn)) {
                    already_listed = true;
                    break;
                }
            }
            if (already_listed) continue;

            const full_score = @max(
                jaroWinklerSimilarity(normalized_fqn, cand_fqn),
                jaroWinklerSimilarity(raw_query, cand_fqn),
            );
            const cand_tail = extractSymbolTailView(cand_fqn);
            const tail_score = if (query_tail.len >= 3 and cand_tail.len >= 3)
                jaroWinklerSimilarity(query_tail, cand_tail) * 0.97
            else
                0.0;
            const best_score = @max(full_score, tail_score);
            if (best_score < JARO_WINKLER_MIN_SCORE) continue;

            // Insert into sorted `top_items` (`score DESC, fqn ASC`):
            var insert_pos: usize = top_len;
            while (insert_pos > 0) {
                const prev = top_items[insert_pos - 1];
                const beats_prev = (best_score > prev.score + 1e-12) or
                    (@abs(best_score - prev.score) <= 1e-12 and
                        std.mem.order(u8, cand_fqn, prev.fqn) == .lt);
                if (!beats_prev) break;
                if (insert_pos < MAX_SUGGESTION_HINTS) {
                    top_items[insert_pos] = prev;
                }
                insert_pos -= 1;
            }
            if (insert_pos < MAX_SUGGESTION_HINTS) {
                top_items[insert_pos] = .{ .fqn = cand_fqn, .score = best_score };
                if (top_len < MAX_SUGGESTION_HINTS) top_len += 1;
            }
        }
    }

    if (top_len == 0) return null;
    if (top_len == 1) {
        return try std.fmt.allocPrint(allocator, "help: did you mean `{s}`?", .{top_items[0].fqn});
    }
    if (top_len == 2) {
        return try std.fmt.allocPrint(
            allocator,
            "help: did you mean `{s}` or `{s}`?",
            .{ top_items[0].fqn, top_items[1].fqn },
        );
    }
    return try std.fmt.allocPrint(
        allocator,
        "help: did you mean `{s}`, `{s}`, or `{s}`?",
        .{ top_items[0].fqn, top_items[1].fqn, top_items[2].fqn },
    );
}

// ------------- Query Normalization & Path Mapping -------------

/// Converts a canonical repository file path in `STD_CORE_CANONICAL_MODULES` into its module FQN.
fn stdCanonicalFileToModuleFqn(rel_path: []const u8) []const u8 {
    if (std.mem.eql(u8, rel_path, "core/lib.cx")) return "core";
    if (std.mem.eql(u8, rel_path, "stdlib/cx/lib.cx")) return "cx";
    if (std.mem.startsWith(u8, rel_path, "stdlib/cx/") and std.mem.endsWith(u8, rel_path, ".cx")) {
        return rel_path["stdlib/".len .. rel_path.len - ".cx".len];
    }
    if (std.mem.startsWith(u8, rel_path, "core/") and std.mem.endsWith(u8, rel_path, ".cx")) {
        return rel_path[0 .. rel_path.len - ".cx".len];
    }
    return rel_path;
}

/// Returns `true` when `segment` begins with an ASCII uppercase letter (`PascalCase` / `CONST`).
inline fn startsWithAsciiUpper(segment: []const u8) bool {
    return segment.len > 0 and std.ascii.isUpper(segment[0]);
}

/// Splits a slash-containing module+symbol query (`"cx/fs.File.open"`, `"cx/test/fuzz"`) into `(module_stem, tail)`.
fn splitSlashDotQuery(trimmed: []const u8) struct { mod_part: []const u8, sym_part: []const u8 } {
    const last_slash = std.mem.lastIndexOfScalar(u8, trimmed, '/') orelse 0;
    const after_slash = trimmed[last_slash + 1 ..];
    if (std.mem.indexOfScalar(u8, after_slash, '.')) |rel_dot| {
        const split_at = last_slash + 1 + rel_dot;
        return .{
            .mod_part = trimmed[0..split_at],
            .sym_part = trimmed[split_at + 1 ..],
        };
    }
    return .{ .mod_part = trimmed, .sym_part = "" };
}

/// Resolves `<mod>.<ReexportedType>[.<member>]` queries (e.g., `cx/fs.Path.write_atomic`, `cx/uri.Path.from_file_uri`).
fn resolveCrossModuleImplOrReexportIndex(
    allocator: std.mem.Allocator,
    view: CxdView,
    module_stem: []const u8,
    symbol_tail: []const u8,
) !?u32 {
    if (module_stem.len == 0 or symbol_tail.len == 0) return null;
    const mod_idx = view.findSymbolIndex(module_stem) orelse return null;
    if (view.symbols[mod_idx].kind != .module) return null;
    const mod_file_path = view.symbolFilePath(mod_idx);

    const first_dot = std.mem.indexOfScalar(u8, symbol_tail, '.');
    const lead_type_name = if (first_dot) |dot_i| symbol_tail[0..dot_i] else symbol_tail;
    const rest_tail = if (first_dot) |dot_i| symbol_tail[dot_i + 1 ..] else "";
    if (!startsWithAsciiUpper(lead_type_name)) return null;

    // [1] Match cross-file inherent `impl <LeadType>` blocks authored directly inside `mod_file_path`:
    if (mod_file_path.len > 0) {
        var sym_i: u32 = 0;
        while (sym_i < view.symbols.len) : (sym_i += 1) {
            if (sym_i == mod_idx) continue;
            if (!std.mem.eql(u8, view.symbolFilePath(sym_i), mod_file_path)) continue;
            const cand_fqn = view.symbolFqn(sym_i);
            const last_dot = std.mem.lastIndexOfScalar(u8, cand_fqn, '.') orelse continue;
            const owner_fqn = cand_fqn[0..last_dot];
            if (!std.mem.eql(u8, extractSymbolTailView(owner_fqn), lead_type_name)) continue;

            if (rest_tail.len == 0) {
                if (view.findSymbolIndex(owner_fqn)) |owner_idx| return owner_idx;
            } else {
                const redirected_fqn = try std.fmt.allocPrint(
                    allocator,
                    "{s}.{s}",
                    .{ owner_fqn, rest_tail },
                );
                defer allocator.free(redirected_fqn);
                if (view.findSymbolIndex(redirected_fqn)) |target_idx| return target_idx;
            }
        }
    }

    // [2] Match `cx/fs` public re-exports of `cx/path` nominal types (`ADR-STD09-B` `pub use ./path.{…}`):
    if (std.mem.eql(u8, module_stem, "cx/fs")) {
        const path_type_fqn = try std.fmt.allocPrint(allocator, "cx/path.{s}", .{lead_type_name});
        defer allocator.free(path_type_fqn);
        if (view.findSymbolIndex(path_type_fqn)) |path_type_idx| {
            if (rest_tail.len == 0) return path_type_idx;
            const path_member_fqn = try std.fmt.allocPrint(allocator, "cx/path.{s}", .{symbol_tail});
            defer allocator.free(path_member_fqn);
            if (view.findSymbolIndex(path_member_fqn)) |path_mem_idx| return path_mem_idx;
        }
    }
    return null;
}

// ------------- CST & DocAst Fast Symbol Extractor -------------

/// Extracted declaration contract attributes parsed directly from CST without MIR lowering.
const ExtractedCstContracts = struct {
    /// Explicit `@no_alloc` / `@no_panic` / `@no_block` / `@max_stack` flags.
    contracts: FnContractScratchMask = .{},
    /// Explicit `@std_cap_boundary(emits=[…])` or `unsafe`/`extern` capability bits.
    effects: EffectCapabilityMask = .{},
    /// Explicit `@max_stack(N)` byte ceiling (`0` when unannotated).
    max_stack_bytes: u32 = 0,
    /// `true` when `@constructor` was present on the item.
    is_constructor: bool = false,
    /// `true` when `@linear` was present on the nominal type.
    is_linear: bool = false,
    /// `true` when `@from` was present on an enum variant.
    is_from_variant: bool = false,
    /// `true` when `@derive(…)` on an `enum` includes `From` (`SE-10B`).
    has_derive_from: bool = false,
    /// `true` when `@doc(hidden)` was present on the item.
    is_doc_hidden: bool = false,
};

/// Tracks `symbol_fqn -> target_error_type_fqn` edges discovered while indexing workspace `.cx` sources.
const WorkspaceErrorGraph = struct {
    /// Backing allocator owning duplicated FQN keys and target lists.
    allocator: std.mem.Allocator,
    /// Outgoing `T!E` and `@from` / `@derive(From)` error type FQNs keyed by owning symbol FQN.
    edges: std.StringHashMapUnmanaged(std.ArrayListUnmanaged([]u8)) = .empty,

    /// Initializes an empty `WorkspaceErrorGraph` backed by `allocator`.
    fn init(allocator: std.mem.Allocator) WorkspaceErrorGraph {
        return .{ .allocator = allocator };
    }

    /// Releases all owned FQN strings and edge lists.
    fn deinit(self: *WorkspaceErrorGraph) void {
        var iter = self.edges.iterator();
        while (iter.next()) |entry| {
            self.allocator.free(entry.key_ptr.*);
            for (entry.value_ptr.items) |target_fqn| {
                self.allocator.free(target_fqn);
            }
            entry.value_ptr.deinit(self.allocator);
        }
        self.edges.deinit(self.allocator);
        self.* = undefined;
    }

    /// Records a directed `owner_fqn -> target_err_fqn` dependency edge if not already present.
    fn addEdge(self: *WorkspaceErrorGraph, owner_fqn: []const u8, target_err_fqn: []const u8) !void {
        if (owner_fqn.len == 0 or target_err_fqn.len == 0) return;
        const gop = try self.edges.getOrPut(self.allocator, owner_fqn);
        if (!gop.found_existing) {
            gop.key_ptr.* = try self.allocator.dupe(u8, owner_fqn);
            gop.value_ptr.* = .empty;
        }
        for (gop.value_ptr.items) |existing| {
            if (std.mem.eql(u8, existing, target_err_fqn)) return;
        }
        const dup_target = try self.allocator.dupe(u8, target_err_fqn);
        errdefer self.allocator.free(dup_target);
        try gop.value_ptr.append(self.allocator, dup_target);
    }

    /// Returns the outgoing target error FQNs recorded for `owner_fqn`.
    fn targetsFor(self: *const WorkspaceErrorGraph, owner_fqn: []const u8) []const []u8 {
        if (self.edges.getPtr(owner_fqn)) |list_ptr| {
            return list_ptr.items;
        }
        return &.{};
    }
};

/// Formal callable parameter extracted from a `.param_list` CST subtree.
const ExtractedCstParam = struct {
    /// Parameter identifier (`"dest"`, `"data"`, `"mode"`).
    name: []const u8,
    /// Compact formatted type slice (`"&Path"`, `"&[u8]"`, `"DurabilityMode"`).
    ty_str: []u8,
    /// Optional compact formatted default value slice (`".CrashSafe"`, `"true"`, `""`).
    default_str: []u8,
    /// Packed `/` and `*` zone + MVS pass mode + variadic bit.
    meta: CxdParamMeta,
};

/// Returns the trimmed UTF-8 lexeme of `tok_idx` inside `source`.
fn tokenLexeme(source: []const u8, token_buffer: *const TokenBuffer, tok_idx: TokenIndex) []const u8 {
    if (tok_idx.isNone() or tok_idx.asInt() >= token_buffer.countTokens()) return "";
    const rec = token_buffer.getToken(tok_idx);
    if (rec.flags.is_synthesized or rec.byte_len == 0) return "";
    const start: usize = @min(@as(usize, rec.byte_offset), source.len);
    const end: usize = @min(start + @as(usize, rec.byte_len), source.len);
    return source[start..end];
}

/// Finds the first non-synthesized token index inside CST subtree `node_idx`.
fn firstRealTokenInCst(
    cst_arena: *const LosslessCstArena,
    token_buffer: *const TokenBuffer,
    node_idx: CstNodeIndex,
) TokenIndex {
    if (node_idx.isNone() or node_idx.asInt() >= cst_arena.countNodes()) return .none;
    const start: usize = node_idx.asInt();
    const root_node = cst_arena.getNode(node_idx);
    const end: usize = @min(start + @max(@as(usize, root_node.subtree_size), 1), cst_arena.countNodes());
    var cursor = start;
    while (cursor < end) : (cursor += 1) {
        const cur = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
        if (cur.subtree_size == 1 and !cur.token.isNone() and cur.token.asInt() < token_buffer.countTokens()) {
            const tok = token_buffer.getToken(cur.token);
            if (!tok.flags.is_synthesized and tok.byte_len > 0) return cur.token;
        }
    }
    return .none;
}

/// Finds the last non-synthesized token index inside CST subtree `node_idx`.
fn lastRealTokenInCst(
    cst_arena: *const LosslessCstArena,
    token_buffer: *const TokenBuffer,
    node_idx: CstNodeIndex,
) TokenIndex {
    if (node_idx.isNone() or node_idx.asInt() >= cst_arena.countNodes()) return .none;
    const start: usize = node_idx.asInt();
    const root_node = cst_arena.getNode(node_idx);
    const end: usize = @min(start + @max(@as(usize, root_node.subtree_size), 1), cst_arena.countNodes());
    var cursor = end;
    while (cursor > start) {
        cursor -= 1;
        const cur = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
        if (cur.subtree_size == 1 and !cur.token.isNone() and cur.token.asInt() < token_buffer.countTokens()) {
            const tok = token_buffer.getToken(cur.token);
            if (!tok.flags.is_synthesized and tok.byte_len > 0) return cur.token;
        }
    }
    return .none;
}

/// Returns `true` when `(kind, lex)` terminates a value or type operand (making a following `&`, `*`, `-`, `^` binary).
fn isOperandEndToken(prev_kind: TokenKind, kind: TokenKind, lex: []const u8) bool {
    if (kind == .star and prev_kind == .dot) return true;
    if (kind.isIdentifier()) {
        if (prev_kind == .amp and
            (std.mem.eql(u8, lex, "out") or
                std.mem.eql(u8, lex, "raw") or
                std.mem.eql(u8, lex, "dyn")))
        {
            return false;
        }
        if (prev_kind == .at and std.mem.eql(u8, lex, "soa")) {
            return false;
        }
        return true;
    }
    return switch (kind) {
        .prim_type,
        .kw_self_val,
        .kw_self_type,
        .kw_true,
        .kw_false,
        .int_lit,
        .float_lit,
        .string_lit,
        .char_lit,
        .byte_lit,
        .byte_string_lit,
        .fmt_string_lit,
        .rparen,
        .rbracket,
        .rbrace,
        .question,
        .dollar,
        => true,
        else => false,
    };
}

/// Returns `true` when spacing is needed between adjacent compact-formatted tokens with 1-token operand lookback.
fn shouldInsertSpaceBetweenCompactTokens(
    prev_prev_kind: TokenKind,
    prev_prev_is_operand_end: bool,
    prev_kind: TokenKind,
    prev_lex: []const u8,
    prev_is_operand_end: bool,
    cur_kind: TokenKind,
    cur_lex: []const u8,
    is_adjacent_in_source: bool,
    in_dot_brace: bool,
    is_compact_kw_eq: bool,
    prev_was_compact_kw_eq: bool,
) bool {
    if (prev_lex.len == 0 or cur_lex.len == 0) return false;
    if (is_compact_kw_eq or prev_was_compact_kw_eq) return false;

    // Modal cast sigils (`as%`, `as|`, `as?`):
    if (prev_kind == .kw_as and
        (cur_kind == .percent or cur_kind == .pipe or cur_kind == .question))
    {
        return false;
    }

    // Range operators (`0..10`, `0..=9`, `..base`, `{ a: 1, .. }`):
    if (cur_kind == .dotdot or cur_kind == .dotdoteq) {
        return !prev_is_operand_end and prev_kind != .lparen and prev_kind != .lbracket;
    }
    if (prev_kind == .dotdot or prev_kind == .dotdoteq) {
        return cur_kind == .rbrace;
    }

    // Member/module `.` vs contextual `.Variant` / `use a & .B`:
    if (cur_kind == .dot) {
        return !prev_is_operand_end and
            prev_kind != .lparen and
            prev_kind != .lbracket and
            prev_kind != .slash and
            prev_kind != .at and
            prev_kind != .tilde and
            prev_kind != .dot;
    }
    if (prev_kind == .dot) return false;

    // Closing delimiters, separators, postfix `?`, and result `!`:
    if (cur_kind == .comma or
        cur_kind == .semi or
        cur_kind == .colon or
        cur_kind == .rparen or
        cur_kind == .rbracket or
        cur_kind == .question or
        cur_kind == .bang)
    {
        return false;
    }
    if (cur_kind == .rbrace) {
        return prev_kind != .lbrace and !in_dot_brace;
    }

    // Opening delimiters and unary sigils (`@`, `~`, `!`):
    if (prev_kind == .lparen or
        prev_kind == .lbracket or
        prev_kind == .bang or
        prev_kind == .at or
        prev_kind == .tilde)
    {
        return false;
    }
    if (prev_kind == .lbrace) return !in_dot_brace;

    // Unary vs binary `&`, `*`, `-`, `+`, and `^`:
    if (prev_kind == .amp) {
        return prev_prev_is_operand_end;
    }
    if (prev_kind == .star) {
        if (prev_prev_kind == .dot) {
            return cur_kind != .lbracket and cur_kind != .lparen;
        }
        return prev_prev_is_operand_end;
    }
    if (prev_kind == .minus or prev_kind == .plus or prev_kind == .caret) {
        return prev_prev_is_operand_end;
    }

    // Call / tuple-struct / generic `(` and `[` attachment vs modifier/operator spacing:
    if (cur_kind == .lparen) {
        if (prev_is_operand_end and
            (prev_kind.isIdentifier() or
                prev_kind == .rbracket or
                prev_kind == .rparen or
                prev_kind == .kw_self_val or
                prev_kind == .kw_self_type))
        {
            return false;
        }
        if (prev_kind == .kw_fn or prev_kind == .kw_subscript or prev_kind == .kw_pub) {
            return false;
        }
        return true;
    }
    if (cur_kind == .lbracket) {
        if (prev_is_operand_end and
            (prev_kind.isIdentifier() or
                prev_kind == .prim_type or
                prev_kind == .rbracket or
                prev_kind == .rparen or
                prev_kind == .question or
                prev_kind == .kw_self_val or
                prev_kind == .kw_self_type))
        {
            return false;
        }
        if (prev_kind == .kw_impl or prev_kind == .kw_fn or prev_kind == .kw_subscript) {
            return false;
        }
        return true;
    }

    // Module path `/` (`cx/fs`, `./fs`, `../up`) vs arithmetic/zone `/`:
    if ((prev_kind == .dot or prev_kind == .dotdot) and cur_kind == .slash) return false;
    if (prev_kind == .slash and
        (prev_prev_kind == .dot or prev_prev_kind == .dotdot) and
        cur_kind.isIdentifier())
    {
        return false;
    }
    if (is_adjacent_in_source and prev_kind == .slash and cur_kind.isIdentifier()) return false;
    if (is_adjacent_in_source and cur_kind == .slash and prev_kind.isIdentifier()) return false;

    return true;
}

/// Formats tokens inside `[first_tok .. last_tok]` into a single normalized line without comments.
fn formatTokenRangeCompactAlloc(
    allocator: std.mem.Allocator,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    first_tok: TokenIndex,
    last_tok: TokenIndex,
) ![]u8 {
    if (first_tok.isNone() or last_tok.isNone() or first_tok.asInt() > last_tok.asInt()) {
        return allocator.dupe(u8, "");
    }
    var builder: std.ArrayListUnmanaged(u8) = .empty;
    errdefer builder.deinit(allocator);

    const ParenFrame = struct {
        /// `true` when `(` opened a grouping or tuple expression/type rather than a call/param list.
        is_tuple_or_group: bool,
        /// Count of top-level commas encountered inside this `(`…`)` frame.
        comma_count: u16 = 0,
        /// Nesting depth of inner `[`…`]` brackets inside this `(`…`)` frame.
        inner_bracket_depth: u16 = 0,
        /// Nesting depth of inner `{`…`}` braces inside this `(`…`)` frame.
        inner_brace_depth: u16 = 0,
    };
    var paren_stack: [32]ParenFrame = undefined;
    var paren_depth: usize = 0;
    var brace_dot_stack: [32]bool = undefined;
    var brace_depth: usize = 0;

    var prev_prev_kind: TokenKind = .eof;
    var prev_prev_is_operand_end = false;
    var prev_kind: TokenKind = .eof;
    var prev_lex: []const u8 = "";
    var prev_is_operand_end = false;
    var prev_was_compact_kw_eq = false;
    var prev_end_byte: u32 = 0;

    var tok_u32 = first_tok.asInt();
    const limit_u32 = @min(last_tok.asInt(), @as(u32, @intCast(token_buffer.countTokens() -| 1)));
    while (tok_u32 <= limit_u32) : (tok_u32 += 1) {
        const tok_id = TokenIndex.fromInt(tok_u32);
        const rec = token_buffer.getToken(tok_id);
        if (rec.flags.is_synthesized or rec.byte_len == 0 or rec.kind == .eof) continue;
        const lex = tokenLexeme(source, token_buffer, tok_id);
        if (lex.len == 0) continue;

        // 1-token lookahead to elide trailing `,` before `]` or non-1-tuple `)`:
        if (rec.kind == .comma) {
            var next_kind: TokenKind = .eof;
            var look_u32 = tok_u32 + 1;
            while (look_u32 <= limit_u32) : (look_u32 += 1) {
                const look_rec = token_buffer.getToken(TokenIndex.fromInt(look_u32));
                if (look_rec.flags.is_synthesized or look_rec.byte_len == 0 or look_rec.kind == .eof) continue;
                next_kind = look_rec.kind;
                break;
            }
            if (next_kind == .rbracket) continue;
            if (next_kind == .rbrace and prev_kind != .dotdot and prev_kind != .dotdoteq) continue;
            if (next_kind == .rparen) {
                const keep_one_tuple_comma = if (paren_depth > 0 and paren_depth <= paren_stack.len) blk_tup: {
                    const top = paren_stack[paren_depth - 1];
                    break :blk_tup top.is_tuple_or_group and
                        top.inner_bracket_depth == 0 and
                        top.inner_brace_depth == 0 and
                        top.comma_count == 0;
                } else false;
                if (!keep_one_tuple_comma) continue;
            }
            if (paren_depth > 0 and paren_depth <= paren_stack.len and
                paren_stack[paren_depth - 1].inner_bracket_depth == 0 and
                paren_stack[paren_depth - 1].inner_brace_depth == 0)
            {
                paren_stack[paren_depth - 1].comma_count +|= 1;
            }
        }

        const in_dot_brace = brace_depth > 0 and
            brace_depth <= brace_dot_stack.len and
            brace_dot_stack[brace_depth - 1];
        const in_call_or_attr_parens = paren_depth > 0 and
            paren_depth <= paren_stack.len and
            !paren_stack[paren_depth - 1].is_tuple_or_group and
            paren_stack[paren_depth - 1].inner_bracket_depth == 0 and
            paren_stack[paren_depth - 1].inner_brace_depth == 0;
        const is_compact_kw_eq = rec.kind == .eq and
            in_call_or_attr_parens and
            (prev_kind.isIdentifier() or prev_kind.isKeyword()) and
            (prev_prev_kind == .lparen or prev_prev_kind == .comma);
        const is_adjacent = prev_lex.len > 0 and prev_end_byte == rec.byte_offset;
        if (prev_lex.len > 0 and shouldInsertSpaceBetweenCompactTokens(
            prev_prev_kind,
            prev_prev_is_operand_end,
            prev_kind,
            prev_lex,
            prev_is_operand_end,
            rec.kind,
            lex,
            is_adjacent,
            in_dot_brace,
            is_compact_kw_eq,
            prev_was_compact_kw_eq,
        )) {
            try builder.append(allocator, ' ');
        }
        try builder.appendSlice(allocator, lex);

        if (rec.kind == .lparen) {
            const is_call_or_decl_list = (prev_is_operand_end and
                (prev_kind.isIdentifier() or
                    prev_kind == .rbracket or
                    prev_kind == .rparen or
                    prev_kind == .kw_self_val or
                    prev_kind == .kw_self_type)) or
                prev_kind == .kw_fn or
                prev_kind == .kw_subscript or
                prev_kind == .kw_pub or
                prev_kind == .at;
            if (paren_depth < paren_stack.len) {
                paren_stack[paren_depth] = .{ .is_tuple_or_group = !is_call_or_decl_list };
            }
            paren_depth += 1;
        } else if (rec.kind == .rparen) {
            paren_depth -|= 1;
        } else if (rec.kind == .lbracket) {
            if (paren_depth > 0 and paren_depth <= paren_stack.len) {
                paren_stack[paren_depth - 1].inner_bracket_depth +|= 1;
            }
        } else if (rec.kind == .rbracket) {
            if (paren_depth > 0 and paren_depth <= paren_stack.len) {
                paren_stack[paren_depth - 1].inner_bracket_depth -|= 1;
            }
        } else if (rec.kind == .lbrace) {
            if (paren_depth > 0 and paren_depth <= paren_stack.len) {
                paren_stack[paren_depth - 1].inner_brace_depth +|= 1;
            }
            if (brace_depth < brace_dot_stack.len) {
                brace_dot_stack[brace_depth] = (prev_kind == .dot);
            }
            brace_depth += 1;
        } else if (rec.kind == .rbrace) {
            if (paren_depth > 0 and paren_depth <= paren_stack.len) {
                paren_stack[paren_depth - 1].inner_brace_depth -|= 1;
            }
            brace_depth -|= 1;
        }

        const cur_is_operand_end = isOperandEndToken(prev_kind, rec.kind, lex);
        prev_prev_kind = prev_kind;
        prev_prev_is_operand_end = prev_is_operand_end;
        prev_kind = rec.kind;
        prev_lex = lex;
        prev_is_operand_end = cur_is_operand_end;
        prev_was_compact_kw_eq = is_compact_kw_eq;
        prev_end_byte = rec.byte_offset +| @as(u32, rec.byte_len);
    }
    return builder.toOwnedSlice(allocator);
}

/// Formats an entire CST subtree `node_idx` into a compact single-line `.cx` string.
fn formatCstSubtreeCompactAlloc(
    allocator: std.mem.Allocator,
    source: []const u8,
    cst_arena: *const LosslessCstArena,
    token_buffer: *const TokenBuffer,
    node_idx: CstNodeIndex,
) ![]u8 {
    const first_tok = firstRealTokenInCst(cst_arena, token_buffer, node_idx);
    const last_tok = lastRealTokenInCst(cst_arena, token_buffer, node_idx);
    return formatTokenRangeCompactAlloc(allocator, source, token_buffer, first_tok, last_tok);
}

/// Appends direct child `CstNodeIndex` handles of `parent_idx` into `out_children` using $O(1)$ `subtree_size` hops.
fn collectDirectCstChildren(
    allocator: std.mem.Allocator,
    cst_arena: *const LosslessCstArena,
    parent_idx: CstNodeIndex,
    out_children: *std.ArrayListUnmanaged(CstNodeIndex),
) !void {
    out_children.clearRetainingCapacity();
    if (parent_idx.isNone() or parent_idx.asInt() >= cst_arena.countNodes()) return;
    const parent_rec = cst_arena.getNode(parent_idx);
    if (parent_rec.subtree_size <= 1) return;
    const end_idx = @min(
        @as(usize, parent_idx.asInt()) + @as(usize, parent_rec.subtree_size),
        cst_arena.countNodes(),
    );
    var cursor: usize = @as(usize, parent_idx.asInt()) + 1;
    while (cursor < end_idx) {
        const child_id = CstNodeIndex.fromInt(@intCast(cursor));
        const child_rec = cst_arena.getNode(child_id);
        try out_children.append(allocator, child_id);
        cursor += @max(@as(usize, child_rec.subtree_size), 1);
    }
}

/// Extracts stripped Summary + Details prose (`0 .. block.prose_virtual_end`) from `DocAst`.
fn extractDocBlockProseAlloc(
    allocator: std.mem.Allocator,
    source: []const u8,
    file_docs: *const DocAst,
    block_id: DocBlockId,
) ![]u8 {
    const block = file_docs.getBlock(block_id) orelse return allocator.dupe(u8, "");
    if (block.prose_virtual_end == 0 or block.line_count == 0) {
        return allocator.dupe(u8, "");
    }
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(allocator);

    for (file_docs.blockLines(block)) |line_span| {
        if (line_span.virtual_start_byte >= block.prose_virtual_end) break;
        if (out.items.len > 0) try out.append(allocator, '\n');
        const c_start: usize = @min(@as(usize, line_span.contentStartByte()), source.len);
        const c_end: usize = @min(@as(usize, line_span.contentEndByte()), source.len);
        try out.appendSlice(allocator, source[c_start..c_end]);
    }
    const trimmed = std.mem.trim(u8, out.items, " \t\r\n");
    if (trimmed.len == out.items.len) return out.toOwnedSlice(allocator);
    const duped = try allocator.dupe(u8, trimmed);
    out.deinit(allocator);
    return duped;
}

/// Extracts stripped description prose for a single structured `DocEntry` across its continuation lines.
fn extractDocEntryProseAlloc(
    allocator: std.mem.Allocator,
    source: []const u8,
    file_docs: *const DocAst,
    block: DocBlock,
    entry: doc_ast.DocEntry,
) ![]u8 {
    const lines = file_docs.blockLines(block);
    const start_rel: usize = entry.first_line_rel;
    if (start_rel >= lines.len or entry.entry_line_count == 0) {
        return allocator.dupe(u8, "");
    }
    const end_rel: usize = @min(start_rel + @as(usize, entry.entry_line_count), lines.len);
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(allocator);

    for (lines[start_rel..end_rel], 0..) |line_span, rel_i| {
        const raw_start: usize = if (rel_i == 0)
            @max(@as(usize, entry.header_end_byte), @as(usize, line_span.contentStartByte()))
        else
            @as(usize, line_span.contentStartByte());
        const c_start = @min(raw_start, source.len);
        const c_end = @min(@as(usize, line_span.contentEndByte()), source.len);
        if (c_end <= c_start) continue;
        const piece = std.mem.trim(u8, source[c_start..c_end], " \t");
        if (piece.len == 0) continue;
        if (out.items.len > 0) try out.append(allocator, ' ');
        try out.appendSlice(allocator, piece);
    }
    return out.toOwnedSlice(allocator);
}

/// Parses explicit contract, capability, and layout `@attribute` nodes among `children`.
fn parseExplicitAttributesFromCst(
    source: []const u8,
    cst_arena: *const LosslessCstArena,
    token_buffer: *const TokenBuffer,
    children: []const CstNodeIndex,
) ExtractedCstContracts {
    var result = ExtractedCstContracts{};
    for (children) |child_id| {
        const child = cst_arena.getNode(child_id);
        if (child.subtree_size == 1 and !child.token.isNone()) {
            const kind = token_buffer.getToken(child.token).kind;
            if (kind == .kw_unsafe) result.effects.unsafe_op = true;
            if (kind == .kw_extern) result.effects.ffi = true;
            continue;
        }
        if (child.kind != .attribute) continue;
        const first_tok = firstRealTokenInCst(cst_arena, token_buffer, child_id);
        const last_tok = lastRealTokenInCst(cst_arena, token_buffer, child_id);
        if (first_tok.isNone() or last_tok.isNone()) continue;

        // Locate the attribute identifier immediately following `@`:
        var attr_name: []const u8 = "";
        var tok_cursor = first_tok.asInt();
        while (tok_cursor <= last_tok.asInt()) : (tok_cursor += 1) {
            const tok_id = TokenIndex.fromInt(tok_cursor);
            const lex = tokenLexeme(source, token_buffer, tok_id);
            if (lex.len == 0 or std.mem.eql(u8, lex, "@")) continue;
            attr_name = lex;
            tok_cursor += 1;
            break;
        }
        if (std.mem.eql(u8, attr_name, "no_alloc")) {
            result.contracts.has_no_alloc = true;
        } else if (std.mem.eql(u8, attr_name, "no_panic")) {
            result.contracts.has_no_panic = true;
        } else if (std.mem.eql(u8, attr_name, "no_block")) {
            result.contracts.has_no_block = true;
        } else if (std.mem.eql(u8, attr_name, "constructor")) {
            result.is_constructor = true;
        } else if (std.mem.eql(u8, attr_name, "linear")) {
            result.is_linear = true;
        } else if (std.mem.eql(u8, attr_name, "from")) {
            result.is_from_variant = true;
        } else if (std.mem.eql(u8, attr_name, "derive")) {
            while (tok_cursor <= last_tok.asInt()) : (tok_cursor += 1) {
                const arg_lex = tokenLexeme(source, token_buffer, TokenIndex.fromInt(tok_cursor));
                if (std.mem.eql(u8, arg_lex, "From")) {
                    result.has_derive_from = true;
                }
            }
        } else if (std.mem.eql(u8, attr_name, "doc")) {
            while (tok_cursor <= last_tok.asInt()) : (tok_cursor += 1) {
                const arg_lex = tokenLexeme(source, token_buffer, TokenIndex.fromInt(tok_cursor));
                if (std.mem.eql(u8, arg_lex, "hidden")) result.is_doc_hidden = true;
            }
        } else if (std.mem.eql(u8, attr_name, "max_stack")) {
            result.contracts.has_max_stack_attr = true;
            while (tok_cursor <= last_tok.asInt()) : (tok_cursor += 1) {
                const arg_lex = tokenLexeme(source, token_buffer, TokenIndex.fromInt(tok_cursor));
                if (arg_lex.len > 0 and std.ascii.isDigit(arg_lex[0])) {
                    var clean_digits: [32]u8 = undefined;
                    var digit_len: usize = 0;
                    for (arg_lex) |ch_b| {
                        if (std.ascii.isDigit(ch_b) and digit_len < clean_digits.len) {
                            clean_digits[digit_len] = ch_b;
                            digit_len += 1;
                        } else if (ch_b != '_') {
                            break;
                        }
                    }
                    result.max_stack_bytes = std.fmt.parseInt(u32, clean_digits[0..digit_len], 10) catch 0;
                    break;
                }
            }
        } else if (std.mem.eql(u8, attr_name, "std_cap_boundary")) {
            result.contracts.is_std_cap_boundary = true;
            var in_emits = false;
            while (tok_cursor <= last_tok.asInt()) : (tok_cursor += 1) {
                const arg_lex = tokenLexeme(source, token_buffer, TokenIndex.fromInt(tok_cursor));
                if (std.mem.eql(u8, arg_lex, "emits")) {
                    in_emits = true;
                } else if (std.mem.eql(u8, arg_lex, "clears")) {
                    in_emits = false;
                } else if (in_emits) {
                    if (pkg_manifest.MANIFEST_CAPABILITY_MAP.get(arg_lex)) |cap_bit| {
                        result.effects = EffectCapabilityMask.fromBits(result.effects.asBits() | cap_bit);
                    }
                }
            }
        }
    }
    return result;
}

/// Returns `true` when `children` carries an external `pub` visibility modifier (not `pub(pkg)` / `pub(super)`).
fn hasExternalPubVisibilityCst(
    source: []const u8,
    cst_arena: *const LosslessCstArena,
    token_buffer: *const TokenBuffer,
    children: []const CstNodeIndex,
) bool {
    for (children) |child_id| {
        const child = cst_arena.getNode(child_id);
        if (child.kind == .visibility_modifier) {
            const first_tok = firstRealTokenInCst(cst_arena, token_buffer, child_id);
            const last_tok = lastRealTokenInCst(cst_arena, token_buffer, child_id);
            if (!first_tok.isNone() and first_tok == last_tok) {
                return std.mem.eql(u8, tokenLexeme(source, token_buffer, first_tok), "pub");
            }
            return false;
        }
        if (child.subtree_size == 1 and !child.token.isNone()) {
            if (token_buffer.getToken(child.token).kind == .kw_pub) return true;
        }
    }
    return false;
}

/// Formats a declaration header up to (but excluding) its opening `{`, `=>`, or `=` body token.
fn formatDeclHeaderSignatureAlloc(
    allocator: std.mem.Allocator,
    source: []const u8,
    cst_arena: *const LosslessCstArena,
    token_buffer: *const TokenBuffer,
    decl_cst: CstNodeIndex,
    children: []const CstNodeIndex,
    is_const_or_alias: bool,
) ![]u8 {
    var first_sig_tok: TokenIndex = .none;
    var stop_before_tok: TokenIndex = .none;

    for (children) |child_id| {
        const child = cst_arena.getNode(child_id);
        if (child.kind == .attribute) continue;
        if (first_sig_tok.isNone()) {
            first_sig_tok = firstRealTokenInCst(cst_arena, token_buffer, child_id);
        }
        if (!is_const_or_alias) {
            if (child.kind == .block or child.kind == .fn_expr_body or child.kind == .subscript_arm) {
                stop_before_tok = firstRealTokenInCst(cst_arena, token_buffer, child_id);
                break;
            }
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const kind = token_buffer.getToken(child.token).kind;
                if (kind == .lbrace or kind == .fat_arrow or kind == .semi) {
                    stop_before_tok = child.token;
                    break;
                }
            }
        } else {
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const kind = token_buffer.getToken(child.token).kind;
                if (kind == .semi) {
                    stop_before_tok = child.token;
                    break;
                }
            }
        }
    }

    if (first_sig_tok.isNone()) {
        first_sig_tok = firstRealTokenInCst(cst_arena, token_buffer, decl_cst);
    }
    const decl_last = lastRealTokenInCst(cst_arena, token_buffer, decl_cst);
    if (first_sig_tok.isNone() or decl_last.isNone()) return allocator.dupe(u8, "");

    const last_sig_tok: TokenIndex = if (!stop_before_tok.isNone() and stop_before_tok.asInt() > first_sig_tok.asInt())
        TokenIndex.fromInt(stop_before_tok.asInt() - 1)
    else
        decl_last;
    return formatTokenRangeCompactAlloc(allocator, source, token_buffer, first_sig_tok, last_sig_tok);
}

/// Unwraps redundant outer grouping parentheses (`(V?)` -> `V?`, `()` -> `unit`) while preserving tuples (`(u32, u64)`, `(u32,)`).
fn unwrapRedundantGroupingParens(raw_type: []const u8) []const u8 {
    var cur = std.mem.trim(u8, raw_type, " \t");
    while (cur.len >= 2 and cur[0] == '(' and cur[cur.len - 1] == ')') {
        var paren_depth: u32 = 0;
        var bracket_depth: u32 = 0;
        var brace_depth: u32 = 0;
        var outer_closes_early = false;
        var has_top_level_comma = false;

        for (cur, 0..) |ch_b, idx| {
            if (ch_b == '(') {
                paren_depth += 1;
            } else if (ch_b == ')') {
                paren_depth -|= 1;
                if (paren_depth == 0 and idx + 1 < cur.len) {
                    outer_closes_early = true;
                    break;
                }
            } else if (ch_b == '[') {
                bracket_depth += 1;
            } else if (ch_b == ']') {
                bracket_depth -|= 1;
            } else if (ch_b == '{') {
                brace_depth += 1;
            } else if (ch_b == '}') {
                brace_depth -|= 1;
            } else if (ch_b == ',' and paren_depth == 1 and bracket_depth == 0 and brace_depth == 0) {
                has_top_level_comma = true;
            }
        }
        if (outer_closes_early or paren_depth != 0 or has_top_level_comma) break;
        const inner_trimmed = std.mem.trim(u8, cur[1 .. cur.len - 1], " \t");
        if (inner_trimmed.len == 0) return "unit";
        cur = inner_trimmed;
    }
    return if (cur.len > 0) cur else "unit";
}

/// Splits a compact return-type string (`"Future[u64!FsError]"`, `"(V?)!AllocError"`, `"unit"`) into `(ok, err)`.
fn splitReturnOkAndErrorTypes(raw_ret: []const u8) struct { ok_ty: []const u8, err_ty: []const u8 } {
    var inner = std.mem.trim(u8, raw_ret, " \t");
    if (inner.len == 0) return .{ .ok_ty = "unit", .err_ty = "" };

    // Unwrap outer `Future[…]`:
    if (std.mem.startsWith(u8, inner, "Future[") and inner[inner.len - 1] == ']') {
        inner = std.mem.trim(u8, inner["Future[".len .. inner.len - 1], " \t");
    }

    // Scan top-level `!` outside `[…]` and `(…)`:
    var bracket_depth: u32 = 0;
    var paren_depth: u32 = 0;
    for (inner, 0..) |ch_b, idx| {
        if (ch_b == '[') {
            bracket_depth += 1;
        } else if (ch_b == ']') {
            bracket_depth -|= 1;
        } else if (ch_b == '(') {
            paren_depth += 1;
        } else if (ch_b == ')') {
            paren_depth -|= 1;
        } else if (ch_b == '!' and bracket_depth == 0 and paren_depth == 0) {
            const ok_part = unwrapRedundantGroupingParens(inner[0..idx]);
            const err_part = std.mem.trim(u8, inner[idx + 1 ..], " \t");
            return .{
                .ok_ty = ok_part,
                .err_ty = err_part,
            };
        }
    }
    return .{ .ok_ty = unwrapRedundantGroupingParens(inner), .err_ty = "" };
}

/// Resolves a short or qualified error type text (`"IoError"`, `"errs.AppError"`, `"cx.io.IoError"`) to a `.cxd` FQN.
fn resolveErrorTypeFqnAlloc(
    allocator: std.mem.Allocator,
    raw_err_ty: []const u8,
    current_owner_fqn: []const u8,
    local_types: *const std.StringHashMapUnmanaged([]const u8),
    imported_types: *const std.StringHashMapUnmanaged([]const u8),
    imported_mod_aliases: *const std.StringHashMapUnmanaged([]const u8),
) ![]u8 {
    var base = std.mem.trim(u8, raw_err_ty, " \t");
    if (base.len == 0) return allocator.dupe(u8, "");
    if (std.mem.indexOfScalar(u8, base, '[')) |gen_i| {
        base = std.mem.trim(u8, base[0..gen_i], " \t");
    }
    if (std.mem.indexOfScalar(u8, base, '/') != null) {
        return allocator.dupe(u8, base);
    }
    if (local_types.get(base)) |local_fqn| {
        return allocator.dupe(u8, local_fqn);
    }
    if (imported_types.get(base)) |imp_fqn| {
        return allocator.dupe(u8, imp_fqn);
    }
    if (WELL_KNOWN_STD_ERROR_MAP.get(base)) |known_fqn| {
        return allocator.dupe(u8, known_fqn);
    }
    if (std.mem.indexOfScalar(u8, base, '.')) |dot_i| {
        const lead_seg = std.mem.trim(u8, base[0..dot_i], " \t");
        const tail_seg = std.mem.trim(u8, base[dot_i + 1 ..], " \t");
        if (tail_seg.len > 0) {
            if (imported_mod_aliases.get(lead_seg)) |target_mod_fqn| {
                return std.fmt.allocPrint(allocator, "{s}.{s}", .{ target_mod_fqn, tail_seg });
            }
            if (local_types.get(lead_seg)) |lead_fqn| {
                return std.fmt.allocPrint(allocator, "{s}.{s}", .{ lead_fqn, tail_seg });
            }
        }
        var norm_query = try normalizeDocQuery(allocator, base, null);
        defer norm_query.deinit(allocator);
        return allocator.dupe(u8, norm_query.canonical_fqn);
    }
    return std.fmt.allocPrint(allocator, "{s}.{s}", .{ current_owner_fqn, base });
}

/// Extracts formal value parameters (excluding `self`, `/`, `*`) from a `.param_list` CST node into `out_params`.
fn extractCstFormalParams(
    arena_alloc: std.mem.Allocator,
    source: []const u8,
    cst_arena: *const LosslessCstArena,
    token_buffer: *const TokenBuffer,
    param_list_cst: CstNodeIndex,
    out_params: *std.ArrayListUnmanaged(ExtractedCstParam),
) !void {
    out_params.clearRetainingCapacity();
    if (param_list_cst.isNone()) return;

    var param_children: std.ArrayListUnmanaged(CstNodeIndex) = .empty;
    try collectDirectCstChildren(arena_alloc, cst_arena, param_list_cst, &param_children);

    // Pre-scan for `/` positional-only separator:
    var has_slash_sep = false;
    for (param_children.items) |child_id| {
        const child = cst_arena.getNode(child_id);
        if (child.kind == .param_zone_sep) {
            const sep_tok = firstRealTokenInCst(cst_arena, token_buffer, child_id);
            if (std.mem.eql(u8, tokenLexeme(source, token_buffer, sep_tok), "/")) {
                has_slash_sep = true;
            }
        } else if (child.subtree_size == 1 and !child.token.isNone()) {
            if (std.mem.eql(u8, tokenLexeme(source, token_buffer, child.token), "/")) {
                has_slash_sep = true;
            }
        }
    }

    var active_zone: CxdParamZone = if (has_slash_sep) .pos_only else .pos_or_kw;
    var sub_children: std.ArrayListUnmanaged(CstNodeIndex) = .empty;

    for (param_children.items) |child_id| {
        const child = cst_arena.getNode(child_id);
        if (child.kind == .param_zone_sep or (child.subtree_size == 1 and !child.token.isNone())) {
            const tok_id = if (child.kind == .param_zone_sep)
                firstRealTokenInCst(cst_arena, token_buffer, child_id)
            else
                child.token;
            const lex = tokenLexeme(source, token_buffer, tok_id);
            if (std.mem.eql(u8, lex, "/")) {
                active_zone = .pos_or_kw;
            } else if (std.mem.eql(u8, lex, "*")) {
                active_zone = .kw_only;
            }
            continue;
        }
        if (child.kind != .fn_param and child.kind != .variadic_param) continue;

        try collectDirectCstChildren(arena_alloc, cst_arena, child_id, &sub_children);
        var has_var_kw = false;
        var is_self_param = false;
        var is_variadic = (child.kind == .variadic_param);
        var param_name: []const u8 = "";
        var colon_tok: TokenIndex = .none;
        var eq_tok: TokenIndex = .none;

        for (sub_children.items) |sub_id| {
            const sub = cst_arena.getNode(sub_id);
            if (sub.kind == .attribute) continue;
            if (sub.subtree_size == 1 and !sub.token.isNone()) {
                const tok_rec = token_buffer.getToken(sub.token);
                const lex = tokenLexeme(source, token_buffer, sub.token);
                if (tok_rec.kind == .kw_var and colon_tok.isNone()) {
                    has_var_kw = true;
                } else if (tok_rec.kind == .kw_self_val or std.mem.eql(u8, lex, "self")) {
                    is_self_param = true;
                } else if (std.mem.eql(u8, lex, "...")) {
                    is_variadic = true;
                } else if (tok_rec.kind == .colon and colon_tok.isNone()) {
                    colon_tok = sub.token;
                } else if (std.mem.eql(u8, lex, "=") and eq_tok.isNone()) {
                    eq_tok = sub.token;
                } else if (colon_tok.isNone() and param_name.len == 0 and tok_rec.kind.isIdentifier()) {
                    param_name = lex;
                }
            }
        }
        if (is_self_param or param_name.len == 0) continue;

        const param_last = lastRealTokenInCst(cst_arena, token_buffer, child_id);
        var ty_end_tok: TokenIndex = .none;
        const ty_str: []u8 = if (!colon_tok.isNone() and !param_last.isNone()) blk_ty: {
            const ty_start = TokenIndex.fromInt(colon_tok.asInt() + 1);
            const ty_end = if (!eq_tok.isNone() and eq_tok.asInt() > ty_start.asInt())
                TokenIndex.fromInt(eq_tok.asInt() - 1)
            else
                param_last;
            ty_end_tok = ty_end;
            break :blk_ty try formatTokenRangeCompactAlloc(
                arena_alloc,
                source,
                token_buffer,
                ty_start,
                ty_end,
            );
        } else try arena_alloc.dupe(u8, "");

        const default_str: []u8 = if (!eq_tok.isNone() and !param_last.isNone() and
            param_last.asInt() > eq_tok.asInt())
            try formatTokenRangeCompactAlloc(
                arena_alloc,
                source,
                token_buffer,
                TokenIndex.fromInt(eq_tok.asInt() + 1),
                param_last,
            )
        else
            try arena_alloc.dupe(u8, "");

        if (std.mem.startsWith(u8, default_str, "@caller_location")) continue;

        // Classify `CxdParamPassMode` directly from the first 1–2 real tokens after `colon_tok`:
        const pass_mode: CxdParamPassMode = blk_mode: {
            if (colon_tok.isNone() or ty_end_tok.isNone() or colon_tok.asInt() >= ty_end_tok.asInt()) {
                break :blk_mode if (has_var_kw) .var_val else .val;
            }
            const max_tok_u32 = @min(
                ty_end_tok.asInt(),
                @as(u32, @intCast(token_buffer.countTokens() -| 1)),
            );
            var first_kind: ?TokenKind = null;
            var second_kind: ?TokenKind = null;
            var second_lex: []const u8 = "";
            var scan_u32 = colon_tok.asInt() + 1;
            while (scan_u32 <= max_tok_u32) : (scan_u32 += 1) {
                const scan_id = TokenIndex.fromInt(scan_u32);
                const scan_rec = token_buffer.getToken(scan_id);
                if (scan_rec.flags.is_synthesized or scan_rec.byte_len == 0 or scan_rec.kind == .eof) continue;
                if (first_kind == null) {
                    first_kind = scan_rec.kind;
                } else {
                    second_kind = scan_rec.kind;
                    second_lex = tokenLexeme(source, token_buffer, scan_id);
                    break;
                }
            }
            if (first_kind) |lead_kind| {
                if (lead_kind == .amp) {
                    if (std.mem.eql(u8, second_lex, "out")) break :blk_mode .out_param;
                    if (second_kind != null and second_kind.? == .kw_mut) break :blk_mode .mut_borrow;
                    break :blk_mode .borrow;
                }
                if (lead_kind == .kw_own) {
                    break :blk_mode if (has_var_kw) .var_own else .own_val;
                }
            }
            break :blk_mode if (has_var_kw) .var_val else .val;
        };

        try out_params.append(arena_alloc, .{
            .name = param_name,
            .ty_str = ty_str,
            .default_str = default_str,
            .meta = .{
                .zone = active_zone,
                .mode = pass_mode,
                .is_variadic = is_variadic,
            },
        });
    }
}

/// Decomposes `(current_module_fqn, file_rel_path)` into `(pkg_prefix, rel_dir_within_pkg)` for `DR-30` `use` paths.
fn splitModulePackageAndRelativeDir(
    current_module_fqn: []const u8,
    file_rel_path: []const u8,
) struct { pkg_prefix: []const u8, rel_dir: []const u8 } {
    var norm_rel = file_rel_path;
    if (std.mem.indexOf(u8, norm_rel, "/src/")) |src_pos| {
        norm_rel = norm_rel[src_pos + "/src/".len ..];
    } else if (std.mem.startsWith(u8, norm_rel, "src/")) {
        norm_rel = norm_rel["src/".len..];
    } else if (std.mem.startsWith(u8, norm_rel, "stdlib/cx/")) {
        norm_rel = norm_rel["stdlib/cx/".len..];
    } else if (std.mem.startsWith(u8, norm_rel, "core/")) {
        norm_rel = norm_rel["core/".len..];
    }

    const stem_no_ext = if (std.mem.endsWith(u8, norm_rel, ".cx"))
        norm_rel[0 .. norm_rel.len - ".cx".len]
    else
        norm_rel;
    const is_root_file = std.mem.eql(u8, stem_no_ext, "lib") or std.mem.eql(u8, stem_no_ext, "main");
    const rel_dir = if (is_root_file)
        ""
    else if (std.mem.lastIndexOfScalar(u8, stem_no_ext, '/')) |sl_i|
        stem_no_ext[0..sl_i]
    else
        "";

    if (is_root_file) {
        const pkg_prefix = if (std.mem.eql(u8, current_module_fqn, stem_no_ext)) "" else current_module_fqn;
        return .{ .pkg_prefix = pkg_prefix, .rel_dir = "" };
    }
    if (stem_no_ext.len > 0 and current_module_fqn.len > stem_no_ext.len + 1 and
        std.mem.endsWith(u8, current_module_fqn, stem_no_ext) and
        current_module_fqn[current_module_fqn.len - stem_no_ext.len - 1] == '/')
    {
        return .{
            .pkg_prefix = current_module_fqn[0 .. current_module_fqn.len - stem_no_ext.len - 1],
            .rel_dir = rel_dir,
        };
    }
    const fallback_dir = if (std.mem.lastIndexOfScalar(u8, current_module_fqn, '/')) |sl_i|
        current_module_fqn[0..sl_i]
    else
        "";
    return .{ .pkg_prefix = "", .rel_dir = fallback_dir };
}

/// Joins `hdr_view` segments `[start_idx .. hdr_view.segment_count)` with `'/'` inside `arena_alloc`.
fn joinUseViewSegmentsAlloc(
    arena_alloc: std.mem.Allocator,
    prefix_dir: []const u8,
    hdr_view: *const symbol_resolver.HeaderUseSpecView,
    start_idx: usize,
) ![]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(arena_alloc);
    if (prefix_dir.len > 0) {
        try out.appendSlice(arena_alloc, prefix_dir);
    }
    var seg_i = start_idx;
    while (seg_i < hdr_view.segment_count) : (seg_i += 1) {
        const seg = hdr_view.segmentSlice(seg_i);
        if (seg.len == 0) continue;
        if (out.items.len > 0) try out.append(arena_alloc, '/');
        try out.appendSlice(arena_alloc, seg);
    }
    return out.toOwnedSlice(arena_alloc);
}

/// Walks a `.use_symbol_tree` / `.use_tree` CST subtree (`DR-33`) to collect top-level imported type bindings.
fn collectUseSymbolTreeTypesRecursive(
    arena_alloc: std.mem.Allocator,
    source: []const u8,
    cst_arena: *const LosslessCstArena,
    token_buffer: *const TokenBuffer,
    tree_cst: CstNodeIndex,
    resolved_mod: []const u8,
    is_cfg_active: bool,
    nesting_depth: u8,
    out_imports: *std.StringHashMapUnmanaged([]const u8),
) !void {
    if (tree_cst.isNone() or tree_cst.asInt() >= cst_arena.countNodes() or nesting_depth > 4) return;
    const start_idx: usize = tree_cst.asInt();
    const end_idx: usize = @min(
        start_idx + @max(@as(usize, cst_arena.getNode(tree_cst).subtree_size), 1),
        cst_arena.countNodes(),
    );

    var lead_toks: [8]TokenIndex = undefined;
    var lead_count: usize = 0;
    var has_seen_as = false;
    var has_seen_amp = false;
    var alias_tok: TokenIndex = .none;
    var has_nested_trees = false;

    var cursor: usize = start_idx + 1;
    while (cursor < end_idx) {
        const sub_id = CstNodeIndex.fromInt(@intCast(cursor));
        const sub = cst_arena.getNode(sub_id);
        const step_size: usize = @max(@as(usize, sub.subtree_size), 1);

        if (symbol_resolver.isUseSymbolTreeKind(sub.kind) or sub.kind == .use_module_spec) {
            has_nested_trees = true;
            const child_depth: u8 = if (lead_count > 0) nesting_depth +| 1 else nesting_depth;
            if (child_depth == 0) {
                try collectUseSymbolTreeTypesRecursive(
                    arena_alloc,
                    source,
                    cst_arena,
                    token_buffer,
                    sub_id,
                    resolved_mod,
                    is_cfg_active,
                    0,
                    out_imports,
                );
            }
            cursor += step_size;
            continue;
        }
        if (sub.subtree_size <= 1 and !sub.flags.is_bracketed and !sub.flags.is_missing_or_injected and
            !sub.token.isNone() and sub.token.asInt() < token_buffer.countTokens())
        {
            const tok_kind = token_buffer.getToken(sub.token).kind;
            if (tok_kind == .kw_as) {
                has_seen_as = true;
            } else if (tok_kind == .amp) {
                has_seen_amp = true;
                has_seen_as = false;
            } else if (has_seen_as and (tok_kind.isIdentifier() or tok_kind == .underscore)) {
                alias_tok = sub.token;
                has_seen_as = false;
            } else if (!has_seen_as and !has_seen_amp and
                (tok_kind.isIdentifier() or symbol_resolver.isModuleSegmentExtraToken(tok_kind)))
            {
                if (lead_count < lead_toks.len) {
                    lead_toks[lead_count] = sub.token;
                    lead_count += 1;
                }
            }
        }
        cursor += 1;
    }

    if (nesting_depth != 0 or lead_count != 1) return;
    if (has_nested_trees and !has_seen_amp) return;

    const orig_name = tokenLexeme(source, token_buffer, lead_toks[0]);
    const local_alias = if (!alias_tok.isNone())
        tokenLexeme(source, token_buffer, alias_tok)
    else
        orig_name;
    if (orig_name.len == 0 or local_alias.len == 0 or std.mem.eql(u8, local_alias, "_")) return;
    if (!startsWithAsciiUpper(local_alias)) return;
    if (!is_cfg_active and out_imports.contains(local_alias)) return;

    const target_fqn = try std.fmt.allocPrint(arena_alloc, "{s}.{s}", .{ resolved_mod, orig_name });
    try out_imports.put(arena_alloc, local_alias, target_fqn);
}

/// Walks top-level CST `.use_item` nodes (`DR-30` / `DR-33`) to map imported type & module aliases to target FQNs.
fn collectTopLevelUseTypeMap(
    arena_alloc: std.mem.Allocator,
    source: []const u8,
    cst_arena: *const LosslessCstArena,
    token_buffer: *const TokenBuffer,
    current_module_fqn: []const u8,
    file_rel_path: []const u8,
    out_imports: *std.StringHashMapUnmanaged([]const u8),
    out_mod_aliases: *std.StringHashMapUnmanaged([]const u8),
) !void {
    if (cst_arena.countNodes() == 0) return;
    var root_children: std.ArrayListUnmanaged(CstNodeIndex) = .empty;
    try collectDirectCstChildren(arena_alloc, cst_arena, CstNodeIndex.fromInt(0), &root_children);

    const mod_ctx = splitModulePackageAndRelativeDir(current_module_fqn, file_rel_path);
    const host_cfg = symbol_resolver.CfgEnv{};

    for (root_children.items) |item_id| {
        if (cst_arena.getNode(item_id).kind != .use_item) continue;
        const hdr_view = symbol_resolver.extractHeaderUseSpecView(
            source,
            FileId.fromInt(0),
            token_buffer,
            cst_arena,
            item_id,
        ) orelse continue;
        if (hdr_view.is_legacy_use_tree or hdr_view.kind == .inline_package_string) continue;
        if (hdr_view.segment_count == 0) continue;

        const is_cfg_active = if (hdr_view.has_cfg_attr)
            (symbol_resolver.evaluateCstNodeCfgWithEnv(
                &host_cfg,
                FileId.fromInt(0),
                source,
                token_buffer,
                cst_arena,
                item_id,
                null,
            ) catch true)
        else
            true;

        const resolved_mod: []const u8 = switch (hdr_view.kind) {
            .relative_current => blk_cur: {
                const rel_joined = try joinUseViewSegmentsAlloc(arena_alloc, mod_ctx.rel_dir, &hdr_view, 0);
                if (rel_joined.len == 0) continue;
                if (mod_ctx.pkg_prefix.len > 0) {
                    if (std.mem.eql(u8, rel_joined, "lib")) break :blk_cur mod_ctx.pkg_prefix;
                    break :blk_cur try std.fmt.allocPrint(arena_alloc, "{s}/{s}", .{ mod_ctx.pkg_prefix, rel_joined });
                }
                break :blk_cur rel_joined;
            },
            .relative_parent => blk_parent: {
                var cur_dir = mod_ctx.rel_dir;
                var rel_depth: usize = 0;
                if (cur_dir.len > 0) {
                    rel_depth = 1;
                    for (cur_dir) |ch_b| {
                        if (ch_b == '/') rel_depth += 1;
                    }
                }
                if (hdr_view.up_hops > rel_depth) continue;
                var hops_left: usize = hdr_view.up_hops;
                while (hops_left > 0) : (hops_left -= 1) {
                    if (std.mem.lastIndexOfScalar(u8, cur_dir, '/')) |up_i| {
                        cur_dir = cur_dir[0..up_i];
                    } else {
                        cur_dir = "";
                    }
                }
                const rel_joined = try joinUseViewSegmentsAlloc(arena_alloc, cur_dir, &hdr_view, 0);
                if (rel_joined.len == 0) continue;
                if (mod_ctx.pkg_prefix.len > 0) {
                    if (std.mem.eql(u8, rel_joined, "lib")) break :blk_parent mod_ctx.pkg_prefix;
                    break :blk_parent try std.fmt.allocPrint(
                        arena_alloc,
                        "{s}/{s}",
                        .{ mod_ctx.pkg_prefix, rel_joined },
                    );
                }
                break :blk_parent rel_joined;
            },
            .rooted_path => blk_rooted: {
                const first_seg = hdr_view.segmentSlice(0);
                if (std.mem.eql(u8, first_seg, "self") and hdr_view.segment_count == 1) {
                    break :blk_rooted current_module_fqn;
                }
                if (std.mem.eql(u8, first_seg, "pkg")) {
                    if (hdr_view.segment_count == 1) {
                        break :blk_rooted if (mod_ctx.pkg_prefix.len > 0) mod_ctx.pkg_prefix else "lib";
                    }
                    const stripped = try joinUseViewSegmentsAlloc(arena_alloc, "", &hdr_view, 1);
                    if (stripped.len == 0) continue;
                    break :blk_rooted if (mod_ctx.pkg_prefix.len > 0)
                        try std.fmt.allocPrint(arena_alloc, "{s}/{s}", .{ mod_ctx.pkg_prefix, stripped })
                    else
                        stripped;
                }
                break :blk_rooted try joinUseViewSegmentsAlloc(arena_alloc, "", &hdr_view, 0);
            },
            .inline_package_string => continue,
        };
        if (resolved_mod.len == 0) continue;

        if (!hdr_view.mod_alias_token.isNone() or hdr_view.bindsDefaultModule()) {
            const mod_bind = if (!hdr_view.mod_alias_token.isNone())
                tokenLexeme(source, token_buffer, hdr_view.mod_alias_token)
            else
                hdr_view.segmentSlice(hdr_view.segment_count - 1);
            if (mod_bind.len > 0 and !std.mem.eql(u8, mod_bind, "_")) {
                if (is_cfg_active or !out_mod_aliases.contains(mod_bind)) {
                    try out_mod_aliases.put(arena_alloc, mod_bind, resolved_mod);
                }
            }
        }

        if (!hdr_view.symbol_tree_cst.isNone()) {
            try collectUseSymbolTreeTypesRecursive(
                arena_alloc,
                source,
                cst_arena,
                token_buffer,
                hdr_view.symbol_tree_cst,
                resolved_mod,
                is_cfg_active,
                0,
                out_imports,
            );
        }
    }
}

/// Returns `true` when `payload_str` is a single nominal `PascalCase` type eligible for `@derive(From)` (`SE-10B`).
fn isSingleNominalPascalCasePayload(payload_str: []const u8) bool {
    const trimmed = std.mem.trim(u8, payload_str, " \t");
    if (trimmed.len == 0) return false;
    switch (trimmed[0]) {
        '(', '[', '{', '&', '*', '@' => return false,
        else => {},
    }
    var bracket_depth: u32 = 0;
    var paren_depth: u32 = 0;
    var brace_depth: u32 = 0;
    for (trimmed) |ch_b| {
        if (ch_b == '[') {
            bracket_depth += 1;
        } else if (ch_b == ']') {
            if (bracket_depth == 0) return false;
            bracket_depth -= 1;
        } else if (ch_b == '(') {
            paren_depth += 1;
        } else if (ch_b == ')') {
            if (paren_depth == 0) return false;
            paren_depth -= 1;
        } else if (ch_b == '{') {
            brace_depth += 1;
        } else if (ch_b == '}') {
            if (brace_depth == 0) return false;
            brace_depth -= 1;
        } else if (bracket_depth == 0 and paren_depth == 0 and brace_depth == 0) {
            if (ch_b == ',' or ch_b == '|' or ch_b == ':' or ch_b == '?') return false;
        }
    }
    if (bracket_depth != 0 or paren_depth != 0 or brace_depth != 0) return false;
    const before_gen = if (std.mem.indexOfScalar(u8, trimmed, '[')) |gen_i|
        std.mem.trim(u8, trimmed[0..gen_i], " \t")
    else
        trimmed;
    const base_ident = if (std.mem.lastIndexOfScalar(u8, before_gen, '.')) |dot_i|
        std.mem.trim(u8, before_gen[dot_i + 1 ..], " \t")
    else
        before_gen;
    if (!startsWithAsciiUpper(base_ident)) return false;
    for (base_ident) |ch_b| {
        if (!std.ascii.isAlphanumeric(ch_b) and ch_b != '_') return false;
    }
    return true;
}

/// Formats a struct-style `{ field: Type, … }` enum variant payload cleanly while eliding field attributes.
fn formatEnumStructVariantPayloadAlloc(
    arena_alloc: std.mem.Allocator,
    source: []const u8,
    cst_arena: *const LosslessCstArena,
    token_buffer: *const TokenBuffer,
    variant_children: []const CstNodeIndex,
    lbrace_tok: TokenIndex,
    rbrace_tok: TokenIndex,
) ![]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(arena_alloc);

    var field_children: std.ArrayListUnmanaged(CstNodeIndex) = .empty;
    var field_count: usize = 0;
    for (variant_children) |vc_id| {
        if (cst_arena.getNode(vc_id).kind != .struct_field) continue;
        try collectDirectCstChildren(arena_alloc, cst_arena, vc_id, &field_children);
        var first_field_tok: TokenIndex = .none;
        for (field_children.items) |fc_id| {
            const fc_node = cst_arena.getNode(fc_id);
            if (fc_node.kind == .attribute or fc_node.kind == .visibility_modifier) continue;
            first_field_tok = firstRealTokenInCst(cst_arena, token_buffer, fc_id);
            if (!first_field_tok.isNone()) break;
        }
        var last_field_tok = lastRealTokenInCst(cst_arena, token_buffer, vc_id);
        if (!last_field_tok.isNone()) {
            const tail_kind = token_buffer.getToken(last_field_tok).kind;
            if ((tail_kind == .comma or tail_kind == .semi) and last_field_tok.asInt() > 0) {
                last_field_tok = TokenIndex.fromInt(last_field_tok.asInt() - 1);
            }
        }
        if (first_field_tok.isNone() or last_field_tok.isNone() or first_field_tok.asInt() > last_field_tok.asInt()) {
            continue;
        }
        const field_str = try formatTokenRangeCompactAlloc(
            arena_alloc,
            source,
            token_buffer,
            first_field_tok,
            last_field_tok,
        );
        if (field_str.len == 0) continue;
        if (field_count == 0) {
            try out.appendSlice(arena_alloc, "{ ");
        } else {
            try out.appendSlice(arena_alloc, ", ");
        }
        try out.appendSlice(arena_alloc, field_str);
        field_count += 1;
    }
    if (field_count > 0) {
        try out.appendSlice(arena_alloc, " }");
        return out.toOwnedSlice(arena_alloc);
    }
    return formatTokenRangeCompactAlloc(arena_alloc, source, token_buffer, lbrace_tok, rbrace_tok);
}

/// Extracts the primary declaration identifier and `: ReturnType` CST node from `children`.
fn findDeclNameAndReturnCst(
    source: []const u8,
    cst_arena: *const LosslessCstArena,
    token_buffer: *const TokenBuffer,
    decl_kind: CstNodeKind,
    children: []const CstNodeIndex,
) struct {
    name: []const u8,
    param_list_cst: CstNodeIndex,
    type_params_cst: CstNodeIndex,
    return_type_cst: CstNodeIndex,
} {
    var saw_introducer = (decl_kind == .subscript_item);
    var decl_name: []const u8 = if (decl_kind == .subscript_item) "subscript" else "";
    var param_list_cst: CstNodeIndex = .none;
    var type_params_cst: CstNodeIndex = .none;
    var return_type_cst: CstNodeIndex = .none;

    for (children) |child_id| {
        const child = cst_arena.getNode(child_id);
        switch (child.kind) {
            .fn_introducer,
            .struct_introducer,
            .enum_introducer,
            .union_introducer,
            .bit_field_introducer,
            .trait_introducer,
            .type_alias_introducer,
            .const_introducer,
            .subscript_introducer,
            => {
                saw_introducer = true;
            },
            .fn_sig => {
                saw_introducer = true;
                const sig_start: usize = @as(usize, child_id.asInt()) + 1;
                const sig_end: usize = @min(
                    @as(usize, child_id.asInt()) + @as(usize, child.subtree_size),
                    cst_arena.countNodes(),
                );
                var sig_cursor = sig_start;
                while (sig_cursor < sig_end) {
                    const sig_child_id = CstNodeIndex.fromInt(@intCast(sig_cursor));
                    const sig_child = cst_arena.getNode(sig_child_id);
                    switch (sig_child.kind) {
                        .param_list => if (param_list_cst.isNone()) {
                            param_list_cst = sig_child_id;
                        },
                        .type_params => if (type_params_cst.isNone()) {
                            type_params_cst = sig_child_id;
                        },
                        .return_type => if (return_type_cst.isNone()) {
                            return_type_cst = sig_child_id;
                        },
                        else => {
                            if (sig_child.subtree_size == 1 and
                                !sig_child.token.isNone() and
                                decl_name.len == 0)
                            {
                                const sig_tok_kind = token_buffer.getToken(sig_child.token).kind;
                                if (sig_tok_kind.isIdentifier()) {
                                    decl_name = tokenLexeme(source, token_buffer, sig_child.token);
                                }
                            }
                        },
                    }
                    sig_cursor += @max(@as(usize, sig_child.subtree_size), 1);
                }
            },
            .param_list => if (param_list_cst.isNone()) {
                param_list_cst = child_id;
            },
            .type_params => if (type_params_cst.isNone()) {
                type_params_cst = child_id;
            },
            .return_type => if (return_type_cst.isNone()) {
                return_type_cst = child_id;
            },
            else => {
                if (child.subtree_size == 1 and !child.token.isNone()) {
                    const tok_kind = token_buffer.getToken(child.token).kind;
                    if (tok_kind == .kw_fn or tok_kind == .kw_struct or tok_kind == .kw_enum or
                        tok_kind == .kw_union or tok_kind == .kw_bit_field or tok_kind == .kw_trait or
                        tok_kind == .kw_type or tok_kind == .kw_const or tok_kind == .kw_subscript)
                    {
                        saw_introducer = true;
                        if (tok_kind == .kw_subscript and decl_name.len == 0) decl_name = "subscript";
                    } else if (!saw_introducer and decl_kind == .mod_item and tok_kind == .ident and
                        std.mem.eql(u8, tokenLexeme(source, token_buffer, child.token), "mod"))
                    {
                        saw_introducer = true;
                    } else if (saw_introducer and decl_name.len == 0 and tok_kind.isIdentifier()) {
                        decl_name = tokenLexeme(source, token_buffer, child.token);
                    }
                }
            },
        }
    }
    return .{
        .name = decl_name,
        .param_list_cst = param_list_cst,
        .type_params_cst = type_params_cst,
        .return_type_cst = return_type_cst,
    };
}

/// Appends a callable or nominal item extracted from CST + `DocAst` onto `cxd_builder`.
fn emitCstItemToCxdBuilder(
    arena_alloc: std.mem.Allocator,
    cxd_builder: *CxdBuilder,
    source: []const u8,
    file_rel_path: []const u8,
    parent_fqn: []const u8,
    decl_ordinal: u32,
    item_cst: CstNodeIndex,
    item_kind: CxdSymbolKind,
    children: []const CstNodeIndex,
    cst_arena: *const LosslessCstArena,
    token_buffer: *const TokenBuffer,
    file_docs: *const DocAst,
    line_index: *const LineIndex,
    local_types: *const std.StringHashMapUnmanaged([]const u8),
    imported_types: *const std.StringHashMapUnmanaged([]const u8),
    imported_mod_aliases: *const std.StringHashMapUnmanaged([]const u8),
    attrs: ExtractedCstContracts,
    error_graph_opt: ?*WorkspaceErrorGraph,
) !void {
    const parts = findDeclNameAndReturnCst(
        source,
        cst_arena,
        token_buffer,
        cst_arena.getNode(item_cst).kind,
        children,
    );
    if (parts.name.len == 0) return;

    const effective_parent_fqn = if (attrs.is_constructor and item_kind.isCallable()) blk_ctor: {
        if (local_types.get(parts.name)) |ctor_type_fqn| {
            const expected_local_fqn = try std.fmt.allocPrint(arena_alloc, "{s}.{s}", .{ parent_fqn, parts.name });
            if (std.mem.eql(u8, ctor_type_fqn, expected_local_fqn)) {
                break :blk_ctor ctor_type_fqn;
            }
        }
        break :blk_ctor parent_fqn;
    } else parent_fqn;
    const item_fqn = try std.fmt.allocPrint(arena_alloc, "{s}.{s}", .{ effective_parent_fqn, parts.name });
    const is_const_or_alias = (item_kind == .constant or item_kind == .type_alias);
    const raw_sig = try formatDeclHeaderSignatureAlloc(
        arena_alloc,
        source,
        cst_arena,
        token_buffer,
        item_cst,
        children,
        is_const_or_alias,
    );
    const final_sig = if (attrs.is_linear and !std.mem.startsWith(u8, raw_sig, "@linear"))
        try std.fmt.allocPrint(arena_alloc, "@linear {s}", .{raw_sig})
    else
        raw_sig;

    const first_tok = firstRealTokenInCst(cst_arena, token_buffer, item_cst);
    const decl_line: u32 = if (!first_tok.isNone())
        line_index.resolveLineCol(source, token_buffer.getToken(first_tok).byte_offset).line
    else
        1;

    const doc_block_id = file_docs.blockForCst(item_cst);
    const summary_prose = try extractDocBlockProseAlloc(arena_alloc, source, file_docs, doc_block_id);

    // Map `/|` structured entries by kind and target name:
    var param_doc_map: std.StringHashMapUnmanaged([]const u8) = .empty;
    var generic_entries: std.ArrayListUnmanaged(CxdDocEntryInput) = .empty;
    var extra_entries: std.ArrayListUnmanaged(CxdDocEntryInput) = .empty;
    var returns_doc: []const u8 = "";

    if (file_docs.getBlock(doc_block_id)) |doc_block| {
        var ent_off: u32 = 0;
        while (ent_off < doc_block.entry_count) : (ent_off += 1) {
            const ent = file_docs.getEntry(doc_block.first_entry + ent_off);
            const ent_name = ent.nameSlice(source);
            const ent_prose = try extractDocEntryProseAlloc(arena_alloc, source, file_docs, doc_block, ent);
            switch (ent.kind) {
                .param => {
                    if (ent.flags.is_generic_param or !item_kind.isCallable()) {
                        try generic_entries.append(arena_alloc, .{
                            .kind = .type_param,
                            .name = ent_name,
                            .doc_str = ent_prose,
                        });
                    } else if (ent_name.len > 0) {
                        try param_doc_map.put(arena_alloc, ent_name, ent_prose);
                    }
                },
                .returns => returns_doc = ent_prose,
                .error_variant => try extra_entries.append(arena_alloc, .{
                    .kind = .error_variant,
                    .name = ent_name,
                    .doc_str = ent_prose,
                }),
                .option_none => try extra_entries.append(arena_alloc, .{
                    .kind = .option_none,
                    .doc_str = ent_prose,
                }),
                .unsafe_contract => try extra_entries.append(arena_alloc, .{
                    .kind = .unsafe_contract,
                    .doc_str = ent_prose,
                }),
                .foreign_tag_recovery => switch (ent.recovery) {
                    .at_returns, .legacy_arrow_returns, .legacy_fat_arrow_returns => {
                        if (returns_doc.len == 0) returns_doc = ent_prose;
                    },
                    .at_param => if (ent_name.len > 0) {
                        if (ent.flags.is_generic_param or !item_kind.isCallable()) {
                            try generic_entries.append(arena_alloc, .{
                                .kind = .type_param,
                                .name = ent_name,
                                .doc_str = ent_prose,
                            });
                        } else {
                            try param_doc_map.put(arena_alloc, ent_name, ent_prose);
                        }
                    },
                    .at_throws => if (ent_name.len > 0) {
                        try extra_entries.append(arena_alloc, .{
                            .kind = .error_variant,
                            .name = ent_name,
                            .doc_str = ent_prose,
                        });
                    },
                    .at_safety => try extra_entries.append(arena_alloc, .{
                        .kind = .unsafe_contract,
                        .doc_str = ent_prose,
                    }),
                    .none, .other_foreign_tag => {},
                },
            }
        }
    }

    var all_entries: std.ArrayListUnmanaged(CxdDocEntryInput) = .empty;
    try all_entries.appendSlice(arena_alloc, generic_entries.items);

    var error_type_fqn: []const u8 = "";
    if (item_kind.isCallable()) {
        var formal_params: std.ArrayListUnmanaged(ExtractedCstParam) = .empty;
        try extractCstFormalParams(
            arena_alloc,
            source,
            cst_arena,
            token_buffer,
            parts.param_list_cst,
            &formal_params,
        );
        for (formal_params.items) |formal| {
            try all_entries.append(arena_alloc, .{
                .kind = .value_param,
                .name = formal.name,
                .ty_str = formal.ty_str,
                .default_str = formal.default_str,
                .doc_str = param_doc_map.get(formal.name) orelse "",
                .param_meta = formal.meta,
            });
        }

        var raw_ret_ty: []const u8 = "unit";
        if (!parts.return_type_cst.isNone()) {
            const ret_compact = try formatCstSubtreeCompactAlloc(
                arena_alloc,
                source,
                cst_arena,
                token_buffer,
                parts.return_type_cst,
            );
            raw_ret_ty = std.mem.trimStart(u8, ret_compact, ": ");
        }
        const split_ret = splitReturnOkAndErrorTypes(raw_ret_ty);
        if (split_ret.err_ty.len > 0) {
            error_type_fqn = try resolveErrorTypeFqnAlloc(
                arena_alloc,
                split_ret.err_ty,
                parent_fqn,
                local_types,
                imported_types,
                imported_mod_aliases,
            );
            if (error_graph_opt) |err_graph| {
                try err_graph.addEdge(item_fqn, error_type_fqn);
            }
        }
        try all_entries.append(arena_alloc, .{
            .kind = .returns,
            .name = split_ret.ok_ty,
            .ty_str = if (error_type_fqn.len > 0) error_type_fqn else split_ret.err_ty,
            .doc_str = returns_doc,
        });
    }
    try all_entries.appendSlice(arena_alloc, extra_entries.items);

    // Extract owned `CxdErrorVariantInput` rows for `enum` items and stdlib struct errors (`IoError`/`FsError`):
    var owned_err_variants: std.ArrayListUnmanaged(CxdErrorVariantInput) = .empty;
    const owner_hash = pkg_cxd_seam.computeSymbolPathHash(item_fqn);
    if (item_kind == .enum_type) {
        var variant_children: std.ArrayListUnmanaged(CstNodeIndex) = .empty;
        for (children) |child_id| {
            if (cst_arena.getNode(child_id).kind != .enum_variant) continue;
            try collectDirectCstChildren(arena_alloc, cst_arena, child_id, &variant_children);
            const var_attrs = parseExplicitAttributesFromCst(
                source,
                cst_arena,
                token_buffer,
                variant_children.items,
            );
            var var_name: []const u8 = "";
            var lparen_tok: TokenIndex = .none;
            var rparen_tok: TokenIndex = .none;
            var lbrace_tok: TokenIndex = .none;
            var rbrace_tok: TokenIndex = .none;
            for (variant_children.items) |vc_id| {
                const vc = cst_arena.getNode(vc_id);
                if (vc.kind == .attribute) continue;
                if (vc.subtree_size == 1 and !vc.token.isNone()) {
                    const tk = token_buffer.getToken(vc.token).kind;
                    if (tk == .eq and lparen_tok.isNone() and lbrace_tok.isNone()) break;
                    if (var_name.len == 0 and tk.isIdentifier()) {
                        var_name = tokenLexeme(source, token_buffer, vc.token);
                    } else if (tk == .lparen and lparen_tok.isNone() and lbrace_tok.isNone()) {
                        lparen_tok = vc.token;
                    } else if (tk == .rparen and !lparen_tok.isNone()) {
                        rparen_tok = vc.token;
                    } else if (tk == .lbrace and lbrace_tok.isNone() and lparen_tok.isNone()) {
                        lbrace_tok = vc.token;
                    } else if (tk == .rbrace and !lbrace_tok.isNone()) {
                        rbrace_tok = vc.token;
                    }
                }
            }
            if (var_name.len == 0) continue;

            const is_tuple_variant = !lparen_tok.isNone() and !rparen_tok.isNone();
            const is_struct_variant = !lbrace_tok.isNone() and !rbrace_tok.isNone();
            const payload_str: []const u8 = if (is_tuple_variant and
                rparen_tok.asInt() > lparen_tok.asInt() + 1)
                try formatTokenRangeCompactAlloc(
                    arena_alloc,
                    source,
                    token_buffer,
                    TokenIndex.fromInt(lparen_tok.asInt() + 1),
                    TokenIndex.fromInt(rparen_tok.asInt() - 1),
                )
            else if (is_struct_variant and rbrace_tok.asInt() >= lbrace_tok.asInt() + 1)
                try formatEnumStructVariantPayloadAlloc(
                    arena_alloc,
                    source,
                    cst_arena,
                    token_buffer,
                    variant_children.items,
                    lbrace_tok,
                    rbrace_tok,
                )
            else
                "";

            var from_hash: u64 = 0;
            var var_flags: u16 = 0;
            const is_from_delegate = is_tuple_variant and payload_str.len > 0 and
                (var_attrs.is_from_variant or
                    (attrs.has_derive_from and isSingleNominalPascalCasePayload(payload_str)));
            if (is_from_delegate) {
                const resolved_inner = try resolveErrorTypeFqnAlloc(
                    arena_alloc,
                    payload_str,
                    parent_fqn,
                    local_types,
                    imported_types,
                    imported_mod_aliases,
                );
                from_hash = pkg_cxd_seam.computeSymbolPathHash(resolved_inner);
                var_flags |= pkg_cxd_seam.CXD_ERR_VAR_FROM_DELEGATE;
                if (error_graph_opt) |err_graph| {
                    try err_graph.addEdge(item_fqn, resolved_inner);
                }
            }
            const var_doc = try extractDocBlockProseAlloc(
                arena_alloc,
                source,
                file_docs,
                file_docs.blockForCst(child_id),
            );
            try owned_err_variants.append(arena_alloc, .{
                .owner_enum_hash = owner_hash,
                .from_enum_hash = from_hash,
                .name = var_name,
                .payload_ty = payload_str,
                .doc_str = var_doc,
                .flags = var_flags,
            });
        }
    } else if (item_kind == .struct_type and
        (std.mem.eql(u8, item_fqn, "cx/io.IoError") or std.mem.eql(u8, item_fqn, "cx/fs.FsError")))
    {
        try owned_err_variants.append(arena_alloc, .{
            .owner_enum_hash = owner_hash,
            .from_enum_hash = pkg_cxd_seam.computeSymbolPathHash("cx/io.IoErrorKind"),
            .name = "kind",
            .payload_ty = "IoErrorKind",
            .doc_str = "Categorized platform I/O failure class (`cx/io.IoErrorKind`).",
            .flags = pkg_cxd_seam.CXD_ERR_VAR_FROM_DELEGATE | pkg_cxd_seam.CXD_ERR_VAR_STRUCT_SUMMARY,
        });
    }

    const effective_kind: CxdSymbolKind = if (attrs.is_constructor and item_kind.isCallable())
        .constructor
    else
        item_kind;

    try cxd_builder.addSymbol(.{
        .fqn = item_fqn,
        .parent_fqn = effective_parent_fqn,
        .decl_ordinal = decl_ordinal,
        .error_type_fqn = error_type_fqn,
        .signature = final_sig,
        .summary = summary_prose,
        .file_path = file_rel_path,
        .decl_line_1b = decl_line,
        .kind = effective_kind,
        .max_subtree_bytes = attrs.max_stack_bytes,
        .inferred_effects = attrs.effects,
        .contracts_scratch = attrs.contracts,
        .entries = all_entries.items,
        .error_variants = owned_err_variants.items,
    });
}

/// Recursively indexes a slice of module- or `mod`-scoped CST items under `owner_prefix_fqn` (`depth <= 16`).
fn indexModuleItemsSliceCst(
    arena_alloc: std.mem.Allocator,
    cxd_builder: *CxdBuilder,
    source: []const u8,
    file_rel_path: []const u8,
    owner_prefix_fqn: []const u8,
    module_ordinal: u32,
    items_slice: []const CstNodeIndex,
    cst_arena: *const LosslessCstArena,
    token_buffer: *const TokenBuffer,
    file_docs: *const DocAst,
    line_index: *const LineIndex,
    local_types: *const std.StringHashMapUnmanaged([]const u8),
    imported_types: *const std.StringHashMapUnmanaged([]const u8),
    imported_mod_aliases: *const std.StringHashMapUnmanaged([]const u8),
    method_ordinals: *std.StringHashMapUnmanaged(u32),
    include_private: bool,
    error_graph_opt: ?*WorkspaceErrorGraph,
    depth: u32,
) !void {
    if (depth > 16) return;

    var mod_item_ord: u32 = 0;
    var item_children: std.ArrayListUnmanaged(CstNodeIndex) = .empty;
    var member_children: std.ArrayListUnmanaged(CstNodeIndex) = .empty;
    var sub_member_children: std.ArrayListUnmanaged(CstNodeIndex) = .empty;

    for (items_slice) |top_id| {
        const top_kind = cst_arena.getNode(top_id).kind;
        if (top_kind == .extern_block_item) {
            try collectDirectCstChildren(arena_alloc, cst_arena, top_id, &item_children);
            const block_attrs = parseExplicitAttributesFromCst(
                source,
                cst_arena,
                token_buffer,
                item_children.items,
            );
            if (block_attrs.is_doc_hidden) continue;
            const block_is_pub = hasExternalPubVisibilityCst(
                source,
                cst_arena,
                token_buffer,
                item_children.items,
            );
            for (item_children.items) |ext_child_id| {
                const ext_kind = cst_arena.getNode(ext_child_id).kind;
                const ext_sym_kind: CxdSymbolKind = switch (ext_kind) {
                    .fn_item => .function,
                    .const_item => .constant,
                    else => continue,
                };
                try collectDirectCstChildren(arena_alloc, cst_arena, ext_child_id, &sub_member_children);
                var ext_attrs = parseExplicitAttributesFromCst(
                    source,
                    cst_arena,
                    token_buffer,
                    sub_member_children.items,
                );
                if (ext_attrs.is_doc_hidden) continue;
                ext_attrs.effects.ffi = true;
                if (block_attrs.effects.unsafe_op) ext_attrs.effects.unsafe_op = true;
                const is_pub = block_is_pub or hasExternalPubVisibilityCst(
                    source,
                    cst_arena,
                    token_buffer,
                    sub_member_children.items,
                );
                if (!include_private and !is_pub) continue;

                try emitCstItemToCxdBuilder(
                    arena_alloc,
                    cxd_builder,
                    source,
                    file_rel_path,
                    owner_prefix_fqn,
                    mod_item_ord,
                    ext_child_id,
                    ext_sym_kind,
                    sub_member_children.items,
                    cst_arena,
                    token_buffer,
                    file_docs,
                    line_index,
                    local_types,
                    imported_types,
                    imported_mod_aliases,
                    ext_attrs,
                    error_graph_opt,
                );
                mod_item_ord += 1;
            }
            continue;
        }
        if (top_kind == .impl_item) {
            try collectDirectCstChildren(arena_alloc, cst_arena, top_id, &item_children);
            // Identify inherent `impl TargetType` (skip `impl Trait for TargetType` for inherent method lists):
            const ImplTargetSpec = struct {
                /// Optional module-alias prefix before `.` (`"path"` in `impl path.Path`).
                mod_alias: []const u8 = "",
                /// Unqualified target nominal or primitive type name (`"Path"` in `impl path.Path`).
                type_name: []const u8,
            };
            var has_for_kw = false;
            var impl_targets: std.ArrayListUnmanaged(ImplTargetSpec) = .empty;
            for (item_children.items) |ic_id| {
                const ic = cst_arena.getNode(ic_id);
                if (ic.subtree_size == 1 and !ic.token.isNone()) {
                    const tk = token_buffer.getToken(ic.token).kind;
                    if (tk == .kw_for) has_for_kw = true;
                    if (tk == .lbrace) break;
                }
            }
            if (has_for_kw) continue;

            var past_impl_kw = false;
            var bracket_depth: u32 = 0;
            var paren_depth: u32 = 0;
            var pending_mod_alias: []const u8 = "";
            const first_impl_tok = firstRealTokenInCst(cst_arena, token_buffer, top_id);
            const last_impl_tok = lastRealTokenInCst(cst_arena, token_buffer, top_id);
            if (!first_impl_tok.isNone() and !last_impl_tok.isNone()) {
                var tok_u32 = first_impl_tok.asInt();
                const impl_end_u32 = last_impl_tok.asInt();
                while (tok_u32 <= impl_end_u32) : (tok_u32 += 1) {
                    const tid = TokenIndex.fromInt(tok_u32);
                    const rec = token_buffer.getToken(tid);
                    if (rec.flags.is_synthesized or rec.byte_len == 0) continue;
                    if (rec.kind == .lbrace) break;
                    if (rec.kind == .kw_impl) {
                        past_impl_kw = true;
                        continue;
                    }
                    if (!past_impl_kw) continue;
                    if (rec.kind == .kw_where) break;
                    if (rec.kind == .kw_for and bracket_depth == 0 and paren_depth == 0) {
                        has_for_kw = true;
                        break;
                    }
                    // Skip `@attr` / `@attr(…)` annotations appearing inside `impl` headers:
                    if (rec.kind == .at) {
                        pending_mod_alias = "";
                        var skip_u32 = tok_u32 + 1;
                        while (skip_u32 <= impl_end_u32) : (skip_u32 += 1) {
                            const skip_rec = token_buffer.getToken(TokenIndex.fromInt(skip_u32));
                            if (skip_rec.flags.is_synthesized or skip_rec.byte_len == 0) continue;
                            if (skip_rec.kind.isIdentifier()) {
                                tok_u32 = skip_u32;
                                var arg_u32 = skip_u32 + 1;
                                while (arg_u32 <= impl_end_u32) : (arg_u32 += 1) {
                                    const arg_rec = token_buffer.getToken(TokenIndex.fromInt(arg_u32));
                                    if (arg_rec.flags.is_synthesized or arg_rec.byte_len == 0) continue;
                                    if (arg_rec.kind == .lparen) {
                                        var attr_p_depth: u32 = 1;
                                        arg_u32 += 1;
                                        while (arg_u32 <= impl_end_u32 and attr_p_depth > 0) : (arg_u32 += 1) {
                                            const inner_rec = token_buffer.getToken(TokenIndex.fromInt(arg_u32));
                                            if (inner_rec.flags.is_synthesized or inner_rec.byte_len == 0) continue;
                                            if (inner_rec.kind == .lparen) {
                                                attr_p_depth += 1;
                                            } else if (inner_rec.kind == .rparen) {
                                                attr_p_depth -= 1;
                                            }
                                        }
                                        tok_u32 = arg_u32 -| 1;
                                    }
                                    break;
                                }
                            }
                            break;
                        }
                        continue;
                    }
                    if (rec.kind == .lbracket) {
                        bracket_depth += 1;
                    } else if (rec.kind == .rbracket) {
                        bracket_depth -|= 1;
                    } else if (rec.kind == .lparen) {
                        paren_depth += 1;
                    } else if (rec.kind == .rparen) {
                        paren_depth -|= 1;
                    } else if (bracket_depth == 0 and paren_depth == 0 and
                        (rec.kind.isIdentifier() or rec.kind == .prim_type))
                    {
                        // Record module-path qualifiers preceding `.` (`impl alias.TargetType`):
                        var next_real_kind: TokenKind = .eof;
                        var peek_u32 = tok_u32 + 1;
                        while (peek_u32 <= impl_end_u32) : (peek_u32 += 1) {
                            const peek_rec = token_buffer.getToken(TokenIndex.fromInt(peek_u32));
                            if (peek_rec.flags.is_synthesized or peek_rec.byte_len == 0) continue;
                            next_real_kind = peek_rec.kind;
                            break;
                        }
                        const tok_lex = tokenLexeme(source, token_buffer, tid);
                        if (next_real_kind == .dot) {
                            pending_mod_alias = if (pending_mod_alias.len == 0)
                                tok_lex
                            else
                                try std.fmt.allocPrint(arena_alloc, "{s}/{s}", .{ pending_mod_alias, tok_lex });
                            continue;
                        }

                        const cur_alias = pending_mod_alias;
                        pending_mod_alias = "";
                        if (tok_lex.len > 0) {
                            var is_dup_target = false;
                            for (impl_targets.items) |existing_target| {
                                if (std.mem.eql(u8, existing_target.mod_alias, cur_alias) and
                                    std.mem.eql(u8, existing_target.type_name, tok_lex))
                                {
                                    is_dup_target = true;
                                    break;
                                }
                            }
                            if (!is_dup_target) {
                                try impl_targets.append(arena_alloc, .{
                                    .mod_alias = cur_alias,
                                    .type_name = tok_lex,
                                });
                            }
                        }
                    } else if (bracket_depth == 0 and paren_depth == 0 and rec.kind != .dot) {
                        pending_mod_alias = "";
                    }
                }
            }
            if (has_for_kw or impl_targets.items.len == 0) continue;

            for (item_children.items) |member_wrap_id| {
                const wrap_kind = cst_arena.getNode(member_wrap_id).kind;
                const actual_member_id = if (wrap_kind == .impl_member) blk_inner: {
                    try collectDirectCstChildren(arena_alloc, cst_arena, member_wrap_id, &member_children);
                    var found_inner: CstNodeIndex = member_wrap_id;
                    for (member_children.items) |mc_id| {
                        const mk = cst_arena.getNode(mc_id).kind;
                        if (mk == .fn_item or mk == .subscript_item or mk == .const_item or mk == .type_alias_item) {
                            found_inner = mc_id;
                            break;
                        }
                    }
                    break :blk_inner found_inner;
                } else if (wrap_kind == .fn_item or wrap_kind == .subscript_item or wrap_kind == .const_item)
                    member_wrap_id
                else
                    continue;

                try collectDirectCstChildren(arena_alloc, cst_arena, actual_member_id, &sub_member_children);
                const m_attrs = parseExplicitAttributesFromCst(
                    source,
                    cst_arena,
                    token_buffer,
                    sub_member_children.items,
                );
                if (m_attrs.is_doc_hidden) continue;
                const is_pub = hasExternalPubVisibilityCst(
                    source,
                    cst_arena,
                    token_buffer,
                    sub_member_children.items,
                );
                if (!include_private and !is_pub) continue;

                const ak = cst_arena.getNode(actual_member_id).kind;
                const m_sym_kind: CxdSymbolKind = switch (ak) {
                    .subscript_item => .subscript_decl,
                    .const_item => .constant,
                    .type_alias_item => .type_alias,
                    else => .method,
                };
                for (impl_targets.items) |target_spec| {
                    const target_ty_name = target_spec.type_name;
                    const local_owner_opt: ?[]const u8 = if (target_spec.mod_alias.len == 0)
                        local_types.get(target_ty_name)
                    else
                        null;
                    const cross_owner_fqn: ?[]const u8 = if (local_owner_opt == null) blk_cross: {
                        if (imported_types.get(target_ty_name)) |imp_fqn| break :blk_cross imp_fqn;
                        if (target_spec.mod_alias.len > 0) {
                            if (imported_mod_aliases.get(target_spec.mod_alias)) |alias_mod_fqn| {
                                break :blk_cross try std.fmt.allocPrint(
                                    arena_alloc,
                                    "{s}.{s}",
                                    .{ alias_mod_fqn, target_ty_name },
                                );
                            }
                            if (std.mem.indexOfScalar(u8, target_spec.mod_alias, '/') != null) {
                                break :blk_cross try std.fmt.allocPrint(
                                    arena_alloc,
                                    "{s}.{s}",
                                    .{ target_spec.mod_alias, target_ty_name },
                                );
                            }
                        }
                        break :blk_cross null;
                    } else null;
                    const is_cross_file_target = local_owner_opt == null and cross_owner_fqn != null;
                    const owner_fqn = local_owner_opt orelse cross_owner_fqn orelse try std.fmt.allocPrint(
                        arena_alloc,
                        "{s}.{s}",
                        .{ owner_prefix_fqn, target_ty_name },
                    );
                    const base_ord: u32 = if (is_cross_file_target)
                        (module_ordinal +| 1) *| 1024
                    else
                        0;
                    const next_ord = method_ordinals.get(owner_fqn) orelse base_ord;
                    try method_ordinals.put(arena_alloc, owner_fqn, next_ord + 1);
                    try emitCstItemToCxdBuilder(
                        arena_alloc,
                        cxd_builder,
                        source,
                        file_rel_path,
                        owner_fqn,
                        next_ord,
                        actual_member_id,
                        m_sym_kind,
                        sub_member_children.items,
                        cst_arena,
                        token_buffer,
                        file_docs,
                        line_index,
                        local_types,
                        imported_types,
                        imported_mod_aliases,
                        m_attrs,
                        error_graph_opt,
                    );
                }
            }
            continue;
        }
        if (top_kind == .mod_item) {
            try collectDirectCstChildren(arena_alloc, cst_arena, top_id, &item_children);
            const mod_attrs = parseExplicitAttributesFromCst(
                source,
                cst_arena,
                token_buffer,
                item_children.items,
            );
            if (mod_attrs.is_doc_hidden) continue;
            const mod_is_pub = hasExternalPubVisibilityCst(
                source,
                cst_arena,
                token_buffer,
                item_children.items,
            );
            if (!include_private and !mod_is_pub) continue;

            const mod_info = findDeclNameAndReturnCst(
                source,
                cst_arena,
                token_buffer,
                top_kind,
                item_children.items,
            );
            if (mod_info.name.len == 0) continue;

            try emitCstItemToCxdBuilder(
                arena_alloc,
                cxd_builder,
                source,
                file_rel_path,
                owner_prefix_fqn,
                mod_item_ord,
                top_id,
                .module,
                item_children.items,
                cst_arena,
                token_buffer,
                file_docs,
                line_index,
                local_types,
                imported_types,
                imported_mod_aliases,
                mod_attrs,
                error_graph_opt,
            );
            mod_item_ord += 1;

            var lbrace_pos: ?usize = null;
            var rbrace_pos: ?usize = null;
            for (item_children.items, 0..) |mc_id, mc_idx| {
                const mc_node = cst_arena.getNode(mc_id);
                if (mc_node.subtree_size == 1 and !mc_node.token.isNone()) {
                    const tk = token_buffer.getToken(mc_node.token).kind;
                    if (tk == .lbrace and lbrace_pos == null) {
                        lbrace_pos = mc_idx;
                    } else if (tk == .rbrace) {
                        rbrace_pos = mc_idx;
                    }
                }
            }
            if (lbrace_pos != null and rbrace_pos != null and rbrace_pos.? > lbrace_pos.? + 1) {
                const inner_items = item_children.items[lbrace_pos.? + 1 .. rbrace_pos.?];
                const child_owner_fqn = try std.fmt.allocPrint(
                    arena_alloc,
                    "{s}.{s}",
                    .{ owner_prefix_fqn, mod_info.name },
                );
                var child_local_types = try local_types.clone(arena_alloc);
                for (inner_items) |inner_id| {
                    const inner_kind = cst_arena.getNode(inner_id).kind;
                    if (inner_kind == .enum_item or inner_kind == .struct_item or
                        inner_kind == .union_item or inner_kind == .bit_field_item or
                        inner_kind == .type_alias_item)
                    {
                        try collectDirectCstChildren(arena_alloc, cst_arena, inner_id, &member_children);
                        const t_info = findDeclNameAndReturnCst(
                            source,
                            cst_arena,
                            token_buffer,
                            inner_kind,
                            member_children.items,
                        );
                        if (t_info.name.len > 0) {
                            try child_local_types.put(
                                arena_alloc,
                                t_info.name,
                                try std.fmt.allocPrint(arena_alloc, "{s}.{s}", .{ child_owner_fqn, t_info.name }),
                            );
                        }
                    }
                }
                try indexModuleItemsSliceCst(
                    arena_alloc,
                    cxd_builder,
                    source,
                    file_rel_path,
                    child_owner_fqn,
                    module_ordinal,
                    inner_items,
                    cst_arena,
                    token_buffer,
                    file_docs,
                    line_index,
                    &child_local_types,
                    imported_types,
                    imported_mod_aliases,
                    method_ordinals,
                    include_private,
                    error_graph_opt,
                    depth + 1,
                );
            }
            continue;
        }

        try collectDirectCstChildren(arena_alloc, cst_arena, top_id, &item_children);
        const sym_kind: CxdSymbolKind = if (top_kind == .struct_item) blk_struct_or_bf: {
            var resolved_sk: CxdSymbolKind = .struct_type;
            for (item_children.items) |sc_id| {
                const sc_node = cst_arena.getNode(sc_id);
                if (sc_node.kind == .struct_introducer and !sc_node.token.isNone()) {
                    if (token_buffer.getToken(sc_node.token).kind == .kw_bit_field) {
                        resolved_sk = .bit_field_type;
                    }
                    break;
                }
            }
            break :blk_struct_or_bf resolved_sk;
        } else switch (top_kind) {
            .fn_item => .function,
            .subscript_item => .subscript_decl,
            .enum_item => .enum_type,
            .union_item => .union_type,
            .bit_field_item => .bit_field_type,
            .trait_item => .trait_type,
            .type_alias_item => .type_alias,
            .const_item => .constant,
            else => continue,
        };
        const attrs = parseExplicitAttributesFromCst(source, cst_arena, token_buffer, item_children.items);
        if (attrs.is_doc_hidden) continue;
        const is_pub = hasExternalPubVisibilityCst(source, cst_arena, token_buffer, item_children.items);
        if (!include_private and !is_pub) continue;

        try emitCstItemToCxdBuilder(
            arena_alloc,
            cxd_builder,
            source,
            file_rel_path,
            owner_prefix_fqn,
            mod_item_ord,
            top_id,
            sym_kind,
            item_children.items,
            cst_arena,
            token_buffer,
            file_docs,
            line_index,
            local_types,
            imported_types,
            imported_mod_aliases,
            attrs,
            error_graph_opt,
        );
        mod_item_ord += 1;

        // Index `trait` required/default methods under `<owner_prefix_fqn>.<TraitName>`:
        if (top_kind == .trait_item) {
            const trait_info = findDeclNameAndReturnCst(
                source,
                cst_arena,
                token_buffer,
                top_kind,
                item_children.items,
            );
            if (trait_info.name.len > 0) {
                const trait_fqn = try std.fmt.allocPrint(
                    arena_alloc,
                    "{s}.{s}",
                    .{ owner_prefix_fqn, trait_info.name },
                );
                var trait_m_ord: u32 = 0;
                for (item_children.items) |tc_id| {
                    const tk = cst_arena.getNode(tc_id).kind;
                    const inner_id = if (tk == .trait_member) blk_tm: {
                        try collectDirectCstChildren(arena_alloc, cst_arena, tc_id, &member_children);
                        var picked: CstNodeIndex = tc_id;
                        for (member_children.items) |mc_id| {
                            if (cst_arena.getNode(mc_id).kind == .fn_item) {
                                picked = mc_id;
                                break;
                            }
                        }
                        break :blk_tm picked;
                    } else if (tk == .fn_item)
                        tc_id
                    else
                        continue;

                    try collectDirectCstChildren(arena_alloc, cst_arena, inner_id, &sub_member_children);
                    const tm_attrs = parseExplicitAttributesFromCst(
                        source,
                        cst_arena,
                        token_buffer,
                        sub_member_children.items,
                    );
                    if (tm_attrs.is_doc_hidden) continue;
                    try emitCstItemToCxdBuilder(
                        arena_alloc,
                        cxd_builder,
                        source,
                        file_rel_path,
                        trait_fqn,
                        trait_m_ord,
                        inner_id,
                        .method,
                        sub_member_children.items,
                        cst_arena,
                        token_buffer,
                        file_docs,
                        line_index,
                        local_types,
                        imported_types,
                        imported_mod_aliases,
                        tm_attrs,
                        error_graph_opt,
                    );
                    trait_m_ord += 1;
                }
            }
        }
    }
}

/// Resolves a workspace `.cx` module file, falling back by peeling trailing `/` segments for `snake_case` inline `mod`s.
fn resolveWorkspaceModuleOrInlineModFileAlloc(
    allocator: std.mem.Allocator,
    io: std.Io,
    module_stem: []const u8,
    symbol_tail: []const u8,
    allow_internal_core: bool,
) !?struct { disk_path: []u8, effective_mod_fqn: []u8, effective_sym_tail: []u8 } {
    if (try resolveWorkspaceModuleFilePathAlloc(allocator, io, module_stem, allow_internal_core)) |direct_hit| {
        errdefer {
            allocator.free(direct_hit.disk_path);
            allocator.free(direct_hit.effective_mod_fqn);
        }
        return .{
            .disk_path = direct_hit.disk_path,
            .effective_mod_fqn = direct_hit.effective_mod_fqn,
            .effective_sym_tail = try allocator.dupe(u8, symbol_tail),
        };
    }

    var cur_stem = module_stem;
    while (std.mem.lastIndexOfScalar(u8, cur_stem, '/')) |slash_i| {
        const parent_stem = cur_stem[0..slash_i];
        const inline_mod_suffix = module_stem[slash_i + 1 ..];
        cur_stem = parent_stem;
        if (parent_stem.len == 0 or inline_mod_suffix.len == 0) continue;

        if (try resolveWorkspaceModuleFilePathAlloc(allocator, io, parent_stem, allow_internal_core)) |parent_hit| {
            errdefer {
                allocator.free(parent_hit.disk_path);
                allocator.free(parent_hit.effective_mod_fqn);
            }
            const dot_tail = try std.fmt.allocPrint(
                allocator,
                "{s}{s}{s}",
                .{
                    inline_mod_suffix,
                    if (symbol_tail.len > 0) "." else "",
                    symbol_tail,
                },
            );
            for (dot_tail[0..inline_mod_suffix.len]) |*ch_ptr| {
                if (ch_ptr.* == '/') ch_ptr.* = '.';
            }
            return .{
                .disk_path = parent_hit.disk_path,
                .effective_mod_fqn = parent_hit.effective_mod_fqn,
                .effective_sym_tail = dot_tail,
            };
        }
    }
    return null;
}

/// Classifies whether `disk_path` targets the repository `core/` kernel or `stdlib/cx/` tree.
fn classifyStdCoreTargetDiskPath(
    disk_path: []const u8,
    repo_prefix_opt: ?[]const u8,
    allow_internal_core: bool,
) struct { is_std_core_pkg: bool, is_core_kernel: bool } {
    var norm_buf: [512]u8 = undefined;
    const clamped_len = @min(disk_path.len, norm_buf.len);
    for (disk_path[0..clamped_len], 0..) |ch_b, idx| {
        norm_buf[idx] = if (ch_b == '\\') '/' else ch_b;
    }
    var rel_view: []const u8 = norm_buf[0..clamped_len];
    if (std.mem.startsWith(u8, rel_view, "./")) {
        rel_view = rel_view[2..];
    }
    if (repo_prefix_opt) |raw_prefix| {
        var pref_buf: [512]u8 = undefined;
        const pref_len = @min(raw_prefix.len, pref_buf.len);
        for (raw_prefix[0..pref_len], 0..) |ch_b, idx| {
            pref_buf[idx] = if (ch_b == '\\') '/' else ch_b;
        }
        var norm_pref: []const u8 = pref_buf[0..pref_len];
        if (std.mem.startsWith(u8, norm_pref, "./")) {
            norm_pref = norm_pref[2..];
        }
        if (norm_pref.len > 0 and std.mem.startsWith(u8, rel_view, norm_pref)) {
            rel_view = std.mem.trimStart(u8, rel_view[norm_pref.len..], "/");
        }
    }

    const is_core_path = std.mem.startsWith(u8, rel_view, "core/") or
        (allow_internal_core and std.mem.indexOf(u8, rel_view, "/core/") != null);
    if (allow_internal_core and is_core_path) {
        return .{ .is_std_core_pkg = true, .is_core_kernel = true };
    }

    const can_mount_stdlib_cx = allow_internal_core or repo_prefix_opt != null;
    const is_stdlib_cx_path = std.mem.startsWith(u8, rel_view, "stdlib/cx/") or
        (allow_internal_core and std.mem.indexOf(u8, rel_view, "/stdlib/cx/") != null);
    if (can_mount_stdlib_cx and is_stdlib_cx_path) {
        return .{ .is_std_core_pkg = true, .is_core_kernel = false };
    }
    return .{ .is_std_core_pkg = false, .is_core_kernel = false };
}

/// Returns `true` when `fn_rec` lives inside an inline `mod` chain matching `mod_chain_prefix` (`"Hex"` or `"Outer.Inner"`).
fn isInlineModFnMatchingChain(
    sym_table: *const symbol_resolver.SymbolTable,
    root_mod_scope: mem_foundation.ScopeId,
    root_mod_name: []const u8,
    fn_rec: symbol_resolver.SymbolRecord,
    mod_chain_prefix: []const u8,
) bool {
    var mod_segments: [16][]const u8 = undefined;
    var seg_len: usize = 0;
    var cur_scope = fn_rec.scope_id;
    var depth: usize = 0;
    while (!cur_scope.isNone() and depth < 16) : (depth += 1) {
        if (cur_scope == root_mod_scope) {
            mod_segments[seg_len] = root_mod_name;
            seg_len += 1;
            break;
        }
        const parent_scope = sym_table.scope_arena.getScope(cur_scope).parent;
        if (parent_scope.isNone()) return false;
        var matched_name: []const u8 = "";
        for (sym_table.getScopeMembers(parent_scope)) |mem_idx| {
            const mem_rec = sym_table.getSymbol(mem_idx).*;
            if (mem_rec.kind == .module_sym and mem_rec.target_scope == cur_scope) {
                matched_name = mem_rec.name_text;
                break;
            }
        }
        if (matched_name.len == 0) return false;
        mod_segments[seg_len] = matched_name;
        seg_len += 1;
        cur_scope = parent_scope;
    }
    if (seg_len == 0) return false;

    var offset: usize = 0;
    var rev_idx: usize = seg_len;
    while (rev_idx > 0) {
        rev_idx -= 1;
        const seg = mod_segments[rev_idx];
        if (rev_idx + 1 < seg_len) {
            if (offset >= mod_chain_prefix.len or mod_chain_prefix[offset] != '.') return false;
            offset += 1;
        }
        if (offset + seg.len > mod_chain_prefix.len) return false;
        if (!std.mem.eql(u8, mod_chain_prefix[offset .. offset + seg.len], seg)) return false;
        offset += seg.len;
    }
    return offset == mod_chain_prefix.len;
}

/// Parses a single `.cx` module file via `LosslessCstArena` + `DocAst` (`O(1)` body skip) into `cxd_builder`.
fn indexModuleSourceIntoCxdBuilder(
    allocator: std.mem.Allocator,
    cxd_builder: *CxdBuilder,
    source: []const u8,
    file_rel_path: []const u8,
    module_fqn: []const u8,
    module_ordinal: u32,
    include_private: bool,
) !void {
    return indexModuleSourceIntoCxdBuilderWithErrorGraph(
        allocator,
        cxd_builder,
        source,
        file_rel_path,
        module_fqn,
        module_ordinal,
        include_private,
        null,
    );
}

/// Parses a `.cx` module file into `cxd_builder`, optionally recording `T!E` / `@from` edges into `error_graph_opt`.
fn indexModuleSourceIntoCxdBuilderWithErrorGraph(
    allocator: std.mem.Allocator,
    cxd_builder: *CxdBuilder,
    source: []const u8,
    file_rel_path: []const u8,
    module_fqn: []const u8,
    module_ordinal: u32,
    include_private: bool,
    error_graph_opt: ?*WorkspaceErrorGraph,
) !void {
    var scratch_arena = BumpArena.init(allocator);
    defer scratch_arena.deinit();
    const arena_alloc = scratch_arena.asAllocator();

    var token_buffer = TokenBuffer.init(allocator);
    defer token_buffer.deinit();
    var cst_arena = LosslessCstArena.init(allocator);
    defer cst_arena.deinit();
    var ast_arena = AstArena.init(allocator);
    defer ast_arena.deinit();

    const synthetic_fid = FileId.fromInt(0);
    _ = parser.parseSource(
        source,
        synthetic_fid,
        &token_buffer,
        &cst_arena,
        &ast_arena,
        null,
        null,
    ) catch {};

    var file_docs = try doc_ast.parseFileDocAst(
        allocator,
        synthetic_fid,
        source,
        &token_buffer,
        &cst_arena,
        &ast_arena,
    );
    defer file_docs.deinit();

    var line_index = try LineIndex.build(allocator, source);
    defer line_index.deinit(allocator);

    const mod_summary = try extractDocBlockProseAlloc(
        arena_alloc,
        source,
        &file_docs,
        file_docs.module_doc_block,
    );
    const mod_sig = try std.fmt.allocPrint(arena_alloc, "module {s}", .{module_fqn});
    try cxd_builder.addSymbol(.{
        .fqn = module_fqn,
        .parent_fqn = "",
        .decl_ordinal = module_ordinal,
        .signature = mod_sig,
        .summary = mod_summary,
        .file_path = file_rel_path,
        .decl_line_1b = 1,
        .kind = .module,
    });

    if (cst_arena.countNodes() == 0) return;
    var root_children: std.ArrayListUnmanaged(CstNodeIndex) = .empty;
    try collectDirectCstChildren(arena_alloc, &cst_arena, CstNodeIndex.fromInt(0), &root_children);

    // Pre-collect local nominal types and imported types for cross-module `T!E` resolution:
    var local_types: std.StringHashMapUnmanaged([]const u8) = .empty;
    var item_children: std.ArrayListUnmanaged(CstNodeIndex) = .empty;
    for (root_children.items) |top_id| {
        const top_kind = cst_arena.getNode(top_id).kind;
        if (top_kind == .enum_item or top_kind == .struct_item or top_kind == .union_item or
            top_kind == .bit_field_item or top_kind == .type_alias_item)
        {
            try collectDirectCstChildren(arena_alloc, &cst_arena, top_id, &item_children);
            const info = findDeclNameAndReturnCst(source, &cst_arena, &token_buffer, top_kind, item_children.items);
            if (info.name.len > 0) {
                try local_types.put(
                    arena_alloc,
                    info.name,
                    try std.fmt.allocPrint(arena_alloc, "{s}.{s}", .{ module_fqn, info.name }),
                );
            }
        }
    }

    var imported_types: std.StringHashMapUnmanaged([]const u8) = .empty;
    var imported_mod_aliases: std.StringHashMapUnmanaged([]const u8) = .empty;
    try collectTopLevelUseTypeMap(
        arena_alloc,
        source,
        &cst_arena,
        &token_buffer,
        module_fqn,
        file_rel_path,
        &imported_types,
        &imported_mod_aliases,
    );

    var method_ordinals: std.StringHashMapUnmanaged(u32) = .empty;
    try indexModuleItemsSliceCst(
        arena_alloc,
        cxd_builder,
        source,
        file_rel_path,
        module_fqn,
        module_ordinal,
        root_children.items,
        &cst_arena,
        &token_buffer,
        &file_docs,
        &line_index,
        &local_types,
        &imported_types,
        &imported_mod_aliases,
        &method_ordinals,
        include_private,
        error_graph_opt,
        0,
    );
}

// ------------ Stdlib, Package & Workspace Loaders -------------

/// Discovers the repository prefix containing `core/lib.cx` and `stdlib/cx/lib.cx`.
fn resolveStdlibRootPrefixAlloc(allocator: std.mem.Allocator, io: std.Io) !?[]u8 {
    if (std.Io.Dir.cwd().openFile(io, "core/lib.cx", .{ .mode = .read_only })) |cwd_file| {
        cwd_file.close(io);
        return try allocator.dupe(u8, "");
    } else |_| {}

    const exe_dir = std.process.executableDirPathAlloc(io, allocator) catch return null;
    defer allocator.free(exe_dir);

    const rel_parents = [_][]const u8{ "..", "../..", "../../.." };
    for (rel_parents) |rel_up| {
        const prefix = try std.fmt.allocPrint(allocator, "{s}/{s}/", .{ exe_dir, rel_up });
        const probe_path = try std.fmt.allocPrint(allocator, "{s}core/lib.cx", .{prefix});
        defer allocator.free(probe_path);
        if (std.Io.Dir.cwd().openFile(io, probe_path, .{ .mode = .read_only })) |opened| {
            opened.close(io);
            return prefix;
        } else |_| {
            allocator.free(prefix);
        }
    }
    return null;
}

/// Loads or cold-builds the `STD_CORE_CANONICAL_MODULES` `.cxd` sidecar via `PkgCache` (`< 1 ms` warm).
fn loadOrBuildStdlibCxdBundle(
    allocator: std.mem.Allocator,
    io: std.Io,
    cache_opt: ?*pkg_cache.PkgCache,
    corex_version: []const u8,
) !?LoadedCxdBundle {
    const repo_prefix = (try resolveStdlibRootPrefixAlloc(allocator, io)) orelse return null;
    defer allocator.free(repo_prefix);

    // [1] Fast metadata-only `statFile` key (`< 0.4 ms`, `0` file reads on warm `.cxd` cache hit):
    var key_hasher = std.crypto.hash.Blake3.init(.{});
    key_hasher.update(STDLIB_CXD_CACHE_DOMAIN);
    key_hasher.update(&.{0});
    key_hasher.update(corex_version);
    key_hasher.update(&.{0});

    for (query_db.STD_CORE_CANONICAL_MODULES) |rel_mod| {
        const disk_path = try std.fmt.allocPrint(allocator, "{s}{s}", .{ repo_prefix, rel_mod });
        defer allocator.free(disk_path);
        const file_stat = std.Io.Dir.cwd().statFile(io, disk_path, .{}) catch return null;
        key_hasher.update(rel_mod);
        var meta_le: [20]u8 = undefined;
        std.mem.writeInt(u64, meta_le[0..8], file_stat.size, .little);
        std.mem.writeInt(i96, meta_le[8..20], file_stat.mtime.nanoseconds, .little);
        key_hasher.update(&meta_le);
    }

    var stdlib_key: [32]u8 = undefined;
    key_hasher.final(&stdlib_key);

    if (cache_opt) |cache| {
        if (cache.loadOptionalVerifiedCxdSidecarWithCxi(io, stdlib_key, stdlib_key, null, Span.ZERO) catch null) |hit| {
            return .{
                .view = hit.view,
                .owned_bytes = hit.owned_bytes,
            };
        }
    }

    // [2] Cold cache miss: read `STD_CORE_CANONICAL_MODULES` sources, build `.cxd`, and atomically publish:
    var mod_contents: [query_db.STD_CORE_CANONICAL_MODULES.len][]u8 = undefined;
    var loaded_count: usize = 0;
    defer {
        for (mod_contents[0..loaded_count]) |buf| allocator.free(buf);
    }
    for (query_db.STD_CORE_CANONICAL_MODULES, 0..) |rel_mod, idx| {
        const disk_path = try std.fmt.allocPrint(allocator, "{s}{s}", .{ repo_prefix, rel_mod });
        defer allocator.free(disk_path);
        mod_contents[idx] = std.Io.Dir.cwd().readFileAlloc(
            io,
            disk_path,
            allocator,
            .limited(16 * 1024 * 1024),
        ) catch return null;
        loaded_count = idx + 1;
    }

    var builder = CxdBuilder.init(allocator);
    defer builder.deinit();

    var mod_ord: u32 = 0;
    for (query_db.STD_CORE_CANONICAL_MODULES, 0..) |rel_mod, idx| {
        const mod_fqn = stdCanonicalFileToModuleFqn(rel_mod);
        try indexModuleSourceIntoCxdBuilder(
            allocator,
            &builder,
            mod_contents[idx],
            rel_mod,
            mod_fqn,
            mod_ord,
            false,
        );
        mod_ord += 1;

        if (CORE_REEXPORTED_AS_CX_MAP.get(rel_mod)) |reexp_cx_fqn| {
            try indexModuleSourceIntoCxdBuilder(
                allocator,
                &builder,
                mod_contents[idx],
                rel_mod,
                reexp_cx_fqn,
                mod_ord,
                false,
            );
            mod_ord += 1;
        }

        // Index prelude re-exports (`cx.Vec`, `cx.Map`, `cx.Set`, `cx.String`) directly under `"cx"`:
        if (std.mem.eql(u8, rel_mod, "stdlib/cx/col.cx") or std.mem.eql(u8, rel_mod, "stdlib/cx/str.cx")) {
            // Handled seamlessly by `cx/col.*` and `cx/str.*`; also expose top-level prelude aliases:
            if (std.mem.eql(u8, rel_mod, "stdlib/cx/str.cx")) {
                try builder.addSymbol(.{
                    .fqn = "cx.String",
                    .parent_fqn = "cx",
                    .decl_ordinal = 900,
                    .signature = "pub use cx/str.String",
                    .summary = "Prelude re-export of `cx/str.String` (24-byte SSO UTF-8 string).",
                    .file_path = "stdlib/cx/lib.cx",
                    .decl_line_1b = 31,
                    .kind = .type_alias,
                });
            } else {
                const col_aliases = [_]struct { name: []const u8, ord: u32, desc: []const u8 }{
                    .{ .name = "Map", .ord = 901, .desc = "Prelude re-export of `cx/col.Map` (SIMD SwissTable hash map)." },
                    .{ .name = "Set", .ord = 902, .desc = "Prelude re-export of `cx/col.Set` (SIMD SwissTable hash set)." },
                    .{ .name = "Vec", .ord = 903, .desc = "Prelude re-export of `cx/col.Vec` (contiguous growable array)." },
                };
                for (col_aliases) |alias_item| {
                    const fqn_str = try std.fmt.allocPrint(allocator, "cx.{s}", .{alias_item.name});
                    defer allocator.free(fqn_str);
                    const sig_str = try std.fmt.allocPrint(allocator, "pub use cx/col.{s}", .{alias_item.name});
                    defer allocator.free(sig_str);
                    try builder.addSymbol(.{
                        .fqn = fqn_str,
                        .parent_fqn = "cx",
                        .decl_ordinal = alias_item.ord,
                        .signature = sig_str,
                        .summary = alias_item.desc,
                        .file_path = "stdlib/cx/lib.cx",
                        .decl_line_1b = 19,
                        .kind = .type_alias,
                    });
                }
            }
        }
    }

    const cxd_bytes = try builder.finishAlloc(allocator, stdlib_key);
    errdefer allocator.free(cxd_bytes);
    if (cache_opt) |cache| {
        cache.replaceCxdSidecar(io, stdlib_key, cxd_bytes) catch {};
    }
    const parsed_view = try CxdView.parseAndValidate(cxd_bytes);
    return .{
        .view = parsed_view,
        .owned_bytes = cxd_bytes,
    };
}

/// Returns `true` when `rel_under_src` (`"internal/x.cx"`, `"bin/tool.cx"`, `"main.cx"`) is excluded from package docs.
fn shouldSkipIndexedPackageRelPath(rel_under_src: []const u8, is_external_pkg: bool) bool {
    if (!std.mem.endsWith(u8, rel_under_src, ".cx")) return true;
    const stem = rel_under_src[0 .. rel_under_src.len - ".cx".len];
    if (symbol_resolver.findInternalJailOwnerPrefix(stem) != null) return true;
    if (is_external_pkg) {
        if (std.mem.eql(u8, stem, "main") or
            std.mem.eql(u8, stem, "bin") or
            std.mem.startsWith(u8, stem, "bin/"))
        {
            return true;
        }
    }
    return false;
}

/// Walks `<dir_root>` for `.cx` files and indexes their public symbols into `builder` under `<pkg_prefix>`.
fn indexDirectoryPackageIntoBuilder(
    allocator: std.mem.Allocator,
    io: std.Io,
    builder: *CxdBuilder,
    dir_root: []const u8,
    pkg_prefix: []const u8,
    include_private: bool,
) !u32 {
    const src_sub = if (dir_root.len == 0 or std.mem.eql(u8, dir_root, "."))
        try allocator.dupe(u8, "src")
    else
        try std.fmt.allocPrint(allocator, "{s}/src", .{std.mem.trimEnd(u8, dir_root, "/\\")});
    defer allocator.free(src_sub);

    var opened_dir = std.Io.Dir.cwd().openDir(io, src_sub, .{ .iterate = true }) catch return 0;
    defer opened_dir.close(io);

    var rel_files: std.ArrayListUnmanaged([]u8) = .empty;
    defer {
        for (rel_files.items) |owned_p| allocator.free(owned_p);
        rel_files.deinit(allocator);
    }

    const is_external_pkg = pkg_prefix.len > 0;
    if (opened_dir.walk(allocator)) |walker_val| {
        var walker = walker_val;
        defer walker.deinit();
        while (walker.next(io) catch null) |entry| {
            if (entry.kind != .file or !std.mem.endsWith(u8, entry.path, ".cx")) continue;
            const norm = try allocator.dupe(u8, entry.path);
            for (norm) |*ch_ptr| {
                if (ch_ptr.* == '\\') ch_ptr.* = '/';
            }
            if (shouldSkipIndexedPackageRelPath(norm, is_external_pkg)) {
                allocator.free(norm);
                continue;
            }
            try rel_files.append(allocator, norm);
            if (rel_files.items.len >= MAX_DOC_PACKAGE_FILES) break;
        }
    } else |_| {}

    std.mem.sort([]u8, rel_files.items, {}, struct {
        /// Sorts discovered `.cx` relative paths lexicographically for deterministic `.cxd` module ordinals.
        fn lessThan(_: void, lhs: []u8, rhs: []u8) bool {
            return std.mem.order(u8, lhs, rhs) == .lt;
        }
    }.lessThan);

    var indexed_mods: u32 = 0;
    var total_indexed_bytes: usize = 0;
    for (rel_files.items) |rel_cx| {
        if (indexed_mods >= MAX_DOC_PACKAGE_FILES) break;
        const full_path = try std.fmt.allocPrint(allocator, "{s}/{s}", .{ src_sub, rel_cx });
        defer allocator.free(full_path);
        const content = std.Io.Dir.cwd().readFileAlloc(
            io,
            full_path,
            allocator,
            .limited(16 * 1024 * 1024),
        ) catch continue;
        defer allocator.free(content);

        if (content.len > MAX_DOC_PACKAGE_TOTAL_BYTES -| total_indexed_bytes) break;
        total_indexed_bytes += content.len;

        const stem = rel_cx[0 .. rel_cx.len - ".cx".len];
        const mod_fqn = if (std.mem.eql(u8, stem, "lib") or std.mem.eql(u8, stem, "main"))
            (if (pkg_prefix.len > 0)
                try allocator.dupe(u8, pkg_prefix)
            else
                try allocator.dupe(u8, stem))
        else if (pkg_prefix.len > 0)
            try std.fmt.allocPrint(allocator, "{s}/{s}", .{ pkg_prefix, stem })
        else
            try allocator.dupe(u8, stem);
        defer allocator.free(mod_fqn);

        try indexModuleSourceIntoCxdBuilder(
            allocator,
            builder,
            content,
            full_path,
            mod_fqn,
            indexed_mods,
            include_private,
        );
        indexed_mods += 1;
    }
    return indexed_mods;
}

/// Loads or builds a dependency `--pkg <dep>` `.cxd` bundle from `corex.toml` (`path`) or `corex.lock` (`tree_hash`).
fn loadOrBuildDependencyPkgCxdBundle(
    allocator: std.mem.Allocator,
    io: std.Io,
    cache_opt: ?*pkg_cache.PkgCache,
    dep_query_name: []const u8,
) !?LoadedCxdBundle {
    var arena = BumpArena.init(allocator);
    defer arena.deinit();
    var interner = try StringInterner.init(allocator);
    defer interner.deinit();

    // Normalize `snake_case` or `kebab-case` dependency selector to `kebab-case`:
    var dep_kebab_buf: [64]u8 = undefined;
    const clamped_len = @min(dep_query_name.len, dep_kebab_buf.len);
    for (dep_query_name[0..clamped_len], 0..) |ch_b, i| {
        dep_kebab_buf[i] = if (ch_b == '_') '-' else std.ascii.toLower(ch_b);
    }
    const dep_kebab = dep_kebab_buf[0..clamped_len];

    var dep_snake_buf: [64]u8 = undefined;
    for (dep_kebab, 0..) |ch_b, i| {
        dep_snake_buf[i] = if (ch_b == '-') '_' else ch_b;
    }
    const dep_snake = dep_snake_buf[0..clamped_len];

    // [1] Probe `corex.toml` for a local `path = "…"` dependency matching `dep_kebab`:
    if (std.Io.Dir.cwd().readFileAlloc(io, "corex.toml", allocator, .limited(1024 * 1024))) |toml_bytes| {
        defer allocator.free(toml_bytes);
        var default_cfg = pkg_manifest.CfgEnv{};
        if (pkg_manifest.parseManifest(
            allocator,
            &arena,
            &interner,
            FileId.fromInt(0),
            toml_bytes,
            &default_cfg,
            null,
        )) |parsed_res_val| {
            var parsed_res = parsed_res_val;
            defer parsed_res.doc.deinit(allocator);
            for (parsed_res.manifest.dependencies) |dep_spec| {
                const alias_k = interner.get(dep_spec.alias_kebab);
                const pkg_k = interner.get(dep_spec.package_kebab);
                if (std.mem.eql(u8, alias_k, dep_kebab) or std.mem.eql(u8, pkg_k, dep_kebab)) {
                    if (dep_spec.source == .path) {
                        const rel_dir = interner.get(dep_spec.source.path.rel_path);
                        var builder = CxdBuilder.init(allocator);
                        defer builder.deinit();
                        if ((try indexDirectoryPackageIntoBuilder(
                            allocator,
                            io,
                            &builder,
                            rel_dir,
                            dep_snake,
                            false,
                        )) > 0) {
                            const bytes = try builder.finishAlloc(allocator, @splat(0));
                            errdefer allocator.free(bytes);
                            return .{
                                .view = try CxdView.parseAndValidate(bytes),
                                .owned_bytes = bytes,
                            };
                        }
                    }
                }
            }
        } else |_| {}
    } else |_| {}

    // [2] Probe `corex.lock` + `PkgCache` for a content-addressed `.cxtree` dependency keyed by `tree_hash`:
    const cache = cache_opt orelse return null;
    const lock_bytes = std.Io.Dir.cwd().readFileAlloc(
        io,
        "corex.lock",
        allocator,
        .limited(1024 * 1024),
    ) catch return null;
    defer allocator.free(lock_bytes);

    const lockfile = (pkg_manifest.parseLockfile(
        allocator,
        &arena,
        &interner,
        FileId.fromInt(0),
        lock_bytes,
        null,
        null,
    ) catch null) orelse return null;

    for (lockfile.packages) |locked_pkg| {
        if (!std.mem.eql(u8, interner.get(locked_pkg.name), dep_kebab)) continue;
        if (cache.loadOptionalVerifiedCxdSidecarWithCxi(
            io,
            locked_pkg.tree_hash,
            locked_pkg.cxi_blake3,
            null,
            Span.ZERO,
        ) catch null) |hit| {
            return .{
                .view = hit.view,
                .owned_bytes = hit.owned_bytes,
            };
        }

        const cxtree_res = cache.asVerifiedCxTreeSlice(io, locked_pkg.tree_hash, null, Span.ZERO) catch continue;
        defer if (cxtree_res.owned_fallback) |fb| allocator.free(fb);
        const tree_view = vfs_sourcemap.validateCxTreeBytes(allocator, cxtree_res.bytes) catch continue;

        var builder = CxdBuilder.init(allocator);
        defer builder.deinit();
        var mod_ord: u32 = 0;
        var total_indexed_bytes: usize = 0;
        for (tree_view.entries) |tree_entry| {
            if (mod_ord >= MAX_DOC_PACKAGE_FILES) break;
            const rel_p = tree_view.asEntryPath(tree_entry);
            if (!std.mem.startsWith(u8, rel_p, "src/") or !std.mem.endsWith(u8, rel_p, ".cx")) continue;
            const rel_under_src = rel_p["src/".len..];
            if (shouldSkipIndexedPackageRelPath(rel_under_src, true)) continue;
            if (tree_entry.file_size > 16 * 1024 * 1024) continue;
            if (tree_entry.file_size > MAX_DOC_PACKAGE_TOTAL_BYTES -| total_indexed_bytes) break;

            const blob_bytes = cache.readVerifiedBlobAlloc(io, tree_entry.file_blake3, null, Span.ZERO) catch continue;
            defer allocator.free(blob_bytes);
            if (blob_bytes.len > MAX_DOC_PACKAGE_TOTAL_BYTES -| total_indexed_bytes) break;
            total_indexed_bytes += blob_bytes.len;

            const stem = rel_under_src[0 .. rel_under_src.len - ".cx".len];
            const mod_fqn = if (std.mem.eql(u8, stem, "lib"))
                try allocator.dupe(u8, dep_snake)
            else
                try std.fmt.allocPrint(allocator, "{s}/{s}", .{ dep_snake, stem });
            defer allocator.free(mod_fqn);

            try indexModuleSourceIntoCxdBuilder(
                allocator,
                &builder,
                blob_bytes,
                rel_p,
                mod_fqn,
                mod_ord,
                false,
            );
            mod_ord += 1;
        }
        if (mod_ord == 0) continue;

        const cxd_bytes = try builder.finishAlloc(allocator, locked_pkg.cxi_blake3);
        errdefer allocator.free(cxd_bytes);
        cache.replaceCxdSidecar(io, locked_pkg.tree_hash, cxd_bytes) catch {};
        return .{
            .view = try CxdView.parseAndValidate(cxd_bytes),
            .owned_bytes = cxd_bytes,
        };
    }
    return null;
}

/// Returns `true` if `rel_path` exists as an openable regular file in the current working directory.
fn hasCwdFile(io: std.Io, rel_path: []const u8) bool {
    if (std.Io.Dir.cwd().openFile(io, rel_path, .{
        .mode = .read_only,
        .allow_directory = false,
    })) |opened_file| {
        opened_file.close(io);
        return true;
    } else |_| {
        return false;
    }
}

/// Reads `corex.toml` in CWD and returns `[package].name` normalized to `snake_case` (`null` if absent).
fn readWorkspacePackageNameSnakeAlloc(allocator: std.mem.Allocator, io: std.Io) !?[]u8 {
    const toml_bytes = std.Io.Dir.cwd().readFileAlloc(
        io,
        "corex.toml",
        allocator,
        .limited(1024 * 1024),
    ) catch return null;
    defer allocator.free(toml_bytes);

    var arena = BumpArena.init(allocator);
    defer arena.deinit();
    var interner = try StringInterner.init(allocator);
    defer interner.deinit();
    var default_cfg = pkg_manifest.CfgEnv{};

    var parsed_res = pkg_manifest.parseManifest(
        allocator,
        &arena,
        &interner,
        FileId.fromInt(0),
        toml_bytes,
        &default_cfg,
        null,
    ) catch return null;
    defer parsed_res.doc.deinit(allocator);

    const pkg_meta = parsed_res.manifest.package orelse return null;
    const mod_snake = interner.get(pkg_meta.module_snake);
    if (mod_snake.len == 0) return null;
    return try allocator.dupe(u8, mod_snake);
}

/// Maps a workspace `1 File = 1 Module` stem (`"net"`, `"my_app/net"`, `"main"`) directly to its `.cx` path in $O(1)$.
fn resolveWorkspaceModuleFilePathAlloc(
    allocator: std.mem.Allocator,
    io: std.Io,
    module_stem: []const u8,
    allow_internal_core: bool,
) !?struct { disk_path: []u8, effective_mod_fqn: []u8 } {
    var trimmed = std.mem.trim(u8, module_stem, " \t");
    if (std.mem.startsWith(u8, trimmed, "./")) trimmed = trimmed[2..];
    if (std.mem.startsWith(u8, trimmed, "pkg/")) trimmed = trimmed[4..];
    if (trimmed.len == 0) return null;

    if (std.mem.endsWith(u8, trimmed, ".cx")) {
        const is_root_core_file = std.mem.eql(u8, trimmed, "core.cx") or
            std.mem.startsWith(u8, trimmed, "core/");
        if (allow_internal_core or !is_root_core_file) {
            if (hasCwdFile(io, trimmed)) {
                var clean_mod = trimmed[0 .. trimmed.len - ".cx".len];
                if (std.mem.startsWith(u8, clean_mod, "src/")) clean_mod = clean_mod["src/".len..];
                return .{
                    .disk_path = try allocator.dupe(u8, trimmed),
                    .effective_mod_fqn = try allocator.dupe(u8, clean_mod),
                };
            }
        }
    }

    const src_cand = try std.fmt.allocPrint(allocator, "src/{s}.cx", .{trimmed});
    if (hasCwdFile(io, src_cand)) {
        return .{
            .disk_path = src_cand,
            .effective_mod_fqn = try allocator.dupe(u8, trimmed),
        };
    }
    allocator.free(src_cand);

    const is_root_core_stem = std.mem.eql(u8, trimmed, "core") or
        std.mem.startsWith(u8, trimmed, "core/");
    if (allow_internal_core or !is_root_core_stem) {
        const direct_cand = try std.fmt.allocPrint(allocator, "{s}.cx", .{trimmed});
        if (hasCwdFile(io, direct_cand)) {
            return .{
                .disk_path = direct_cand,
                .effective_mod_fqn = try allocator.dupe(u8, trimmed),
            };
        }
        allocator.free(direct_cand);
    }

    // Handle `<pkg_name>/<sub_mod>` strictly when `<pkg_name>` matches workspace `[package].name` (`snake_case`):
    if (std.mem.indexOfScalar(u8, trimmed, '/')) |slash_i| {
        const cand_pkg_prefix = trimmed[0..slash_i];
        const sub_mod = trimmed[slash_i + 1 ..];
        if (cand_pkg_prefix.len > 0 and sub_mod.len > 0) {
            if (try readWorkspacePackageNameSnakeAlloc(allocator, io)) |ws_pkg_snake| {
                defer allocator.free(ws_pkg_snake);
                if (std.mem.eql(u8, cand_pkg_prefix, ws_pkg_snake)) {
                    const sub_cand = try std.fmt.allocPrint(allocator, "src/{s}.cx", .{sub_mod});
                    if (hasCwdFile(io, sub_cand)) {
                        return .{
                            .disk_path = sub_cand,
                            .effective_mod_fqn = try allocator.dupe(u8, trimmed),
                        };
                    }
                    allocator.free(sub_cand);
                }
            }
        }
    }

    const roots = [_]struct { path: []const u8, mod_name: []const u8 }{
        .{ .path = "src/lib.cx", .mod_name = "lib" },
        .{ .path = "src/main.cx", .mod_name = "main" },
    };
    for (roots) |root_cand| {
        if (std.mem.eql(u8, trimmed, root_cand.mod_name) and hasCwdFile(io, root_cand.path)) {
            return .{
                .disk_path = try allocator.dupe(u8, root_cand.path),
                .effective_mod_fqn = try allocator.dupe(u8, root_cand.mod_name),
            };
        }
    }
    return null;
}

/// Returns `true` when `sym_idx` (or its enclosing nominal/`impl` scope) carries uninstantiated generic parameters.
fn hasCallableGenericParams(
    sym_table: *const symbol_resolver.SymbolTable,
    type_pool: *const type_system.InternPool,
    sym_idx: symbol_resolver.SymbolIndex,
) bool {
    if (sym_idx.isNone() or sym_idx.asInt() >= sym_table.symbols.items.len) return true;
    const fn_sym = sym_table.getSymbol(sym_idx).*;
    if (fn_sym.type_id.isError() or type_pool.getFlags(fn_sym.type_id).has_type_vars) return true;
    if (sym_table.generic_param_specs.get(sym_idx.asInt())) |specs| {
        if (specs.len > 0) return true;
    }
    const scopes = [2]mem_foundation.ScopeId{ fn_sym.target_scope, fn_sym.scope_id };
    for (scopes) |scope_id| {
        if (scope_id.isNone()) continue;
        for (sym_table.getScopeMembers(scope_id)) |mem_idx| {
            const mem_kind = sym_table.getSymbol(mem_idx).kind;
            if (mem_kind == .type_param_sym or mem_kind == .const_param_sym) return true;
        }
    }
    return false;
}

/// Extracts the terminal nominal or primitive target type identifier from `target_ast_node` (`alias.Box[T]` -> `"Box"`).
fn extractImplTargetBaseName(
    source: []const u8,
    ast_arena: *const AstArena,
    cst_arena: *const LosslessCstArena,
    token_buffer: *const TokenBuffer,
    target_ast_node: mem_foundation.NodeIndex,
) []const u8 {
    if (target_ast_node.isNone() or target_ast_node.asInt() >= ast_arena.countNodes()) return "";
    const target_cst = ast_arena.getCstOrigin(target_ast_node);
    if (!target_cst.isNone() and target_cst.asInt() < cst_arena.countNodes()) {
        const start_idx: usize = target_cst.asInt();
        const root_rec = cst_arena.getNode(target_cst);
        const end_idx: usize = @min(
            start_idx + @max(@as(usize, root_rec.subtree_size), 1),
            cst_arena.countNodes(),
        );
        var last_ident: []const u8 = "";
        var cursor: usize = start_idx;
        while (cursor < end_idx) : (cursor += 1) {
            const node = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
            if ((node.kind == .attribute or
                node.kind == .type_args or
                node.kind == .type_params or
                node.kind == .where_clause) and node.subtree_size > 1)
            {
                cursor += @as(usize, node.subtree_size) - 1;
                continue;
            }
            const is_leaf = node.subtree_size <= 1 and !node.flags.is_bracketed;
            if (!is_leaf or node.flags.is_missing_or_injected or node.token.isNone()) continue;
            if (node.token.asInt() >= token_buffer.countTokens()) continue;
            const tok_kind = token_buffer.getToken(node.token).kind;
            if (tok_kind.isIdentifier() or tok_kind == .prim_type) {
                last_ident = tokenLexeme(source, token_buffer, node.token);
            }
        }
        if (last_ident.len > 0) return last_ident;
    }
    const main_tok = ast_arena.getNode(target_ast_node).main_token;
    if (!main_tok.isNone() and main_tok.asInt() < token_buffer.countTokens()) {
        const main_kind = token_buffer.getToken(main_tok).kind;
        if (main_kind.isIdentifier() or main_kind == .prim_type) {
            return tokenLexeme(source, token_buffer, main_tok);
        }
    }
    return "";
}

/// Returns `true` when `sym_u32` belongs to `entry` and its `impl` target type matches `owner_name`.
fn isImplMethodMatchingOwnerName(
    source: []const u8,
    ast_arena: *const AstArena,
    cst_arena: *const LosslessCstArena,
    token_buffer: *const TokenBuffer,
    sym_table: *const symbol_resolver.SymbolTable,
    entry: query_db.ItemTreeEntry,
    sym_u32: u32,
    owner_name: []const u8,
) bool {
    if (sym_table.impl_member_target_node.get(sym_u32)) |target_node| {
        const target_base = extractImplTargetBaseName(source, ast_arena, cst_arena, token_buffer, target_node);
        if (target_base.len > 0) {
            return std.mem.eql(u8, target_base, owner_name);
        }
    }
    return entry.name_text.len > 0 and std.mem.eql(u8, entry.name_text, owner_name);
}

/// Runs an isolated `CompilerDb` single-`DefId` SAST query, optionally mounting the full `cx` prelude umbrella.
fn tryProjectWorkspaceCallableSummaryWithMode(
    allocator: std.mem.Allocator,
    io: std.Io,
    disk_path: []const u8,
    symbol_tail: []const u8,
    allow_internal_core: bool,
    mount_full_cx_prelude: bool,
) ?struct { summary: FnRegionSummary, had_errors: bool } {
    var db = query_db.CompilerDb.init(allocator) catch return null;
    defer db.deinit();
    var source_map = VfsSourceMap.init(allocator, &db.interner);
    defer source_map.deinit(io);

    db.setVfsSourceMap(&source_map);
    db.setIncludeTests(false);
    if (allow_internal_core) {
        db.setInternalCore(true) catch {};
    }

    const repo_prefix_opt = resolveStdlibRootPrefixAlloc(allocator, io) catch null;
    defer if (repo_prefix_opt) |rp| allocator.free(rp);

    if (repo_prefix_opt) |repo_prefix| {
        const core_path = std.fmt.allocPrint(allocator, "{s}core/lib.cx", .{repo_prefix}) catch return null;
        defer allocator.free(core_path);

        if (source_map.resolveOrCreatePath(io, core_path, .std_core)) |core_fid| {
            _ = source_map.getLineIndex(core_fid) catch {};
            if (source_map.getFileSource(core_fid)) |core_src| {
                db.setFilePackageId(core_fid, .std_core) catch return null;
                db.symbol_table.markCoreKernelFile(core_fid) catch return null;
                db.setFilePath(core_fid, core_path) catch return null;
                _ = db.setInput(core_fid, core_src, .high) catch return null;
                db.registerRootModule("core", core_fid) catch return null;
            }
            if (mount_full_cx_prelude) {
                const std_path = std.fmt.allocPrint(allocator, "{s}stdlib/cx/lib.cx", .{repo_prefix}) catch return null;
                defer allocator.free(std_path);
                if (source_map.resolveOrCreatePath(io, std_path, .std_core)) |cx_fid| {
                    _ = source_map.getLineIndex(cx_fid) catch {};
                    if (source_map.getFileSource(cx_fid)) |cx_src| {
                        db.setFilePackageId(cx_fid, .std_core) catch return null;
                        db.setFilePath(cx_fid, std_path) catch return null;
                        _ = db.setInput(cx_fid, cx_src, .high) catch return null;
                        db.registerCxStdlibPreludeRoot(cx_fid) catch return null;
                        db.discoverAndMountReachableUseGraph(&.{ core_fid, cx_fid }, .{
                            .io = io,
                            .vfs_map = &source_map,
                            .stdlib_repo_prefix = repo_prefix,
                            .default_durability = .high,
                        }) catch {};
                    }
                } else |_| {}
            } else {
                db.discoverAndMountReachableUseGraph(&.{core_fid}, .{
                    .io = io,
                    .vfs_map = &source_map,
                    .stdlib_repo_prefix = repo_prefix,
                    .default_durability = .high,
                }) catch {};
            }
        } else |_| {}
    }

    const target_class = classifyStdCoreTargetDiskPath(disk_path, repo_prefix_opt, allow_internal_core);
    const target_pkg_id: vfs_sourcemap.PackageId = if (target_class.is_std_core_pkg) .std_core else .root;
    const target_fid = source_map.resolveOrCreatePath(io, disk_path, target_pkg_id) catch return null;
    _ = source_map.getLineIndex(target_fid) catch {};
    const target_src = source_map.getFileSource(target_fid) orelse return null;
    db.setFilePackageId(target_fid, target_pkg_id) catch return null;
    if (target_class.is_core_kernel) {
        db.symbol_table.markCoreKernelFile(target_fid) catch return null;
    }
    db.setFilePath(target_fid, disk_path) catch return null;
    _ = db.setInput(target_fid, target_src, if (target_class.is_std_core_pkg) .high else .low) catch return null;

    db.discoverAndMountReachableUseGraph(&.{target_fid}, .{
        .io = io,
        .vfs_map = &source_map,
        .stdlib_repo_prefix = repo_prefix_opt orelse "",
        .default_durability = .low,
    }) catch {};

    const parsed_cst = db.parseCst(target_fid) catch return null;
    if (parsed_cst.has_parse_errors or
        parsed_cst.cst_arena.has_parse_errors or
        parsed_cst.diagnostics.error_count > 0)
    {
        return null;
    }
    const lowered_ast = db.lowerAst(target_fid) catch return null;
    if (lowered_ast.has_parse_errors) return null;

    const item_tree = db.extractItemTree(target_fid) catch return null;
    const sig_art = db.resolveSignatures(target_fid) catch return null;
    if (sig_art.error_count > 0) return null;

    // Match either `impl` method (`"CowStr.as_str"`, `"u16.mix"`) or concrete top-level `fn_decl` (`"save_file"`):
    if (std.mem.indexOfScalar(u8, symbol_tail, '.')) |dot_i| {
        const owner_name = symbol_tail[0..dot_i];
        const method_name = symbol_tail[dot_i + 1 ..];
        for (item_tree.entries) |entry| {
            if (entry.kind != .impl_decl) continue;

            const pre_parsed = db.parseCst(target_fid) catch return null;
            var candidate_sym: symbol_resolver.SymbolIndex = .none;
            const pre_sym_count: u32 = @intCast(db.symbol_table.symbols.items.len);
            var pre_u32: u32 = 0;
            while (pre_u32 < pre_sym_count) : (pre_u32 += 1) {
                const sym_idx = symbol_resolver.SymbolIndex.fromInt(pre_u32);
                const sym_rec = db.symbol_table.getSymbol(sym_idx).*;
                if (sym_rec.owner_def_id != entry.def_id or sym_rec.kind != .fn_sym) continue;
                if (sym_rec.flags.is_extern or sym_rec.flags.is_prototype_only) continue;
                if (!std.mem.eql(u8, sym_rec.name_text, method_name)) continue;
                if (!isImplMethodMatchingOwnerName(
                    target_src,
                    &pre_parsed.ast_arena,
                    &pre_parsed.cst_arena,
                    &pre_parsed.token_buffer,
                    &db.symbol_table,
                    entry,
                    pre_u32,
                    owner_name,
                )) continue;
                candidate_sym = sym_idx;
                break;
            }
            if (candidate_sym.isNone()) continue;
            if (hasCallableGenericParams(&db.symbol_table, &db.type_pool, candidate_sym)) return null;

            const body_art = db.typecheckBody(entry.def_id) catch return null;
            if (body_art.error_count > 0) return null;
            const sast_art = db.verifySastMir(entry.def_id) catch return null;
            if (!sast_art.is_verified_sound or sast_art.error_count > 0) return null;

            if (db.sast_sym_summaries.get(candidate_sym.asInt())) |direct_sum| {
                return .{ .summary = direct_sum, .had_errors = false };
            }

            const post_parsed = db.parseCst(target_fid) catch return null;
            const sym_count: u32 = @intCast(db.symbol_table.symbols.items.len);
            var sym_u32: u32 = 0;
            while (sym_u32 < sym_count) : (sym_u32 += 1) {
                const sym_idx = symbol_resolver.SymbolIndex.fromInt(sym_u32);
                const sym_rec = db.symbol_table.getSymbol(sym_idx).*;
                if (sym_rec.owner_def_id != entry.def_id or sym_rec.kind != .fn_sym) continue;
                if (sym_rec.flags.is_extern or sym_rec.flags.is_prototype_only) continue;
                if (!std.mem.eql(u8, sym_rec.name_text, method_name)) continue;
                if (!isImplMethodMatchingOwnerName(
                    target_src,
                    &post_parsed.ast_arena,
                    &post_parsed.cst_arena,
                    &post_parsed.token_buffer,
                    &db.symbol_table,
                    entry,
                    sym_u32,
                    owner_name,
                )) continue;
                if (hasCallableGenericParams(&db.symbol_table, &db.type_pool, sym_idx)) return null;
                if (db.sast_sym_summaries.get(sym_u32)) |method_sum| {
                    return .{ .summary = method_sum, .had_errors = false };
                }
            }
        }

        // Also match free functions inside inline `mod` declarations (`"Hex.encode"`, `"Outer.Inner.encode"`):
        if (std.mem.lastIndexOfScalar(u8, symbol_tail, '.')) |last_dot| {
            const mod_chain = symbol_tail[0..last_dot];
            const leaf_fn_name = symbol_tail[last_dot + 1 ..];
            for (item_tree.entries) |entry| {
                if (entry.kind == .impl_decl or entry.kind == .fn_decl) continue;
                if (!std.mem.eql(u8, entry.name_text, owner_name)) continue;
                const mod_sym_idx = db.symbol_table.def_to_symbol.get(entry.def_id.asInt()) orelse continue;
                if (mod_sym_idx.isNone() or mod_sym_idx.asInt() >= db.symbol_table.symbols.items.len) continue;
                const mod_sym_rec = db.symbol_table.getSymbol(mod_sym_idx).*;
                if (mod_sym_rec.kind != .module_sym or mod_sym_rec.target_scope.isNone()) continue;

                var candidate_sym: symbol_resolver.SymbolIndex = .none;
                const pre_sym_count: u32 = @intCast(db.symbol_table.symbols.items.len);
                var pre_u32: u32 = 0;
                while (pre_u32 < pre_sym_count) : (pre_u32 += 1) {
                    const sym_idx = symbol_resolver.SymbolIndex.fromInt(pre_u32);
                    const sym_rec = db.symbol_table.getSymbol(sym_idx).*;
                    if (sym_rec.owner_def_id != entry.def_id or sym_rec.kind != .fn_sym) continue;
                    if (sym_rec.flags.is_extern or sym_rec.flags.is_prototype_only) continue;
                    if (!std.mem.eql(u8, sym_rec.name_text, leaf_fn_name)) continue;
                    if (!isInlineModFnMatchingChain(
                        &db.symbol_table,
                        mod_sym_rec.target_scope,
                        entry.name_text,
                        sym_rec,
                        mod_chain,
                    )) continue;
                    candidate_sym = sym_idx;
                    break;
                }
                if (candidate_sym.isNone()) continue;
                if (hasCallableGenericParams(&db.symbol_table, &db.type_pool, candidate_sym)) return null;

                const body_art = db.typecheckBody(entry.def_id) catch return null;
                if (body_art.error_count > 0) return null;
                const sast_art = db.verifySastMir(entry.def_id) catch return null;
                if (!sast_art.is_verified_sound or sast_art.error_count > 0) return null;

                if (db.sast_sym_summaries.get(candidate_sym.asInt())) |direct_sum| {
                    return .{ .summary = direct_sum, .had_errors = false };
                }
            }
        }
        return null;
    }

    if (item_tree.findByName(symbol_tail)) |found_entry| {
        if (found_entry.kind != .fn_decl or found_entry.body_ast_node.isNone()) return null;
        const pre_sym_idx = db.symbol_table.def_to_symbol.get(found_entry.def_id.asInt()) orelse return null;
        if (pre_sym_idx.isNone() or pre_sym_idx.asInt() >= db.symbol_table.symbols.items.len) return null;
        const pre_sym_rec = db.symbol_table.getSymbol(pre_sym_idx).*;
        if (pre_sym_rec.flags.is_extern or pre_sym_rec.flags.is_prototype_only) return null;
        if (hasCallableGenericParams(&db.symbol_table, &db.type_pool, pre_sym_idx)) return null;

        const body_art = db.typecheckBody(found_entry.def_id) catch return null;
        if (body_art.error_count > 0) return null;
        const sast_art = db.verifySastMir(found_entry.def_id) catch return null;
        if (!sast_art.is_verified_sound or sast_art.error_count > 0) return null;

        const live_sym_idx = db.symbol_table.def_to_symbol.get(found_entry.def_id.asInt()) orelse pre_sym_idx;
        const fn_sum = db.sast_sym_summaries.get(live_sym_idx.asInt()) orelse return null;
        return .{
            .summary = fn_sum,
            .had_errors = false,
        };
    }
    return null;
}

/// Projects the exact 40-byte `FnRegionSummary` for a single workspace callable via demand-first `CompilerDb` SAST.
fn tryProjectWorkspaceCallableSummary(
    allocator: std.mem.Allocator,
    io: std.Io,
    disk_path: []const u8,
    symbol_tail: []const u8,
    allow_internal_core: bool,
) ?FnRegionSummary {
    if (tryProjectWorkspaceCallableSummaryWithMode(
        allocator,
        io,
        disk_path,
        symbol_tail,
        allow_internal_core,
        false,
    )) |fast_res| {
        if (!fast_res.had_errors) return fast_res.summary;
    }
    if (tryProjectWorkspaceCallableSummaryWithMode(
        allocator,
        io,
        disk_path,
        symbol_tail,
        allow_internal_core,
        true,
    )) |full_res| {
        if (!full_res.had_errors) return full_res.summary;
    }
    return null;
}

// ------------- Inline Error-Set Expansion Engine --------------

/// Returns `true` if expanding `enum_hash` up to `MAX_ERROR_FROM_DEPTH` needs an error definition outside `view`.
fn hasExternalErrorTypeReference(
    view: CxdView,
    enum_hash: u64,
    expected_fqn_opt: ?[]const u8,
    depth: u8,
    active_chain: []const u64,
) bool {
    if (enum_hash == 0 or depth > MAX_ERROR_FROM_DEPTH) return false;
    for (active_chain) |ancestor_hash| {
        if (ancestor_hash == enum_hash) return false;
    }

    const range = view.findSymbolIndicesByHash(enum_hash);
    var found_idx_opt: ?u32 = null;
    var has_matching_non_err_sym = false;
    var offset_i: u32 = 0;
    while (offset_i < range.count) : (offset_i += 1) {
        const cand_idx = range.start + offset_i;
        if (expected_fqn_opt) |expected_fqn| {
            if (!std.mem.eql(u8, view.symbolFqn(cand_idx), expected_fqn)) continue;
        }
        if (view.metas[cand_idx].err_var_count > 0) {
            found_idx_opt = cand_idx;
            break;
        }
        has_matching_non_err_sym = true;
    }
    const found_idx = found_idx_opt orelse return !has_matching_non_err_sym;

    var next_chain_buf: [16]u64 = undefined;
    if (active_chain.len >= next_chain_buf.len) return false;
    @memcpy(next_chain_buf[0..active_chain.len], active_chain);
    next_chain_buf[active_chain.len] = enum_hash;
    const next_chain = next_chain_buf[0 .. active_chain.len + 1];

    for (view.errorVariantsForSymbol(found_idx)) |err_var| {
        if ((err_var.flags & pkg_cxd_seam.CXD_ERR_VAR_FROM_DELEGATE) == 0 or
            err_var.from_enum_hash == 0)
        {
            continue;
        }
        const is_struct_delegate = (err_var.flags & pkg_cxd_seam.CXD_ERR_VAR_STRUCT_SUMMARY) != 0;
        const next_depth: u8 = if (is_struct_delegate) depth else depth + 1;
        if (next_depth <= MAX_ERROR_FROM_DEPTH and
            hasExternalErrorTypeReference(view, err_var.from_enum_hash, null, next_depth, next_chain))
        {
            return true;
        }
    }
    return false;
}

/// Recursive worker expanding `enum_hash` error variants up to `MAX_ERROR_FROM_DEPTH` (`2`) with cycle & diamond protection.
fn expandErrorEnumHashRecursive(
    allocator: std.mem.Allocator,
    enum_hash: u64,
    expected_fqn_opt: ?[]const u8,
    outer_prefix: []const u8,
    depth: u8,
    active_chain: []const u64,
    callable_overrides: *const std.StringHashMapUnmanaged([]const u8),
    seen_labels: *std.StringHashMapUnmanaged(void),
    views: []const CxdView,
    out_expansion: *InlineErrorExpansion,
) !void {
    if (enum_hash == 0 or depth > MAX_ERROR_FROM_DEPTH) return;
    for (active_chain) |ancestor_hash| {
        if (ancestor_hash == enum_hash) return;
    }

    var found_view: ?CxdView = null;
    var found_idx: u32 = 0;
    outer_search: for (views) |view_item| {
        const range = view_item.findSymbolIndicesByHash(enum_hash);
        var off: u32 = 0;
        while (off < range.count) : (off += 1) {
            const cand_idx = range.start + off;
            if (expected_fqn_opt) |expected_fqn| {
                if (!std.mem.eql(u8, view_item.symbolFqn(cand_idx), expected_fqn)) continue;
            }
            if (view_item.metas[cand_idx].err_var_count > 0) {
                found_view = view_item;
                found_idx = cand_idx;
                break :outer_search;
            }
        }
    }
    const view = found_view orelse return;
    if (out_expansion.error_type_label.len == 0) {
        out_expansion.error_type_label = view.symbolFqn(found_idx);
    }

    var next_chain_buf: [16]u64 = undefined;
    if (active_chain.len >= next_chain_buf.len) return;
    @memcpy(next_chain_buf[0..active_chain.len], active_chain);
    next_chain_buf[active_chain.len] = enum_hash;
    const next_chain = next_chain_buf[0 .. active_chain.len + 1];

    for (view.errorVariantsForSymbol(found_idx)) |err_var| {
        const raw_name = view.errorVariantName(err_var);
        const is_from = (err_var.flags & pkg_cxd_seam.CXD_ERR_VAR_FROM_DELEGATE) != 0 and
            err_var.from_enum_hash != 0;
        const is_struct_delegate = (err_var.flags & pkg_cxd_seam.CXD_ERR_VAR_STRUCT_SUMMARY) != 0;

        if (is_from and is_struct_delegate) {
            if (depth <= MAX_ERROR_FROM_DEPTH) {
                try expandErrorEnumHashRecursive(
                    allocator,
                    err_var.from_enum_hash,
                    null,
                    outer_prefix,
                    depth,
                    next_chain,
                    callable_overrides,
                    seen_labels,
                    views,
                    out_expansion,
                );
            }
            continue;
        }

        const qualified = if (outer_prefix.len > 0)
            try std.fmt.allocPrint(allocator, "{s}.{s}", .{ outer_prefix, raw_name })
        else
            try allocator.dupe(u8, raw_name);

        if (is_from and depth < MAX_ERROR_FROM_DEPTH) {
            // If callable explicitly documented `! Outer:` without `! Outer.Inner:`, keep outer row; else unwrap:
            const direct_override = callable_overrides.get(qualified);
            var has_dotted_child_override = false;
            var ov_iter = callable_overrides.keyIterator();
            while (ov_iter.next()) |ov_key| {
                if (std.mem.startsWith(u8, ov_key.*, qualified) and
                    ov_key.*.len > qualified.len and
                    ov_key.*[qualified.len] == '.')
                {
                    has_dotted_child_override = true;
                    break;
                }
            }

            if (direct_override == null or has_dotted_child_override) {
                const before_count = out_expansion.variants.items.len + out_expansion.overflow_count;
                try expandErrorEnumHashRecursive(
                    allocator,
                    err_var.from_enum_hash,
                    null,
                    qualified,
                    depth + 1,
                    next_chain,
                    callable_overrides,
                    seen_labels,
                    views,
                    out_expansion,
                );
                if (out_expansion.variants.items.len + out_expansion.overflow_count > before_count) {
                    allocator.free(qualified);
                    continue;
                }
            }
        }

        if (seen_labels.contains(qualified)) {
            allocator.free(qualified);
            continue;
        }

        const doc_str = callable_overrides.get(qualified) orelse view.errorVariantDoc(err_var);
        const payload_str = view.errorVariantPayloadType(err_var);

        if (out_expansion.variants.items.len >= MAX_INLINE_ERR_VARIANTS) {
            const dup_seen = try allocator.dupe(u8, qualified);
            allocator.free(qualified);
            errdefer allocator.free(dup_seen);
            try seen_labels.put(allocator, dup_seen, {});
            out_expansion.overflow_count += 1;
            continue;
        }

        const seen_copy = try allocator.dupe(u8, qualified);
        errdefer allocator.free(seen_copy);
        try seen_labels.put(allocator, seen_copy, {});
        try out_expansion.variants.append(allocator, .{
            .variant_label = qualified,
            .payload_ty = payload_str,
            .doc_text = doc_str,
        });
    }
}

/// Expands inline `T!E` error variants (`<= 16`) for `symbol_idx` in `primary_view`, merging `/| ! Variant:` overrides.
fn expandInlineErrorVariants(
    allocator: std.mem.Allocator,
    primary_view: CxdView,
    symbol_idx: u32,
    views: []const CxdView,
) !InlineErrorExpansion {
    var result = InlineErrorExpansion{};
    errdefer result.deinit(allocator);

    const rec = primary_view.symbols[symbol_idx];
    var callable_overrides: std.StringHashMapUnmanaged([]const u8) = .empty;
    defer callable_overrides.deinit(allocator);

    var explicit_order: std.ArrayListUnmanaged([]const u8) = .empty;
    defer explicit_order.deinit(allocator);

    for (primary_view.entriesForSymbol(symbol_idx)) |ent| {
        if (ent.kind == .returns) {
            const ret_err = primary_view.entryType(ent);
            if (ret_err.len > 0) result.error_type_label = ret_err;
        } else if (ent.kind == .error_variant) {
            const v_name = primary_view.entryName(ent);
            if (v_name.len > 0) {
                if (!callable_overrides.contains(v_name)) {
                    try explicit_order.append(allocator, v_name);
                }
                try callable_overrides.put(allocator, v_name, primary_view.entryDoc(ent));
            }
        }
    }

    var seen_labels: std.StringHashMapUnmanaged(void) = .empty;
    defer {
        var key_it = seen_labels.keyIterator();
        while (key_it.next()) |owned_k| allocator.free(owned_k.*);
        seen_labels.deinit(allocator);
    }

    if (rec.error_enum_path_hash != 0) {
        const expected_top_fqn: ?[]const u8 = if (result.error_type_label.len > 0)
            result.error_type_label
        else
            null;
        try expandErrorEnumHashRecursive(
            allocator,
            rec.error_enum_path_hash,
            expected_top_fqn,
            "",
            0,
            &.{},
            &callable_overrides,
            &seen_labels,
            views,
            &result,
        );
    }

    // Fallback: if `E` lives in an unindexed external file, still emit any explicit `/| ! Variant:` rows on the callable:
    if (result.variants.items.len == 0 and explicit_order.items.len > 0) {
        for (explicit_order.items) |v_name| {
            if (result.variants.items.len >= MAX_INLINE_ERR_VARIANTS) {
                result.overflow_count += 1;
                continue;
            }
            try result.variants.append(allocator, .{
                .variant_label = try allocator.dupe(u8, v_name),
                .payload_ty = "",
                .doc_text = callable_overrides.get(v_name) orelse "",
            });
        }
    }
    return result;
}

// ------------- Pretty, Markdown & JSON Renderers --------------

/// Effective callable or symbol contract projection combining CST attributes with optional SAST inference.
const ResolvedContractView = struct {
    /// `true` when `no_alloc` is explicitly declared or proven by MIR SAST.
    no_alloc: bool = false,
    /// `true` when `no_panic` is explicitly declared or proven by MIR SAST.
    no_panic: bool = false,
    /// `true` when `no_block` is explicitly declared or proven by MIR SAST.
    no_block: bool = false,
    /// `true` when recursive or indirect stack usage is unbounded (`0xFFFF_FFFF`).
    is_stack_unbounded: bool = false,
    /// Worst-case call-subtree stack byte budget (`0` when unmeasured on non-SAST CST path).
    max_stack_bytes: u32 = 0,
    /// Active capability and effect bits (`fs`, `net`, `alloc`, `blocking_sync`, etc.).
    effects: EffectCapabilityMask = .{},
    /// Low 8 bits of return-borrow parameter provenance mask (`bit i` = formal param `i`).
    ret_borrow_mask: u8 = 0,
};

/// Projects `ResolvedContractView` from a `.cxd` record and an optional single-`DefId` `FnRegionSummary`.
fn resolveSymbolContracts(
    rec: CxdSymbolRecord,
    sast_summary_opt: ?FnRegionSummary,
) ResolvedContractView {
    if (sast_summary_opt) |sum| {
        const eff = EffectCapabilityMask.fromBits(sum.inferred_effects_bits | rec.inferred_effects.asBits());
        const scratch = FnContractScratchMask.fromBits(sum.contracts_scratch_bits | rec.contracts_scratch.asBits());
        const unbounded = (sum.max_subtree_bytes == FnRegionSummary.STACK_UNBOUNDED) or scratch.is_scc_recursive;
        return .{
            .no_alloc = scratch.has_no_alloc or !eff.alloc,
            .no_panic = scratch.has_no_panic or !eff.may_panic,
            .no_block = scratch.has_no_block or !eff.hasAnyBits(EffectCapabilityMask.BLOCKING_BITS),
            .is_stack_unbounded = unbounded,
            .max_stack_bytes = if (unbounded) 0 else @max(sum.max_subtree_bytes, rec.max_subtree_bytes),
            .effects = eff,
            .ret_borrow_mask = @as(u8, @truncate(sum.ret_provenance_mask)) | rec.ret_borrow_param_mask,
        };
    }
    const unbounded = rec.max_subtree_bytes == FnRegionSummary.STACK_UNBOUNDED or
        rec.contracts_scratch.is_scc_recursive;
    return .{
        .no_alloc = rec.contracts_scratch.has_no_alloc,
        .no_panic = rec.contracts_scratch.has_no_panic,
        .no_block = rec.contracts_scratch.has_no_block,
        .is_stack_unbounded = unbounded,
        .max_stack_bytes = if (unbounded) 0 else rec.max_subtree_bytes,
        .effects = rec.inferred_effects,
        .ret_borrow_mask = rec.ret_borrow_param_mask,
    };
}

/// Formats a compact bracketed contract tag (`"[@no_alloc @no_panic]"`, `"[caps: fs]"`, or `""`) for method rows.
fn formatInlineContractBadgeAlloc(
    allocator: std.mem.Allocator,
    contracts: ResolvedContractView,
) ![]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(allocator);

    if (contracts.no_alloc) {
        try out.appendSlice(allocator, "@no_alloc");
    }
    if (contracts.no_panic) {
        if (out.items.len > 0) try out.append(allocator, ' ');
        try out.appendSlice(allocator, "@no_panic");
    }
    if (contracts.no_block) {
        if (out.items.len > 0) try out.append(allocator, ' ');
        try out.appendSlice(allocator, "@no_block");
    }

    const non_pure_bits = contracts.effects.asBits();
    if (out.items.len == 0 and non_pure_bits != 0) {
        var count: usize = 0;
        for (CAPABILITY_LABELS) |cap_item| {
            if ((non_pure_bits & cap_item.bit) != 0) {
                if (count > 0) try out.appendSlice(allocator, ", ");
                try out.appendSlice(allocator, cap_item.label);
                count += 1;
            }
        }
    }
    if (out.items.len == 0) return out.toOwnedSlice(allocator);

    const wrapped = try std.fmt.allocPrint(allocator, "[{s}]", .{out.items});
    out.deinit(allocator);
    return wrapped;
}

/// Returns `true` when `byte` can continue an ASCII identifier (`[A-Za-z0-9_]`).
inline fn isSigIdentContinue(byte: u8) bool {
    return std.ascii.isAlphanumeric(byte) or byte == '_';
}

/// Returns `true` when `text[start_idx..]` begins with `count` consecutive `expected` bytes.
inline fn hasRepeatedSigByteAt(text: []const u8, start_idx: usize, expected: u8, count: usize) bool {
    if (start_idx + count > text.len) return false;
    var i: usize = 0;
    while (i < count) : (i += 1) {
        if (text[start_idx + i] != expected) return false;
    }
    return true;
}

/// Advances past a balanced `{expr}` interpolation hole inside `f"…"` signature literals.
fn skipBalancedSigBraceHole(text: []const u8, after_lbrace: usize, depth: u8) usize {
    var cursor = after_lbrace;
    var brace_depth: u32 = 1;
    while (cursor < text.len and brace_depth > 0) {
        if (trySkipSignatureLiteral(text, cursor, depth)) |next_idx| {
            cursor = next_idx;
            continue;
        }
        if (text[cursor] == '{') {
            brace_depth += 1;
        } else if (text[cursor] == '}') {
            brace_depth -= 1;
        }
        cursor += 1;
    }
    return cursor;
}

/// Skips a `'…'`/`b'…'` char literal or `"…"`/`b"…"`/`r#*"…"#*`/`br#*"…"#*`/`#+"…"+#`/`f#*"…"#*` string literal at `idx`.
fn trySkipSignatureLiteral(text: []const u8, idx: usize, depth: u8) ?usize {
    if (idx >= text.len) return null;
    const lead_byte = text[idx];
    const at_ident_start = (idx == 0 or !isSigIdentContinue(text[idx - 1]));

    // [1] Character and byte-character literals (`'…'`, `b'…'`):
    if (lead_byte == '\'' or (at_ident_start and lead_byte == 'b' and idx + 1 < text.len and text[idx + 1] == '\'')) {
        var cursor = idx + (if (lead_byte == 'b') @as(usize, 2) else 1);
        while (cursor < text.len) {
            if (text[cursor] == '\\') {
                cursor = @min(cursor + 2, text.len);
                continue;
            }
            if (text[cursor] == '\'') return cursor + 1;
            cursor += 1;
        }
        return text.len;
    }

    // [2] Plain, byte, format, and raw `#*`-delimited string literals:
    var is_raw = false;
    var is_fmt = false;
    var hash_start: usize = idx;
    var allow_zero_hashes = false;
    if (lead_byte == '"') {
        allow_zero_hashes = true;
    } else if (lead_byte == '#') {
        is_raw = true;
    } else if (at_ident_start and lead_byte == 'r') {
        is_raw = true;
        allow_zero_hashes = true;
        hash_start = idx + 1;
    } else if (at_ident_start and lead_byte == 'b' and idx + 1 < text.len) {
        if (text[idx + 1] == 'r') {
            is_raw = true;
            allow_zero_hashes = true;
            hash_start = idx + 2;
        } else if (text[idx + 1] == '"') {
            allow_zero_hashes = true;
            hash_start = idx + 1;
        } else {
            return null;
        }
    } else if (at_ident_start and lead_byte == 'f') {
        is_fmt = true;
        allow_zero_hashes = true;
        hash_start = idx + 1;
    } else {
        return null;
    }

    var scan = hash_start;
    while (scan < text.len and text[scan] == '#') : (scan += 1) {}
    const hash_count = scan - hash_start;
    if ((!allow_zero_hashes and hash_count == 0) or scan >= text.len or text[scan] != '"') {
        return null;
    }

    var cursor = scan + 1;
    while (cursor < text.len) {
        const cur_byte = text[cursor];
        if (!is_raw and cur_byte == '\\') {
            cursor = @min(cursor + 2, text.len);
            continue;
        }
        if (cur_byte == '"' and hasRepeatedSigByteAt(text, cursor + 1, '#', hash_count)) {
            return cursor + 1 + hash_count;
        }
        if (is_fmt and !is_raw and cur_byte == '{' and depth < 16) {
            if (cursor + 1 < text.len and text[cursor + 1] == '{') {
                cursor += 2;
                continue;
            }
            cursor = skipBalancedSigBraceHole(text, cursor + 1, depth + 1);
            continue;
        }
        cursor += 1;
    }
    return text.len;
}

/// Splits a long single-line callable signature (`> max_cols`) across multiple indented lines for readable cards.
fn appendWrappedSignatureLines(
    allocator: std.mem.Allocator,
    sig: []const u8,
    max_cols: usize,
    out_lines: *std.ArrayListUnmanaged([]u8),
) !void {
    if (sig.len <= max_cols) {
        try out_lines.append(allocator, try allocator.dupe(u8, sig));
        return;
    }

    // Locate top-level `(` .. `)` parameter list outside literals, `[…]` generics, and `{…}` braces:
    var bracket_depth: u32 = 0;
    var brace_depth: u32 = 0;
    var paren_depth: u32 = 0;
    var open_paren: ?usize = null;
    var close_paren: ?usize = null;
    var idx: usize = if (std.mem.startsWith(u8, sig, "pub("))
        if (std.mem.indexOfScalar(u8, sig, ')')) |vis_close| vis_close + 1 else 0
    else
        0;
    while (idx < sig.len) {
        if (trySkipSignatureLiteral(sig, idx, 0)) |next_idx| {
            idx = next_idx;
            continue;
        }
        const ch_b = sig[idx];
        if (ch_b == '[') {
            bracket_depth += 1;
        } else if (ch_b == ']') {
            bracket_depth -|= 1;
        } else if (ch_b == '{') {
            brace_depth += 1;
        } else if (ch_b == '}') {
            brace_depth -|= 1;
        } else if (ch_b == '(' and (open_paren != null or (bracket_depth == 0 and brace_depth == 0))) {
            if (open_paren == null) open_paren = idx;
            paren_depth += 1;
        } else if (ch_b == ')' and open_paren != null) {
            paren_depth -|= 1;
            if (paren_depth == 0 and bracket_depth == 0 and brace_depth == 0) {
                close_paren = idx;
                break;
            }
        }
        idx += 1;
    }

    if (open_paren == null or close_paren == null or close_paren.? <= open_paren.? + 1 or
        std.mem.trim(u8, sig[open_paren.? + 1 .. close_paren.?], " \t").len == 0)
    {
        try out_lines.append(allocator, try allocator.dupe(u8, sig));
        return;
    }

    const open_idx = open_paren.?;
    const close_idx = close_paren.?;
    try out_lines.append(allocator, try allocator.dupe(u8, sig[0 .. open_idx + 1]));

    const inner = sig[open_idx + 1 .. close_idx];
    var params: std.ArrayListUnmanaged([]const u8) = .empty;
    defer params.deinit(allocator);

    var piece_start: usize = 0;
    var sub_bracket: u32 = 0;
    var sub_paren: u32 = 0;
    var sub_brace: u32 = 0;
    var inner_idx: usize = 0;
    while (inner_idx < inner.len) {
        if (trySkipSignatureLiteral(inner, inner_idx, 0)) |next_idx| {
            inner_idx = next_idx;
            continue;
        }
        const ch_b = inner[inner_idx];
        if (ch_b == '[') {
            sub_bracket += 1;
        } else if (ch_b == ']') {
            sub_bracket -|= 1;
        } else if (ch_b == '(') {
            sub_paren += 1;
        } else if (ch_b == ')') {
            sub_paren -|= 1;
        } else if (ch_b == '{') {
            sub_brace += 1;
        } else if (ch_b == '}') {
            sub_brace -|= 1;
        } else if (ch_b == ',' and sub_bracket == 0 and sub_paren == 0 and sub_brace == 0) {
            const trimmed_param = std.mem.trim(u8, inner[piece_start..inner_idx], " \t");
            if (trimmed_param.len > 0) {
                try params.append(allocator, trimmed_param);
            }
            piece_start = inner_idx + 1;
        }
        inner_idx += 1;
    }
    const tail_param = std.mem.trim(u8, inner[piece_start..], " \t");
    if (tail_param.len > 0) {
        try params.append(allocator, tail_param);
    }

    // Emit wrapped parameter lines, coalescing adjacent `/, *,` zone barriers per `corex fmt`:
    var param_i: usize = 0;
    while (param_i < params.items.len) : (param_i += 1) {
        if (param_i + 1 < params.items.len and
            std.mem.eql(u8, params.items[param_i], "/") and
            std.mem.eql(u8, params.items[param_i + 1], "*"))
        {
            try out_lines.append(allocator, try allocator.dupe(u8, "    /, *,"));
            param_i += 1;
            continue;
        }
        try out_lines.append(
            allocator,
            try std.fmt.allocPrint(allocator, "    {s},", .{params.items[param_i]}),
        );
    }
    try out_lines.append(allocator, try allocator.dupe(u8, sig[close_idx..]));
}

/// Formats the single-line human contract summary footer (`"✓ @no_alloc  •  ✓ @no_panic  •  …"`).
fn formatPrettyContractFooterAlloc(
    allocator: std.mem.Allocator,
    contracts: ResolvedContractView,
) ![]u8 {
    var parts: std.ArrayListUnmanaged([]u8) = .empty;
    defer {
        for (parts.items) |p_str| allocator.free(p_str);
        parts.deinit(allocator);
    }

    if (contracts.no_alloc) {
        try parts.append(allocator, try std.fmt.allocPrint(allocator, "{s} @no_alloc", .{Glyphs.SUCCESS}));
    }
    if (contracts.no_panic) {
        try parts.append(allocator, try std.fmt.allocPrint(allocator, "{s} @no_panic", .{Glyphs.SUCCESS}));
    }
    if (contracts.no_block) {
        try parts.append(allocator, try std.fmt.allocPrint(allocator, "{s} @no_block", .{Glyphs.SUCCESS}));
    }
    if (contracts.is_stack_unbounded) {
        try parts.append(allocator, try allocator.dupe(u8, "max stack: unbounded (recursive)"));
    } else if (contracts.max_stack_bytes > 0) {
        try parts.append(allocator, try std.fmt.allocPrint(allocator, "max stack: {d} B", .{contracts.max_stack_bytes}));
    }

    var cap_mask: u16 = contracts.effects.asBits() & ~(EffectCapabilityMask.ALLOC_BIT |
        EffectCapabilityMask.MAY_PANIC_BIT);
    if (contracts.effects.alloc and !contracts.no_alloc) {
        cap_mask |= EffectCapabilityMask.ALLOC_BIT;
    }
    if (cap_mask != 0) {
        var cap_buf: std.ArrayListUnmanaged(u8) = .empty;
        errdefer cap_buf.deinit(allocator);
        try cap_buf.appendSlice(allocator, "caps: [");
        var count: usize = 0;
        for (CAPABILITY_LABELS) |cap_item| {
            if ((cap_mask & cap_item.bit) != 0) {
                if (count > 0) try cap_buf.appendSlice(allocator, ", ");
                try cap_buf.appendSlice(allocator, cap_item.label);
                count += 1;
            }
        }
        try cap_buf.append(allocator, ']');
        try parts.append(allocator, try cap_buf.toOwnedSlice(allocator));
    }

    if (contracts.ret_borrow_mask != 0) {
        var bor_buf: std.ArrayListUnmanaged(u8) = .empty;
        errdefer bor_buf.deinit(allocator);
        try bor_buf.appendSlice(allocator, "borrows: param ");
        var count: usize = 0;
        var bit_i: u3 = 0;
        while (true) : (bit_i += 1) {
            if ((contracts.ret_borrow_mask & (@as(u8, 1) << bit_i)) != 0) {
                if (count > 0) try bor_buf.appendSlice(allocator, ", ");
                const tag = try std.fmt.allocPrint(allocator, "#{d}", .{bit_i});
                defer allocator.free(tag);
                try bor_buf.appendSlice(allocator, tag);
                count += 1;
            }
            if (bit_i == 7) break;
        }
        try parts.append(allocator, try bor_buf.toOwnedSlice(allocator));
    }

    var joined: std.ArrayListUnmanaged(u8) = .empty;
    errdefer joined.deinit(allocator);
    for (parts.items, 0..) |piece, idx| {
        if (idx > 0) {
            try joined.appendSlice(allocator, "  ");
            try joined.appendSlice(allocator, Glyphs.BULLET);
            try joined.appendSlice(allocator, "  ");
        }
        try joined.appendSlice(allocator, piece);
    }
    return joined.toOwnedSlice(allocator);
}

/// Renders a rounded monochrome/ANSI `DR-28` §2.2 symbol card into `writer`.
fn renderSymbolPrettyCard(
    allocator: std.mem.Allocator,
    writer: *std.Io.Writer,
    style_config: StyleConfig,
    view: CxdView,
    symbol_idx: u32,
    all_views: []const CxdView,
    sast_summary_opt: ?FnRegionSummary,
) !void {
    const rec = view.symbols[symbol_idx];
    const meta = view.metas[symbol_idx];
    const fqn = view.symbolFqn(symbol_idx);
    const sig = view.symbolSignature(symbol_idx);
    const summary = view.symbolSummary(symbol_idx);
    const file_loc = try std.fmt.allocPrint(allocator, "{s}:{d}", .{ view.symbolFilePath(symbol_idx), meta.decl_line_1b });
    defer allocator.free(file_loc);

    var sig_lines: std.ArrayListUnmanaged([]u8) = .empty;
    defer {
        for (sig_lines.items) |line_s| allocator.free(line_s);
        sig_lines.deinit(allocator);
    }
    try appendWrappedSignatureLines(allocator, sig, 85, &sig_lines);

    var body_lines: std.ArrayListUnmanaged([]u8) = .empty;
    defer {
        for (body_lines.items) |line_s| allocator.free(line_s);
        body_lines.deinit(allocator);
    }

    if (summary.len > 0) {
        var line_it = std.mem.splitScalar(u8, summary, '\n');
        while (line_it.next()) |prose_line| {
            try body_lines.append(allocator, try allocator.dupe(u8, prose_line));
        }
    }

    // Group structured entries:
    const entries = view.entriesForSymbol(symbol_idx);
    var has_type_params = false;
    var has_val_params = false;
    var has_pos_zone = false;
    var has_kw_zone = false;
    var max_param_name_w: usize = 0;
    var max_tparam_name_w: usize = 0;

    for (entries) |ent| {
        if (ent.kind == .type_param) {
            has_type_params = true;
            max_tparam_name_w = @max(max_tparam_name_w, view.entryName(ent).len);
        } else if (ent.kind == .value_param) {
            has_val_params = true;
            max_param_name_w = @max(max_param_name_w, view.entryName(ent).len);
            if (ent.param_meta.zone == .pos_only) has_pos_zone = true;
            if (ent.param_meta.zone == .kw_only) has_kw_zone = true;
        }
    }

    if (has_type_params) {
        if (body_lines.items.len > 0) try body_lines.append(allocator, try allocator.dupe(u8, ""));
        try body_lines.append(allocator, try allocator.dupe(u8, "Type Parameters"));
        for (entries) |ent| {
            if (ent.kind != .type_param) continue;
            const t_name = view.entryName(ent);
            const t_doc = view.entryDoc(ent);
            var row: std.ArrayListUnmanaged(u8) = .empty;
            errdefer row.deinit(allocator);
            try row.appendSlice(allocator, "  ");
            try row.appendSlice(allocator, Glyphs.BULLET);
            try row.append(allocator, ' ');
            try row.appendSlice(allocator, t_name);
            try row.appendNTimes(allocator, ' ', max_tparam_name_w -| t_name.len);
            if (t_doc.len > 0) {
                try row.appendSlice(allocator, "  – ");
                try row.appendSlice(allocator, t_doc);
            }
            try body_lines.append(allocator, try row.toOwnedSlice(allocator));
        }
    }

    if (has_val_params) {
        if (body_lines.items.len > 0) try body_lines.append(allocator, try allocator.dupe(u8, ""));
        const param_hdr = if (has_pos_zone and has_kw_zone)
            "Parameters (`/` positional-only · `*` keyword-only)"
        else if (has_pos_zone)
            "Parameters (`/` positional-only)"
        else if (has_kw_zone)
            "Parameters (`*` keyword-only)"
        else
            "Parameters";
        try body_lines.append(allocator, try allocator.dupe(u8, param_hdr));

        for (entries) |ent| {
            if (ent.kind != .value_param) continue;
            const p_name = view.entryName(ent);
            const p_doc = view.entryDoc(ent);
            const p_ty = view.entryType(ent);
            const p_def = view.entryDefault(ent);
            var row: std.ArrayListUnmanaged(u8) = .empty;
            errdefer row.deinit(allocator);
            try row.appendSlice(allocator, "  ");
            try row.appendSlice(allocator, Glyphs.BULLET);
            try row.append(allocator, ' ');
            try row.appendSlice(allocator, p_name);
            try row.appendNTimes(allocator, ' ', max_param_name_w -| p_name.len);
            if (p_doc.len > 0) {
                try row.appendSlice(allocator, "  – ");
                try row.appendSlice(allocator, p_doc);
            } else if (p_def.len > 0) {
                const def_note = try std.fmt.allocPrint(allocator, "  – `{s}` (default `{s}`)", .{ p_ty, p_def });
                defer allocator.free(def_note);
                try row.appendSlice(allocator, def_note);
            } else if (p_ty.len > 0) {
                const ty_note = try std.fmt.allocPrint(allocator, "  – `{s}`", .{p_ty});
                defer allocator.free(ty_note);
                try row.appendSlice(allocator, ty_note);
            }
            try body_lines.append(allocator, try row.toOwnedSlice(allocator));
        }
    }

    for (entries) |ent| {
        if (ent.kind == .returns and ent.doc_byte_len > 0) {
            if (body_lines.items.len > 0) try body_lines.append(allocator, try allocator.dupe(u8, ""));
            try body_lines.append(
                allocator,
                try std.fmt.allocPrint(allocator, "Returns: {s}", .{view.entryDoc(ent)}),
            );
        } else if (ent.kind == .option_none and ent.doc_byte_len > 0) {
            if (body_lines.items.len > 0) try body_lines.append(allocator, try allocator.dupe(u8, ""));
            try body_lines.append(
                allocator,
                try std.fmt.allocPrint(allocator, "Returns `.None` when: {s}", .{view.entryDoc(ent)}),
            );
        } else if (ent.kind == .unsafe_contract and ent.doc_byte_len > 0) {
            if (body_lines.items.len > 0) try body_lines.append(allocator, try allocator.dupe(u8, ""));
            try body_lines.append(
                allocator,
                try std.fmt.allocPrint(allocator, "Safety: {s}", .{view.entryDoc(ent)}),
            );
        }
    }

    // 1-Turn Inline `T!E` Error-Variant Expansion:
    if (rec.kind.isCallable()) {
        var err_exp = try expandInlineErrorVariants(allocator, view, symbol_idx, all_views);
        defer err_exp.deinit(allocator);
        if (err_exp.variants.items.len > 0) {
            if (body_lines.items.len > 0) try body_lines.append(allocator, try allocator.dupe(u8, ""));
            const short_err = extractSymbolTailView(err_exp.error_type_label);
            const hdr_line = if (err_exp.error_type_label.len > 0 and !std.mem.eql(u8, short_err, err_exp.error_type_label))
                try std.fmt.allocPrint(
                    allocator,
                    "Errors (`{s}` – inline-expanded from `{s}`)",
                    .{ short_err, err_exp.error_type_label },
                )
            else if (err_exp.error_type_label.len > 0)
                try std.fmt.allocPrint(allocator, "Errors (`{s}`)", .{err_exp.error_type_label})
            else
                try allocator.dupe(u8, "Errors");
            try body_lines.append(allocator, hdr_line);

            var max_var_w: usize = 0;
            for (err_exp.variants.items) |ev| {
                const extra_w: usize = if (ev.payload_ty.len == 0)
                    0
                else if (std.mem.startsWith(u8, ev.payload_ty, "{"))
                    ev.payload_ty.len + 1
                else
                    ev.payload_ty.len + 2;
                max_var_w = @max(max_var_w, ev.variant_label.len + extra_w);
            }
            for (err_exp.variants.items) |ev| {
                const label_with_pay = if (ev.payload_ty.len == 0)
                    try allocator.dupe(u8, ev.variant_label)
                else if (std.mem.startsWith(u8, ev.payload_ty, "{"))
                    try std.fmt.allocPrint(allocator, "{s} {s}", .{ ev.variant_label, ev.payload_ty })
                else
                    try std.fmt.allocPrint(allocator, "{s}({s})", .{ ev.variant_label, ev.payload_ty });
                defer allocator.free(label_with_pay);

                var row: std.ArrayListUnmanaged(u8) = .empty;
                errdefer row.deinit(allocator);
                try row.appendSlice(allocator, "  ");
                try row.appendSlice(allocator, Glyphs.POINTER_SOLID);
                try row.append(allocator, ' ');
                try row.appendSlice(allocator, label_with_pay);
                try row.appendNTimes(allocator, ' ', max_var_w -| label_with_pay.len);
                if (ev.doc_text.len > 0) {
                    try row.appendSlice(allocator, "  – ");
                    try row.appendSlice(allocator, ev.doc_text);
                }
                try body_lines.append(allocator, try row.toOwnedSlice(allocator));
            }
            if (err_exp.overflow_count > 0) {
                try body_lines.append(
                    allocator,
                    try std.fmt.allocPrint(
                        allocator,
                        "  {s} (+{d} more; run 'corex doc {s}')",
                        .{ Glyphs.ELLIPSIS, err_exp.overflow_count, err_exp.error_type_label },
                    ),
                );
            }
        }
    } else if (rec.kind == .enum_type and meta.err_var_count > 0) {
        if (body_lines.items.len > 0) try body_lines.append(allocator, try allocator.dupe(u8, ""));
        try body_lines.append(allocator, try allocator.dupe(u8, "Variants"));
        var max_v_w: usize = 0;
        for (view.errorVariantsForSymbol(symbol_idx)) |ev| {
            const v_pay = view.errorVariantPayloadType(ev);
            const extra_w: usize = if (v_pay.len == 0)
                0
            else if (std.mem.startsWith(u8, v_pay, "{"))
                v_pay.len + 1
            else
                v_pay.len + 2;
            max_v_w = @max(max_v_w, view.errorVariantName(ev).len + extra_w);
        }
        for (view.errorVariantsForSymbol(symbol_idx)) |ev| {
            const v_name = view.errorVariantName(ev);
            const v_pay = view.errorVariantPayloadType(ev);
            const v_doc = view.errorVariantDoc(ev);
            const disp = if (v_pay.len == 0)
                try allocator.dupe(u8, v_name)
            else if (std.mem.startsWith(u8, v_pay, "{"))
                try std.fmt.allocPrint(allocator, "{s} {s}", .{ v_name, v_pay })
            else
                try std.fmt.allocPrint(allocator, "{s}({s})", .{ v_name, v_pay });
            defer allocator.free(disp);

            var row: std.ArrayListUnmanaged(u8) = .empty;
            errdefer row.deinit(allocator);
            try row.appendSlice(allocator, "  ");
            try row.appendSlice(allocator, Glyphs.POINTER_SOLID);
            try row.append(allocator, ' ');
            try row.appendSlice(allocator, disp);
            try row.appendNTimes(allocator, ' ', max_v_w -| disp.len);
            if (v_doc.len > 0) {
                try row.appendSlice(allocator, "  – ");
                try row.appendSlice(allocator, v_doc);
            }
            try body_lines.append(allocator, try row.toOwnedSlice(allocator));
        }
    }

    // Inherent methods / module child items:
    if (rec.kind.isContainer()) {
        const raw_children = view.childrenForParentHash(rec.symbol_path_hash);
        var direct_child_count: usize = 0;
        for (raw_children) |edge| {
            if (view.isDirectChildOfParentFqn(edge.symbol_index, fqn)) {
                direct_child_count += 1;
            }
        }
        if (direct_child_count > 0) {
            if (body_lines.items.len > 0) try body_lines.append(allocator, try allocator.dupe(u8, ""));
            const child_hdr = if (rec.kind == .module)
                try std.fmt.allocPrint(
                    allocator,
                    "Exports (`{d}` pub items · run `corex doc {s}.<item>` for details)",
                    .{ direct_child_count, fqn },
                )
            else
                try std.fmt.allocPrint(
                    allocator,
                    "Inherent Methods (`{d}` pub items · run `corex doc {s}.<method>` for details)",
                    .{ direct_child_count, fqn },
                );
            try body_lines.append(allocator, child_hdr);

            var shown_count: usize = 0;
            for (raw_children) |edge| {
                if (!view.isDirectChildOfParentFqn(edge.symbol_index, fqn)) continue;
                if (shown_count >= 32) break;
                shown_count += 1;
                const c_rec = view.symbols[edge.symbol_index];
                const c_sig = view.symbolSignature(edge.symbol_index);
                const c_contracts = resolveSymbolContracts(c_rec, null);
                const badge = try formatInlineContractBadgeAlloc(allocator, c_contracts);
                defer allocator.free(badge);

                if (badge.len > 0) {
                    try body_lines.append(
                        allocator,
                        try std.fmt.allocPrint(allocator, "  {s} {s}  {s}", .{ Glyphs.BULLET, c_sig, badge }),
                    );
                } else {
                    try body_lines.append(
                        allocator,
                        try std.fmt.allocPrint(allocator, "  {s} {s}", .{ Glyphs.BULLET, c_sig }),
                    );
                }
            }
            if (direct_child_count > shown_count) {
                try body_lines.append(
                    allocator,
                    try std.fmt.allocPrint(
                        allocator,
                        "  {s} (+{d} more; run `corex doc --signatures {s}`)",
                        .{ Glyphs.ELLIPSIS, direct_child_count - shown_count, fqn },
                    ),
                );
            }
        }
    }

    const contracts = resolveSymbolContracts(rec, sast_summary_opt);
    const footer = if (rec.kind.isCallable())
        try formatPrettyContractFooterAlloc(allocator, contracts)
    else
        try allocator.dupe(u8, "");
    defer allocator.free(footer);

    // Measure card inner width across header, signature, body, and contract footer:
    const min_hdr_w = style.measureVisibleWidth(fqn) + style.measureVisibleWidth(file_loc) + 6;
    var inner_w: usize = @max(@as(usize, 72), min_hdr_w);
    for (sig_lines.items) |line_s| inner_w = @max(inner_w, style.measureVisibleWidth(line_s));
    for (body_lines.items) |line_s| inner_w = @max(inner_w, style.measureVisibleWidth(line_s));
    if (footer.len > 0) inner_w = @max(inner_w, style.measureVisibleWidth(footer));

    // Top border (`╭─ <fqn> ───…─── <file>:<line> ─╮`):
    const dash_mid = (inner_w + 2) -| (style.measureVisibleWidth(fqn) + style.measureVisibleWidth(file_loc) + 6);
    try style_config.writeStyled(writer, .dim, Glyphs.TOP_LEFT);
    try style_config.writeStyled(writer, .dim, Glyphs.HORIZONTAL);
    try writer.writeByte(' ');
    try style_config.writeStyled(writer, .bold, fqn);
    try writer.writeByte(' ');
    try style_config.writeRepeated(writer, .dim, Glyphs.HORIZONTAL, @max(@as(usize, 1), dash_mid));
    try writer.writeByte(' ');
    try style_config.writeStyled(writer, .dim, file_loc);
    try writer.writeByte(' ');
    try style_config.writeStyled(writer, .dim, Glyphs.HORIZONTAL);
    try style_config.writeStyled(writer, .dim, Glyphs.TOP_RIGHT);
    try writer.writeByte('\n');

    // Signature block:
    for (sig_lines.items) |line_s| {
        try style_config.writeStyled(writer, .dim, Glyphs.VERTICAL);
        try writer.writeByte(' ');
        try style_config.writeStyled(writer, .bold, line_s);
        try writer.splatByteAll(' ', (inner_w -| style.measureVisibleWidth(line_s)) + 1);
        try style_config.writeStyled(writer, .dim, Glyphs.VERTICAL);
        try writer.writeByte('\n');
    }

    // Body section:
    if (body_lines.items.len > 0) {
        try style_config.writeStyled(writer, .dim, Glyphs.T_RIGHT);
        try style_config.writeRepeated(writer, .dim, Glyphs.HORIZONTAL, inner_w + 2);
        try style_config.writeStyled(writer, .dim, Glyphs.T_LEFT);
        try writer.writeByte('\n');

        for (body_lines.items) |line_s| {
            try style_config.writeStyled(writer, .dim, Glyphs.VERTICAL);
            try writer.writeByte(' ');
            try writer.writeAll(line_s);
            try writer.splatByteAll(' ', (inner_w -| style.measureVisibleWidth(line_s)) + 1);
            try style_config.writeStyled(writer, .dim, Glyphs.VERTICAL);
            try writer.writeByte('\n');
        }
    }

    // Contract footer:
    if (footer.len > 0) {
        try style_config.writeStyled(writer, .dim, Glyphs.T_RIGHT);
        try style_config.writeRepeated(writer, .dim, Glyphs.HORIZONTAL, inner_w + 2);
        try style_config.writeStyled(writer, .dim, Glyphs.T_LEFT);
        try writer.writeByte('\n');

        try style_config.writeStyled(writer, .dim, Glyphs.VERTICAL);
        try writer.writeByte(' ');
        try style_config.writeStyled(writer, .note, footer);
        try writer.splatByteAll(' ', (inner_w -| style.measureVisibleWidth(footer)) + 1);
        try style_config.writeStyled(writer, .dim, Glyphs.VERTICAL);
        try writer.writeByte('\n');
    }

    // Bottom border (`╰───…───╯`):
    try style_config.writeStyled(writer, .dim, Glyphs.BOTTOM_LEFT);
    try style_config.writeRepeated(writer, .dim, Glyphs.HORIZONTAL, inner_w + 2);
    try style_config.writeStyled(writer, .dim, Glyphs.BOTTOM_RIGHT);
    try writer.writeByte('\n');
}

/// Renders clean GitHub-Flavored Markdown (`DR-28` §2.2 `--format=md`) for `symbol_idx` into `writer`.
fn renderSymbolMarkdown(
    allocator: std.mem.Allocator,
    writer: *std.Io.Writer,
    view: CxdView,
    symbol_idx: u32,
    all_views: []const CxdView,
    sast_summary_opt: ?FnRegionSummary,
) !void {
    const rec = view.symbols[symbol_idx];
    const fqn = view.symbolFqn(symbol_idx);
    const sig = view.symbolSignature(symbol_idx);
    const summary = view.symbolSummary(symbol_idx);

    var sig_lines: std.ArrayListUnmanaged([]u8) = .empty;
    defer {
        for (sig_lines.items) |line_s| allocator.free(line_s);
        sig_lines.deinit(allocator);
    }
    try appendWrappedSignatureLines(allocator, sig, 88, &sig_lines);

    try writer.print("### `{s}`\n\n```cx\n", .{fqn});
    for (sig_lines.items) |line_s| {
        try writer.print("{s}\n", .{line_s});
    }
    try writer.writeAll("```\n");

    if (summary.len > 0) {
        try writer.print("\n{s}\n", .{summary});
    }

    const entries = view.entriesForSymbol(symbol_idx);
    var wrote_tparams = false;
    for (entries) |ent| {
        if (ent.kind != .type_param) continue;
        if (!wrote_tparams) {
            try writer.writeAll("\n**Type Parameters**\n");
            wrote_tparams = true;
        }
        const t_doc = view.entryDoc(ent);
        if (t_doc.len > 0) {
            try writer.print("- `{s}` – {s}\n", .{ view.entryName(ent), t_doc });
        } else {
            try writer.print("- `{s}`\n", .{view.entryName(ent)});
        }
    }

    var wrote_params = false;
    for (entries) |ent| {
        if (ent.kind != .value_param) continue;
        if (!wrote_params) {
            try writer.writeAll("\n**Parameters**\n");
            wrote_params = true;
        }
        const p_name = view.entryName(ent);
        const p_doc = view.entryDoc(ent);
        if (p_doc.len > 0) {
            try writer.print("- `{s}` – {s}\n", .{ p_name, p_doc });
        } else {
            try writer.print("- `{s}` (`{s}`)\n", .{ p_name, view.entryType(ent) });
        }
    }

    for (entries) |ent| {
        if (ent.kind == .returns and ent.doc_byte_len > 0) {
            try writer.print("\n**Returns:** {s}\n", .{view.entryDoc(ent)});
        } else if (ent.kind == .option_none and ent.doc_byte_len > 0) {
            try writer.print("\n**Returns `.None` When:** {s}\n", .{view.entryDoc(ent)});
        } else if (ent.kind == .unsafe_contract and ent.doc_byte_len > 0) {
            try writer.print("\n**Safety:** {s}\n", .{view.entryDoc(ent)});
        }
    }

    if (rec.kind.isCallable()) {
        var err_exp = try expandInlineErrorVariants(allocator, view, symbol_idx, all_views);
        defer err_exp.deinit(allocator);
        if (err_exp.variants.items.len > 0) {
            if (err_exp.error_type_label.len > 0) {
                try writer.print("\n**Errors (`{s}`)**\n", .{err_exp.error_type_label});
            } else {
                try writer.writeAll("\n**Errors**\n");
            }
            for (err_exp.variants.items) |ev| {
                const is_struct_pay = std.mem.startsWith(u8, ev.payload_ty, "{");
                if (ev.payload_ty.len > 0) {
                    if (ev.doc_text.len > 0) {
                        if (is_struct_pay) {
                            try writer.print("- `{s} {s}` – {s}\n", .{ ev.variant_label, ev.payload_ty, ev.doc_text });
                        } else {
                            try writer.print("- `{s}({s})` – {s}\n", .{ ev.variant_label, ev.payload_ty, ev.doc_text });
                        }
                    } else if (is_struct_pay) {
                        try writer.print("- `{s} {s}`\n", .{ ev.variant_label, ev.payload_ty });
                    } else {
                        try writer.print("- `{s}({s})`\n", .{ ev.variant_label, ev.payload_ty });
                    }
                } else if (ev.doc_text.len > 0) {
                    try writer.print("- `{s}` – {s}\n", .{ ev.variant_label, ev.doc_text });
                } else {
                    try writer.print("- `{s}`\n", .{ev.variant_label});
                }
            }
            if (err_exp.overflow_count > 0) {
                try writer.print(
                    "- {s} (+{d} more; run `corex doc {s}`)\n",
                    .{ Glyphs.ELLIPSIS, err_exp.overflow_count, err_exp.error_type_label },
                );
            }
        }
    } else if (rec.kind == .enum_type and view.metas[symbol_idx].err_var_count > 0) {
        try writer.writeAll("\n**Variants**\n");
        for (view.errorVariantsForSymbol(symbol_idx)) |ev| {
            const v_name = view.errorVariantName(ev);
            const v_pay = view.errorVariantPayloadType(ev);
            const v_doc = view.errorVariantDoc(ev);
            const is_struct_pay = std.mem.startsWith(u8, v_pay, "{");
            if (v_pay.len > 0 and v_doc.len > 0) {
                if (is_struct_pay) {
                    try writer.print("- `{s} {s}` – {s}\n", .{ v_name, v_pay, v_doc });
                } else {
                    try writer.print("- `{s}({s})` – {s}\n", .{ v_name, v_pay, v_doc });
                }
            } else if (v_pay.len > 0) {
                if (is_struct_pay) {
                    try writer.print("- `{s} {s}`\n", .{ v_name, v_pay });
                } else {
                    try writer.print("- `{s}({s})`\n", .{ v_name, v_pay });
                }
            } else if (v_doc.len > 0) {
                try writer.print("- `{s}` – {s}\n", .{ v_name, v_doc });
            } else {
                try writer.print("- `{s}`\n", .{v_name});
            }
        }
    }

    if (rec.kind.isContainer()) {
        var wrote_children_hdr = false;
        for (view.childrenForParentHash(rec.symbol_path_hash)) |edge| {
            if (!view.isDirectChildOfParentFqn(edge.symbol_index, fqn)) continue;
            if (!wrote_children_hdr) {
                try writer.print(
                    "\n**{s}**\n",
                    .{if (rec.kind == .module) "Exports" else "Methods"},
                );
                wrote_children_hdr = true;
            }
            try writer.print("- `{s}`\n", .{view.symbolSignature(edge.symbol_index)});
        }
    }

    if (rec.kind.isCallable()) {
        try renderContractsLineMarkdown(allocator, writer, resolveSymbolContracts(rec, sast_summary_opt));
    }
}

/// Renders the `**Contracts:**` line in `--format=md` with full `alloc`, `caps`, and `borrows: param #…` parity.
fn renderContractsLineMarkdown(
    allocator: std.mem.Allocator,
    writer: *std.Io.Writer,
    contracts: ResolvedContractView,
) !void {
    var items: std.ArrayListUnmanaged([]u8) = .empty;
    defer {
        for (items.items) |it_s| allocator.free(it_s);
        items.deinit(allocator);
    }

    if (contracts.no_alloc) try items.append(allocator, try allocator.dupe(u8, "`@no_alloc`"));
    if (contracts.no_panic) try items.append(allocator, try allocator.dupe(u8, "`@no_panic`"));
    if (contracts.no_block) try items.append(allocator, try allocator.dupe(u8, "`@no_block`"));
    if (contracts.is_stack_unbounded) {
        try items.append(allocator, try allocator.dupe(u8, "`max_stack: unbounded`"));
    } else if (contracts.max_stack_bytes > 0) {
        try items.append(
            allocator,
            try std.fmt.allocPrint(allocator, "`max_stack: {d} B`", .{contracts.max_stack_bytes}),
        );
    }

    var cap_mask: u16 = contracts.effects.asBits() & ~(EffectCapabilityMask.ALLOC_BIT |
        EffectCapabilityMask.MAY_PANIC_BIT);
    if (contracts.effects.alloc and !contracts.no_alloc) {
        cap_mask |= EffectCapabilityMask.ALLOC_BIT;
    }
    if (cap_mask != 0) {
        var cap_s: std.ArrayListUnmanaged(u8) = .empty;
        errdefer cap_s.deinit(allocator);
        try cap_s.appendSlice(allocator, "`caps: [");
        var cap_count: usize = 0;
        for (CAPABILITY_LABELS) |cap_item| {
            if ((cap_mask & cap_item.bit) != 0) {
                if (cap_count > 0) try cap_s.appendSlice(allocator, ", ");
                try cap_s.appendSlice(allocator, cap_item.label);
                cap_count += 1;
            }
        }
        try cap_s.appendSlice(allocator, "]`");
        try items.append(allocator, try cap_s.toOwnedSlice(allocator));
    }

    if (contracts.ret_borrow_mask != 0) {
        var bor_s: std.ArrayListUnmanaged(u8) = .empty;
        errdefer bor_s.deinit(allocator);
        try bor_s.appendSlice(allocator, "`borrows: param ");
        var bor_count: usize = 0;
        var bit_i: u3 = 0;
        while (true) : (bit_i += 1) {
            if ((contracts.ret_borrow_mask & (@as(u8, 1) << bit_i)) != 0) {
                if (bor_count > 0) try bor_s.appendSlice(allocator, ", ");
                const tag = try std.fmt.allocPrint(allocator, "#{d}", .{bit_i});
                defer allocator.free(tag);
                try bor_s.appendSlice(allocator, tag);
                bor_count += 1;
            }
            if (bit_i == 7) break;
        }
        try bor_s.append(allocator, '`');
        try items.append(allocator, try bor_s.toOwnedSlice(allocator));
    }

    if (items.items.len > 0) {
        try writer.writeAll("\n**Contracts:** ");
        for (items.items, 0..) |it_s, idx| {
            if (idx > 0) try writer.writeAll(" · ");
            try writer.writeAll(it_s);
        }
        try writer.writeByte('\n');
    }
}

/// Renders a single symbol as a JSON v1 object (`include_version_field == true` for top-level single query).
fn renderSymbolJsonObject(
    allocator: std.mem.Allocator,
    writer: *std.Io.Writer,
    view: CxdView,
    symbol_idx: u32,
    all_views: []const CxdView,
    sast_summary_opt: ?FnRegionSummary,
    include_version_field: bool,
) !void {
    const rec = view.symbols[symbol_idx];
    const meta = view.metas[symbol_idx];
    const entries = view.entriesForSymbol(symbol_idx);

    try writer.writeByte('{');
    if (include_version_field) {
        try writer.writeAll("\"v\":1,");
    }
    try writer.writeAll("\"symbol\":");
    try writeJsonString(writer, view.symbolFqn(symbol_idx));
    try writer.writeAll(",\"kind\":");
    try writeJsonString(writer, rec.kind.asJsonStr());
    try writer.writeAll(",\"file\":");
    try writeJsonString(writer, view.symbolFilePath(symbol_idx));
    try writer.print(",\"line\":{d},\"sig\":", .{meta.decl_line_1b});
    try writeJsonString(writer, view.symbolSignature(symbol_idx));
    try writer.writeAll(",\"summary\":");
    try writeJsonString(writer, view.symbolSummary(symbol_idx));

    if (rec.kind.isCallable()) {
        try writer.writeAll(",\"params\":[");
        var p_count: usize = 0;
        var ret_ok: []const u8 = "unit";
        var ret_err: []const u8 = "";
        var ret_doc: []const u8 = "";

        for (entries) |ent| {
            if (ent.kind == .returns) {
                const ok_s = view.entryName(ent);
                if (ok_s.len > 0) ret_ok = ok_s;
                ret_err = view.entryType(ent);
                ret_doc = view.entryDoc(ent);
                continue;
            }
            if (ent.kind != .value_param) continue;
            if (p_count > 0) try writer.writeByte(',');
            p_count += 1;
            try writer.writeAll("{\"name\":");
            try writeJsonString(writer, view.entryName(ent));
            try writer.writeAll(",\"ty\":");
            try writeJsonString(writer, view.entryType(ent));
            try writer.writeAll(",\"mode\":");
            try writeJsonString(writer, ent.param_meta.mode.asJsonStr());
            try writer.writeAll(",\"zone\":");
            try writeJsonString(writer, ent.param_meta.zone.asJsonStr());
            const def_s = view.entryDefault(ent);
            if (def_s.len > 0) {
                try writer.writeAll(",\"default\":");
                try writeJsonString(writer, def_s);
            }
            try writer.writeAll(",\"doc\":");
            try writeJsonString(writer, view.entryDoc(ent));
            try writer.writeByte('}');
        }
        try writer.writeAll("],\"ret\":{\"ok\":");
        try writeJsonString(writer, ret_ok);
        if (ret_err.len > 0) {
            try writer.writeAll(",\"err\":");
            try writeJsonString(writer, ret_err);
        }
        if (ret_doc.len > 0) {
            try writer.writeAll(",\"doc\":");
            try writeJsonString(writer, ret_doc);
        }
        try writer.writeByte('}');

        var err_exp = try expandInlineErrorVariants(allocator, view, symbol_idx, all_views);
        defer err_exp.deinit(allocator);
        try writer.writeAll(",\"errors\":[");
        for (err_exp.variants.items, 0..) |ev, idx| {
            if (idx > 0) try writer.writeByte(',');
            try writer.writeAll("{\"variant\":");
            try writeJsonString(writer, ev.variant_label);
            if (ev.payload_ty.len > 0) {
                try writer.writeAll(",\"payload\":");
                try writeJsonString(writer, ev.payload_ty);
            }
            try writer.writeAll(",\"doc\":");
            try writeJsonString(writer, ev.doc_text);
            try writer.writeByte('}');
        }
        try writer.writeByte(']');
        if (err_exp.overflow_count > 0) {
            try writer.print(",\"errors_truncated\":{d}", .{err_exp.overflow_count});
        }

        const contracts = resolveSymbolContracts(rec, sast_summary_opt);
        try writer.print(
            ",\"contracts\":{{\"no_alloc\":{s},\"no_panic\":{s},\"no_block\":{s},\"max_stack_bytes\":",
            .{
                if (contracts.no_alloc) "true" else "false",
                if (contracts.no_panic) "true" else "false",
                if (contracts.no_block) "true" else "false",
            },
        );
        if (contracts.is_stack_unbounded) {
            try writer.writeAll("null");
        } else {
            try writer.print("{d}", .{contracts.max_stack_bytes});
        }
        try writer.writeAll(",\"caps\":[");
        var cap_mask = contracts.effects.asBits() & ~(EffectCapabilityMask.ALLOC_BIT |
            EffectCapabilityMask.MAY_PANIC_BIT);
        if (contracts.effects.alloc and !contracts.no_alloc) {
            cap_mask |= EffectCapabilityMask.ALLOC_BIT;
        }
        var cap_i: usize = 0;
        for (CAPABILITY_LABELS) |cap_item| {
            if ((cap_mask & cap_item.bit) != 0) {
                if (cap_i > 0) try writer.writeByte(',');
                try writeJsonString(writer, cap_item.label);
                cap_i += 1;
            }
        }
        try writer.writeAll("],\"ret_borrows_params\":[");
        var bor_i: usize = 0;
        var bit_u3: u3 = 0;
        while (true) : (bit_u3 += 1) {
            if ((contracts.ret_borrow_mask & (@as(u8, 1) << bit_u3)) != 0) {
                if (bor_i > 0) try writer.writeByte(',');
                try writer.print("{d}", .{bit_u3});
                bor_i += 1;
            }
            if (bit_u3 == 7) break;
        }
        try writer.writeAll("]}");
    } else if (rec.kind == .enum_type and meta.err_var_count > 0) {
        try writer.writeAll(",\"variants\":[");
        for (view.errorVariantsForSymbol(symbol_idx), 0..) |ev, idx| {
            if (idx > 0) try writer.writeByte(',');
            try writer.writeAll("{\"name\":");
            try writeJsonString(writer, view.errorVariantName(ev));
            const pay = view.errorVariantPayloadType(ev);
            if (pay.len > 0) {
                try writer.writeAll(",\"payload\":");
                try writeJsonString(writer, pay);
            }
            try writer.writeAll(",\"doc\":");
            try writeJsonString(writer, view.errorVariantDoc(ev));
            try writer.writeByte('}');
        }
        try writer.writeByte(']');
    }

    if (rec.kind.isContainer()) {
        const parent_fqn = view.symbolFqn(symbol_idx);
        var emitted_items: usize = 0;
        for (view.childrenForParentHash(rec.symbol_path_hash)) |edge| {
            if (!view.isDirectChildOfParentFqn(edge.symbol_index, parent_fqn)) continue;
            if (emitted_items == 0) {
                try writer.writeAll(",\"items\":[");
            } else {
                try writer.writeByte(',');
            }
            emitted_items += 1;
            try writeJsonString(writer, view.symbolFqn(edge.symbol_index));
        }
        if (emitted_items > 0) {
            try writer.writeByte(']');
        }
    }

    try writer.writeByte('}');
}

/// Renders `corex doc --signatures <mod>` in `pretty`, `md`, or `json` format.
fn renderModuleSignatures(
    allocator: std.mem.Allocator,
    writer: *std.Io.Writer,
    format: DocOutputFormat,
    view: CxdView,
    mod_symbol_idx: u32,
) !void {
    const mod_rec = view.symbols[mod_symbol_idx];
    const mod_fqn = view.symbolFqn(mod_symbol_idx);
    const mod_file_path = view.symbolFilePath(mod_symbol_idx);
    const mod_summary = view.symbolSummary(mod_symbol_idx);
    const top_children = view.childrenForParentHash(mod_rec.symbol_path_hash);

    // Collect any cross-module inherent `impl` methods authored inside `mod_rec`'s source file (`ADR-STD09-D`):
    var cross_impl_syms: std.ArrayListUnmanaged(u32) = .empty;
    defer cross_impl_syms.deinit(allocator);
    if (mod_file_path.len > 0) {
        var sym_i: u32 = 0;
        while (sym_i < view.symbols.len) : (sym_i += 1) {
            if (sym_i == mod_symbol_idx) continue;
            if (!std.mem.eql(u8, view.symbolFilePath(sym_i), mod_file_path)) continue;
            const cand_fqn = view.symbolFqn(sym_i);
            const is_under_mod_fqn = cand_fqn.len > mod_fqn.len and
                std.mem.startsWith(u8, cand_fqn, mod_fqn) and
                cand_fqn[mod_fqn.len] == '.';
            if (!is_under_mod_fqn) {
                try cross_impl_syms.append(allocator, sym_i);
            }
        }
    }

    if (format == .json) {
        try writer.writeAll("{\"v\":1,\"module\":");
        try writeJsonString(writer, mod_fqn);
        try writer.writeAll(",\"summary\":");
        try writeJsonString(writer, mod_summary);
        try writer.writeAll(",\"signatures\":[");
        var emitted: usize = 0;
        for (top_children) |edge| {
            if (!view.isDirectChildOfParentFqn(edge.symbol_index, mod_fqn)) continue;
            if (emitted > 0) try writer.writeByte(',');
            emitted += 1;
            const item_fqn = view.symbolFqn(edge.symbol_index);
            try writer.writeAll("{\"symbol\":");
            try writeJsonString(writer, item_fqn);
            try writer.writeAll(",\"sig\":");
            try writeJsonString(writer, view.symbolSignature(edge.symbol_index));
            try writer.writeByte('}');

            const item_rec = view.symbols[edge.symbol_index];
            if (item_rec.kind.isContainer()) {
                for (view.childrenForParentHash(item_rec.symbol_path_hash)) |m_edge| {
                    if (!view.isDirectChildOfParentFqn(m_edge.symbol_index, item_fqn)) continue;
                    if (!std.mem.eql(u8, view.symbolFilePath(m_edge.symbol_index), mod_file_path)) continue;
                    try writer.writeAll(",{\"symbol\":");
                    try writeJsonString(writer, view.symbolFqn(m_edge.symbol_index));
                    try writer.writeAll(",\"sig\":");
                    try writeJsonString(writer, view.symbolSignature(m_edge.symbol_index));
                    try writer.writeByte('}');
                }
            }
        }
        for (cross_impl_syms.items) |cross_idx| {
            if (emitted > 0) try writer.writeByte(',');
            emitted += 1;
            try writer.writeAll("{\"symbol\":");
            try writeJsonString(writer, view.symbolFqn(cross_idx));
            try writer.writeAll(",\"sig\":");
            try writeJsonString(writer, view.symbolSignature(cross_idx));
            try writer.writeByte('}');
        }
        try writer.writeAll("]}\n");
        return;
    }

    if (format == .md) {
        try writer.print("### `{s}` Signatures\n\n```cx\n", .{mod_fqn});
    }
    if (mod_summary.len > 0) {
        const first_line = if (std.mem.indexOfScalar(u8, mod_summary, '\n')) |nl_i|
            mod_summary[0..nl_i]
        else
            mod_summary;
        try writer.print("/# {s}\n", .{first_line});
    }

    var row_count: usize = 0;
    var extra_rows: usize = 0;
    for (top_children) |edge| {
        if (!view.isDirectChildOfParentFqn(edge.symbol_index, mod_fqn)) continue;
        const item_rec = view.symbols[edge.symbol_index];
        const item_fqn = view.symbolFqn(edge.symbol_index);
        const item_sig = view.symbolSignature(edge.symbol_index);
        if (format == .pretty and row_count >= MAX_PRETTY_SIGNATURE_ROWS) {
            extra_rows += 1;
        } else {
            const contracts = resolveSymbolContracts(item_rec, null);
            const badge = try formatInlineContractBadgeAlloc(allocator, contracts);
            defer allocator.free(badge);
            if (item_rec.kind.isCallable() and badge.len > 0) {
                try writer.print("{s}  // {s}\n", .{ item_sig, badge[1 .. badge.len - 1] });
            } else {
                try writer.print("{s}\n", .{item_sig});
            }
            row_count += 1;
        }

        if (item_rec.kind.isContainer()) {
            for (view.childrenForParentHash(item_rec.symbol_path_hash)) |m_edge| {
                if (!view.isDirectChildOfParentFqn(m_edge.symbol_index, item_fqn)) continue;
                if (!std.mem.eql(u8, view.symbolFilePath(m_edge.symbol_index), mod_file_path)) continue;
                if (format == .pretty and row_count >= MAX_PRETTY_SIGNATURE_ROWS) {
                    extra_rows += 1;
                    continue;
                }
                const m_rec = view.symbols[m_edge.symbol_index];
                const m_sig = view.symbolSignature(m_edge.symbol_index);
                const m_contracts = resolveSymbolContracts(m_rec, null);
                const m_badge = try formatInlineContractBadgeAlloc(allocator, m_contracts);
                defer allocator.free(m_badge);
                if (m_badge.len > 0) {
                    try writer.print("  {s}  // {s}\n", .{ m_sig, m_badge[1 .. m_badge.len - 1] });
                } else {
                    try writer.print("  {s}\n", .{m_sig});
                }
                row_count += 1;
            }
        }
    }

    var active_cross_owner: []const u8 = "";
    for (cross_impl_syms.items) |cross_idx| {
        const cross_fqn = view.symbolFqn(cross_idx);
        const owner_fqn = if (std.mem.lastIndexOfScalar(u8, cross_fqn, '.')) |last_dot|
            cross_fqn[0..last_dot]
        else
            "";
        if (owner_fqn.len > 0 and !std.mem.eql(u8, owner_fqn, active_cross_owner)) {
            active_cross_owner = owner_fqn;
            if (format == .pretty and row_count >= MAX_PRETTY_SIGNATURE_ROWS) {
                extra_rows += 1;
            } else {
                try writer.print("impl {s}\n", .{extractSymbolTailView(owner_fqn)});
                row_count += 1;
            }
        }
        if (format == .pretty and row_count >= MAX_PRETTY_SIGNATURE_ROWS) {
            extra_rows += 1;
            continue;
        }
        const m_rec = view.symbols[cross_idx];
        const m_sig = view.symbolSignature(cross_idx);
        const m_contracts = resolveSymbolContracts(m_rec, null);
        const m_badge = try formatInlineContractBadgeAlloc(allocator, m_contracts);
        defer allocator.free(m_badge);
        if (m_badge.len > 0) {
            try writer.print("  {s}  // {s}\n", .{ m_sig, m_badge[1 .. m_badge.len - 1] });
        } else {
            try writer.print("  {s}\n", .{m_sig});
        }
        row_count += 1;
    }

    if (extra_rows > 0) {
        try writer.print(
            "{s} ({d} additional `pub` signatures in `{s}`)\n",
            .{ Glyphs.ELLIPSIS, extra_rows, mod_fqn },
        );
    }
    if (format == .md) {
        try writer.writeAll("```\n");
    }
}

/// Renders `corex doc --search <query>` hits across `views` in `pretty`, `md`, or `json` format.
fn renderSymbolSearch(
    allocator: std.mem.Allocator,
    writer: *std.Io.Writer,
    format: DocOutputFormat,
    query_str: []const u8,
    allow_internal_core: bool,
    views: []const CxdView,
) !void {
    const SearchHit = struct {
        /// Index of the owning `CxdView` slice inside `views`.
        view_idx: usize,
        /// Zero-based symbol record index inside `views[view_idx]`.
        symbol_idx: u32,
        /// Relevance score used to rank exact, prefix, and summary substring matches.
        score: f64,
    };
    var hits: std.ArrayListUnmanaged(SearchHit) = .empty;
    defer hits.deinit(allocator);

    var seen_fqns: std.StringHashMapUnmanaged(void) = .empty;
    defer seen_fqns.deinit(allocator);

    for (views, 0..) |view, v_idx| {
        var sym_i: u32 = 0;
        while (sym_i < view.symbols.len) : (sym_i += 1) {
            const fqn = view.symbolFqn(sym_i);
            if (!allow_internal_core and isInternalCoreSymbolFqn(fqn)) continue;
            if (seen_fqns.contains(fqn)) continue;

            const tail = extractSymbolTailView(fqn);
            const sum = view.symbolSummary(sym_i);
            var score: f64 = 0.0;
            if (std.ascii.eqlIgnoreCase(tail, query_str) or std.ascii.eqlIgnoreCase(fqn, query_str)) {
                score = 2.0;
            } else if (containsIgnoreCase(tail, query_str)) {
                score = 1.5;
            } else if (containsIgnoreCase(fqn, query_str)) {
                score = 1.25;
            } else if (containsIgnoreCase(sum, query_str)) {
                score = 1.0;
            } else if (query_str.len >= 3) {
                const jw = @max(jaroWinklerSimilarity(query_str, tail), jaroWinklerSimilarity(query_str, fqn));
                if (jw >= 0.84) score = jw;
            }

            if (score > 0.0) {
                try seen_fqns.put(allocator, fqn, {});
                try hits.append(allocator, .{
                    .view_idx = v_idx,
                    .symbol_idx = sym_i,
                    .score = score,
                });
            }
        }
    }

    const SortCtx = struct {
        /// Active `CxdView` table slice used to resolve hit FQNs for deterministic tie-breaking.
        views_slice: []const CxdView,
        /// Orders search hits by `(score DESC, fqn ASC)`.
        fn lessThan(ctx: @This(), lhs: SearchHit, rhs: SearchHit) bool {
            if (@abs(lhs.score - rhs.score) > 1e-9) return lhs.score > rhs.score;
            const l_fqn = ctx.views_slice[lhs.view_idx].symbolFqn(lhs.symbol_idx);
            const r_fqn = ctx.views_slice[rhs.view_idx].symbolFqn(rhs.symbol_idx);
            return std.mem.order(u8, l_fqn, r_fqn) == .lt;
        }
    };
    std.mem.sort(SearchHit, hits.items, SortCtx{ .views_slice = views }, SortCtx.lessThan);
    const capped = hits.items[0..@min(hits.items.len, MAX_SEARCH_RESULTS)];

    if (format == .json) {
        try writer.writeAll("{\"v\":1,\"query\":");
        try writeJsonString(writer, query_str);
        try writer.writeAll(",\"results\":[");
        for (capped, 0..) |hit, idx| {
            if (idx > 0) try writer.writeByte(',');
            const v_ref = views[hit.view_idx];
            try writer.writeAll("{\"symbol\":");
            try writeJsonString(writer, v_ref.symbolFqn(hit.symbol_idx));
            try writer.writeAll(",\"kind\":");
            try writeJsonString(writer, v_ref.symbols[hit.symbol_idx].kind.asJsonStr());
            try writer.writeAll(",\"sig\":");
            try writeJsonString(writer, v_ref.symbolSignature(hit.symbol_idx));
            try writer.writeAll(",\"summary\":");
            try writeJsonString(writer, v_ref.symbolSummary(hit.symbol_idx));
            try writer.writeByte('}');
        }
        try writer.writeAll("]}\n");
        return;
    }

    var max_fqn_w: usize = 24;
    for (capped) |hit| {
        max_fqn_w = @min(@as(usize, 40), @max(max_fqn_w, views[hit.view_idx].symbolFqn(hit.symbol_idx).len));
    }
    for (capped) |hit| {
        const v_ref = views[hit.view_idx];
        const fqn = v_ref.symbolFqn(hit.symbol_idx);
        const sig = v_ref.symbolSignature(hit.symbol_idx);
        const sum = v_ref.symbolSummary(hit.symbol_idx);
        const first_sum = if (std.mem.indexOfScalar(u8, sum, '\n')) |nl_i| sum[0..nl_i] else sum;
        if (format == .md) {
            if (first_sum.len > 0) {
                try writer.print("- `{s}` – `{s}` – {s}\n", .{ fqn, sig, first_sum });
            } else {
                try writer.print("- `{s}` – `{s}`\n", .{ fqn, sig });
            }
        } else {
            try writer.writeAll(fqn);
            try writer.splatByteAll(' ', (max_fqn_w -| fqn.len) + 2);
            if (first_sum.len > 0 and sig.len < 56) {
                try writer.print("{s}  – {s}\n", .{ sig, first_sum });
            } else {
                try writer.print("{s}\n", .{sig});
            }
        }
    }
}

/// Renders the full deterministic `cx-api-docs.json` corpus (or human module index) when `<symbol>` is omitted.
fn renderFullCorpusOrOverview(
    allocator: std.mem.Allocator,
    writer: *std.Io.Writer,
    options: DocCommandOptions,
    views: []const CxdView,
) !void {
    if (options.format == .json) {
        try writer.writeAll("{\"v\":1,\"version\":");
        try writeJsonString(writer, options.corex_version);
        try writer.writeAll(",\"modules\":[");
        var mod_emitted: usize = 0;
        var seen_mods: std.StringHashMapUnmanaged(void) = .empty;
        defer seen_mods.deinit(allocator);

        for (views) |view| {
            for (view.childrenForParentHash(0)) |mod_edge| {
                if (!view.isDirectChildOfParentFqn(mod_edge.symbol_index, "")) continue;
                const m_fqn = view.symbolFqn(mod_edge.symbol_index);
                if (!options.allow_internal_core and isInternalCoreSymbolFqn(m_fqn)) continue;
                if (seen_mods.contains(m_fqn)) continue;
                try seen_mods.put(allocator, m_fqn, {});
                if (mod_emitted > 0) try writer.writeByte(',');
                mod_emitted += 1;
                try writeJsonString(writer, m_fqn);
            }
        }
        try writer.writeAll("],\"symbols\":[");

        var sym_emitted: usize = 0;
        var seen_syms: std.StringHashMapUnmanaged(void) = .empty;
        defer seen_syms.deinit(allocator);

        for (views) |view| {
            var sym_i: u32 = 0;
            while (sym_i < view.symbols.len) : (sym_i += 1) {
                const fqn = view.symbolFqn(sym_i);
                if (!options.allow_internal_core and isInternalCoreSymbolFqn(fqn)) continue;
                if (seen_syms.contains(fqn)) continue;
                try seen_syms.put(allocator, fqn, {});
                if (sym_emitted > 0) try writer.writeByte(',');
                sym_emitted += 1;
                try renderSymbolJsonObject(allocator, writer, view, sym_i, views, null, false);
            }
        }
        try writer.writeAll("]}\n");
        return;
    }

    try writer.writeAll("CoreX Standard Library & Workspace Modules (`corex doc <module_or_symbol>`)\n\n");
    var seen_mods: std.StringHashMapUnmanaged(void) = .empty;
    defer seen_mods.deinit(allocator);
    for (views) |view| {
        for (view.childrenForParentHash(0)) |mod_edge| {
            if (!view.isDirectChildOfParentFqn(mod_edge.symbol_index, "")) continue;
            const m_fqn = view.symbolFqn(mod_edge.symbol_index);
            if (!options.allow_internal_core and isInternalCoreSymbolFqn(m_fqn)) continue;
            if (seen_mods.contains(m_fqn)) continue;
            try seen_mods.put(allocator, m_fqn, {});
            const sum = view.symbolSummary(mod_edge.symbol_index);
            const first_line = if (std.mem.indexOfScalar(u8, sum, '\n')) |nl_i| sum[0..nl_i] else sum;
            if (options.format == .md) {
                try writer.print("- `{s}` – {s}\n", .{ m_fqn, first_line });
            } else {
                try writer.print("  {s} {s}", .{ Glyphs.BULLET, m_fqn });
                try writer.splatByteAll(' ', (24 -| m_fqn.len) + 2);
                try writer.print("{s}\n", .{first_line});
            }
        }
    }
    try writer.writeAll("\nTip: run `corex doc --llm-guide` for CoreX v1.0 syntax or `corex doc --signatures cx/fs`.\n");
}

/// Emits a structured CLI diagnostic onto `stdout_writer` (batch JSON envelope when `format == .json`) or `stderr_writer`.
fn emitDocCliDiagnostic(
    allocator: std.mem.Allocator,
    io: std.Io,
    format: DocOutputFormat,
    stdout_writer: *std.Io.Writer,
    stderr_writer: *std.Io.Writer,
    stderr_style: StyleConfig,
    code: DiagnosticCode,
    message: []const u8,
    help_opt: ?[]const u8,
) !void {
    var interner = try StringInterner.init(allocator);
    defer interner.deinit();
    var source_map = VfsSourceMap.init(allocator, &interner);
    defer source_map.deinit(io);
    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();

    var notes_buf: [1][]const u8 = undefined;
    const notes: []const []const u8 = if (help_opt) |help_str| blk_n: {
        notes_buf[0] = help_str;
        break :blk_n notes_buf[0..1];
    } else &.{};

    try sink.emit(.{
        .code = code,
        .severity = .err,
        .primary_span = Span.ZERO,
        .message = message,
        .notes = notes,
    });
    if (format == .json and code != .e0022_invalid_cli_output_format) {
        try json_renderer.JsonDiagRenderer.init(&source_map, &interner, null).writeBatchJsonEnvelope(
            stdout_writer,
            .{ .cmd = "doc" },
            &.{},
            sink.asSlice(),
            &.{},
            .{ .ok = false, .errors = 1 },
        );
    } else {
        try DiagnosticRenderer.init(&source_map, &interner, stderr_style).renderAll(
            stderr_writer,
            &sink,
        );
    }
}

/// Writes `payload` either atomically to `out_path_opt` or directly to `stdout_writer`.
fn flushDocOutput(
    allocator: std.mem.Allocator,
    io: std.Io,
    out_path_opt: ?[]const u8,
    stdout_writer: *std.Io.Writer,
    payload: []const u8,
) !void {
    if (out_path_opt) |dest_path| {
        try codegen_abi.atomicWriteOutputFile(io, allocator, dest_path, payload);
    } else {
        try stdout_writer.writeAll(payload);
    }
}

// ------------------------------------- PUBLIC API --------------------------------------

/// Inflates `EMBEDDED_LLM_GUIDE_DEFLATE` directly into `writer` with `0` heap allocations (`< 35 µs`).
pub fn writeEmbeddedLlmGuide(writer: *std.Io.Writer) !void {
    var in_reader = std.Io.Reader.fixed(EMBEDDED_LLM_GUIDE_DEFLATE);
    var window_buf: [std.compress.flate.max_window_len]u8 = undefined;
    var decomp = std.compress.flate.Decompress.init(&in_reader, .raw, &window_buf);
    _ = try decomp.reader.streamRemaining(writer);
}

/// Deterministic single-pass `o200k_base`/`cl100k_base`-calibrated BPE token estimator (`ADR-28C`).
pub fn estimateCalibratedBpeTokens(utf8: []const u8) usize {
    var tokens: usize = 0;
    var cursor: usize = 0;
    while (cursor < utf8.len) {
        const byte_val = utf8[cursor];
        if (isBpeWordByte(byte_val)) {
            var end = cursor + 1;
            while (end < utf8.len and isBpeWordByte(utf8[end])) : (end += 1) {}
            const word_len = end - cursor;
            tokens += if (word_len <= 4) 1 else (word_len + 3) / 4;
            cursor = end;
        } else if (byte_val == ' ') {
            var end = cursor + 1;
            while (end < utf8.len and utf8[end] == ' ') : (end += 1) {}
            const space_run = end - cursor;
            if (space_run == 1) {
                if (end >= utf8.len or utf8[end] == '\n' or utf8[end] == '\r') {
                    tokens += 1;
                }
            } else {
                tokens += (space_run + 3) / 4;
            }
            cursor = end;
        } else if (byte_val == '\n') {
            tokens += 1;
            cursor += 1;
        } else if (byte_val == '\r') {
            cursor += 1;
        } else {
            if (cursor + 1 < utf8.len and isSingleTokenTwoCharOp(byte_val, utf8[cursor + 1])) {
                tokens += 1;
                cursor += 2;
            } else if (byte_val < 0x80) {
                tokens += 1;
                cursor += 1;
            } else {
                const seq_len = std.unicode.utf8ByteSequenceLength(byte_val) catch 1;
                tokens += 1;
                cursor += @min(@as(usize, seq_len), utf8.len - cursor);
            }
        }
    }
    return tokens;
}

/// Computes Jaro–Winkler string similarity in `[0.0, 1.0]` for `E0021` `"did you mean"` symbol hints.
pub inline fn jaroWinklerSimilarity(lhs: []const u8, rhs: []const u8) f64 {
    return diagnostic.jaroWinklerSimilarity(lhs, rhs);
}

/// Returns `true` when `raw_query` is empty, malformed, contains control bytes, or escapes workspace directory bounds.
pub fn isMalformedOrEscapingDocQuery(raw_query: []const u8) bool {
    for (raw_query) |byte_val| {
        if (std.ascii.isControl(byte_val)) return true;
    }
    const trimmed = std.mem.trim(u8, raw_query, " `");
    if (trimmed.len == 0) return true;
    if (std.mem.eql(u8, trimmed, ".") or std.mem.eql(u8, trimmed, "..")) return true;
    if (trimmed[0] == '/' or trimmed[0] == '\\') return true;
    if (trimmed[trimmed.len - 1] == '/' or trimmed[trimmed.len - 1] == '\\') return true;
    if (std.mem.indexOfScalar(u8, trimmed, ':') != null) return true;
    if (std.mem.indexOfScalar(u8, trimmed, ' ') != null) return true;

    var prev_was_sep = false;
    for (trimmed) |ch_b| {
        const is_sep = (ch_b == '/' or ch_b == '\\');
        if (is_sep and prev_was_sep) return true;
        prev_was_sep = is_sep;
    }

    const body = if (std.mem.startsWith(u8, trimmed, "./") or std.mem.startsWith(u8, trimmed, ".\\"))
        trimmed[2..]
    else
        trimmed;
    if (body.len == 0) return true;
    if (body[0] == '.' or body[body.len - 1] == '.') return true;
    if (std.mem.indexOf(u8, body, "..") != null) return true;

    var seg_start: usize = 0;
    var slash_seg_count: usize = 0;
    for (body, 0..) |ch_b, idx| {
        if (ch_b == '/' or ch_b == '\\') {
            const seg = body[seg_start..idx];
            if (seg.len == 0 or seg[0] == '.' or seg[seg.len - 1] == '.') return true;
            if (std.mem.indexOfScalar(u8, seg, '.') != null) return true;
            slash_seg_count += 1;
            if (slash_seg_count >= MAX_DOC_QUERY_SEGMENTS) return true;
            seg_start = idx + 1;
        }
    }
    const last_seg = body[seg_start..];
    if (last_seg.len == 0 or last_seg[0] == '.' or last_seg[last_seg.len - 1] == '.') return true;
    const dot_count = std.mem.count(u8, last_seg, ".");
    if (slash_seg_count + dot_count + 1 > MAX_DOC_QUERY_SEGMENTS) return true;
    return false;
}

/// Normalizes both canonical slash+dot (`cx/fs.File.open`) and dotted (`cx.fs.File.open`) doc queries.
pub fn normalizeDocQuery(
    allocator: std.mem.Allocator,
    raw_query: []const u8,
    explicit_pkg_opt: ?[]const u8,
) !NormalizedDocQuery {
    var trimmed = std.mem.trim(u8, raw_query, " \t`");
    var had_rel_dot = false;
    if (std.mem.startsWith(u8, trimmed, "./")) {
        trimmed = trimmed[2..];
        had_rel_dot = true;
    }

    // Normalize backslashes to forward slashes:
    const slash_norm = try allocator.dupe(u8, trimmed);
    defer allocator.free(slash_norm);
    for (slash_norm) |*ch_ptr| {
        if (ch_ptr.* == '\\') ch_ptr.* = '/';
    }

    var mod_stem: []u8 = undefined;
    var sym_tail: []u8 = undefined;

    if (std.mem.indexOfScalar(u8, slash_norm, '/') != null) {
        const parts = splitSlashDotQuery(slash_norm);
        var clean_mod = parts.mod_part;
        if (std.mem.endsWith(u8, clean_mod, ".cx")) {
            clean_mod = clean_mod[0 .. clean_mod.len - ".cx".len];
        }
        if (std.mem.startsWith(u8, clean_mod, "src/")) {
            clean_mod = clean_mod["src/".len..];
        }
        mod_stem = try allocator.dupe(u8, clean_mod);
        sym_tail = try allocator.dupe(u8, parts.sym_part);
    } else if (std.mem.indexOfScalar(u8, slash_norm, '.') == null) {
        mod_stem = try allocator.dupe(u8, slash_norm);
        sym_tail = try allocator.dupe(u8, "");
    } else if (std.mem.startsWith(u8, slash_norm, "cx.") or std.mem.startsWith(u8, slash_norm, "core.")) {
        // Match longest known `cx/*` or `core/*` module prefix across dotted segments:
        var segments: [12][]const u8 = undefined;
        var seg_count: usize = 0;
        var split_it = std.mem.splitScalar(u8, slash_norm, '.');
        while (split_it.next()) |seg| {
            if (seg_count < segments.len) {
                segments[seg_count] = seg;
                seg_count += 1;
            }
        }
        var best_mod_segs: usize = 1;
        var try_len = seg_count;
        while (try_len >= 1) : (try_len -= 1) {
            var cand_buf: [128]u8 = undefined;
            var cand_pos: usize = 0;
            var fits = true;
            for (segments[0..try_len], 0..) |seg, s_i| {
                const needed = seg.len + (if (s_i > 0) @as(usize, 1) else 0);
                if (cand_pos + needed > cand_buf.len) {
                    fits = false;
                    break;
                }
                if (s_i > 0) {
                    cand_buf[cand_pos] = '/';
                    cand_pos += 1;
                }
                @memcpy(cand_buf[cand_pos .. cand_pos + seg.len], seg);
                cand_pos += seg.len;
            }
            if (fits and KNOWN_STD_MODULE_MAP.has(cand_buf[0..cand_pos])) {
                best_mod_segs = try_len;
                break;
            }
        }

        var mod_buf: std.ArrayListUnmanaged(u8) = .empty;
        errdefer mod_buf.deinit(allocator);
        for (segments[0..best_mod_segs], 0..) |seg, s_i| {
            if (s_i > 0) try mod_buf.append(allocator, '/');
            try mod_buf.appendSlice(allocator, seg);
        }
        mod_stem = try mod_buf.toOwnedSlice(allocator);

        var tail_buf: std.ArrayListUnmanaged(u8) = .empty;
        errdefer tail_buf.deinit(allocator);
        for (segments[best_mod_segs..seg_count], 0..) |seg, s_i| {
            if (s_i > 0) try tail_buf.append(allocator, '.');
            try tail_buf.appendSlice(allocator, seg);
        }
        sym_tail = try tail_buf.toOwnedSlice(allocator);
    } else {
        // Dotted workspace or package query (`my_mod.MyType.method` or `net.parse_frame`):
        var segments: [12][]const u8 = undefined;
        var seg_count: usize = 0;
        var split_it = std.mem.splitScalar(u8, slash_norm, '.');
        while (split_it.next()) |seg| {
            if (seg_count < segments.len) {
                segments[seg_count] = seg;
                seg_count += 1;
            }
        }
        var mod_segs: usize = 0;
        while (mod_segs < seg_count and !startsWithAsciiUpper(segments[mod_segs])) : (mod_segs += 1) {}
        if (mod_segs == seg_count and seg_count >= 2) {
            mod_segs = seg_count - 1;
        }
        if (mod_segs == 0) {
            mod_stem = try allocator.dupe(u8, "");
            sym_tail = try allocator.dupe(u8, slash_norm);
        } else {
            var mod_buf: std.ArrayListUnmanaged(u8) = .empty;
            errdefer mod_buf.deinit(allocator);
            for (segments[0..mod_segs], 0..) |seg, s_i| {
                if (s_i > 0) try mod_buf.append(allocator, '/');
                try mod_buf.appendSlice(allocator, seg);
            }
            mod_stem = try mod_buf.toOwnedSlice(allocator);

            var tail_buf: std.ArrayListUnmanaged(u8) = .empty;
            errdefer tail_buf.deinit(allocator);
            for (segments[mod_segs..seg_count], 0..) |seg, s_i| {
                if (s_i > 0) try tail_buf.append(allocator, '.');
                try tail_buf.appendSlice(allocator, seg);
            }
            sym_tail = try tail_buf.toOwnedSlice(allocator);
        }
    }
    errdefer allocator.free(mod_stem);
    errdefer allocator.free(sym_tail);

    // Prepend `<dep_snake>` when `--pkg <dep>` was passed and not already prefixed:
    if (explicit_pkg_opt) |pkg_raw| {
        const pkg_snake = try allocator.dupe(u8, pkg_raw);
        defer allocator.free(pkg_snake);
        for (pkg_snake) |*ch_ptr| {
            if (ch_ptr.* == '-') ch_ptr.* = '_' else ch_ptr.* = std.ascii.toLower(ch_ptr.*);
        }
        const has_pkg_prefix = std.mem.eql(u8, mod_stem, pkg_snake) or
            (std.mem.startsWith(u8, mod_stem, pkg_snake) and
                mod_stem.len > pkg_snake.len and
                mod_stem[pkg_snake.len] == '/');
        if (mod_stem.len == 0) {
            allocator.free(mod_stem);
            mod_stem = try allocator.dupe(u8, pkg_snake);
        } else if (!has_pkg_prefix) {
            const prefixed_mod = try std.fmt.allocPrint(allocator, "{s}/{s}", .{ pkg_snake, mod_stem });
            allocator.free(mod_stem);
            mod_stem = prefixed_mod;
        }
    } else if (std.mem.startsWith(u8, mod_stem, "pkg/")) {
        const stripped_pkg = try allocator.dupe(u8, mod_stem["pkg/".len..]);
        allocator.free(mod_stem);
        mod_stem = stripped_pkg;
    }

    const canonical_fqn = if (mod_stem.len > 0 and sym_tail.len > 0)
        try std.fmt.allocPrint(allocator, "{s}.{s}", .{ mod_stem, sym_tail })
    else if (mod_stem.len > 0)
        try allocator.dupe(u8, mod_stem)
    else
        try allocator.dupe(u8, sym_tail);

    const namespace: DocQueryNamespace = if (explicit_pkg_opt != null)
        .external_or_root_pkg
    else if (!had_rel_dot and (std.mem.eql(u8, mod_stem, "core") or std.mem.startsWith(u8, mod_stem, "core/")))
        .internal_core
    else if (!had_rel_dot and (std.mem.eql(u8, mod_stem, "cx") or std.mem.startsWith(u8, mod_stem, "cx/")))
        .stdlib_cx
    else
        .workspace_local;

    return .{
        .namespace = namespace,
        .canonical_fqn = canonical_fqn,
        .module_stem = mod_stem,
        .symbol_tail = sym_tail,
    };
}

/// Parses `corex doc` CLI arguments and executes `< 5 ms` documentation introspection (`0` = ok, `1` = error).
pub fn runDocCommand(
    allocator: std.mem.Allocator,
    io: std.Io,
    environ_map: ?*const std.process.Environ.Map,
    args: []const []const u8,
    corex_version: []const u8,
    stdout_style: StyleConfig,
    stderr_style: StyleConfig,
    stdout_writer: *std.Io.Writer,
    stderr_writer: *std.Io.Writer,
) !u8 {
    var options = DocCommandOptions{
        .corex_version = corex_version,
        .style_config = stdout_style,
    };

    // Pre-detect valid `--format=json` across `args` so early flag diagnostics honor JSON mode:
    {
        var pre_idx: usize = 0;
        var pre_fmt: ?DocOutputFormat = null;
        var pre_all_valid = true;
        while (pre_idx < args.len) : (pre_idx += 1) {
            const pre_tok = args[pre_idx];
            if (std.mem.eql(u8, pre_tok, "--")) break;
            if (std.mem.eql(u8, pre_tok, "--format")) {
                if (pre_idx + 1 >= args.len) {
                    pre_all_valid = false;
                    break;
                }
                pre_idx += 1;
                if (DocOutputFormat.parse(args[pre_idx])) |parsed_f| {
                    pre_fmt = parsed_f;
                } else {
                    pre_all_valid = false;
                    break;
                }
            } else if (std.mem.startsWith(u8, pre_tok, "--format=")) {
                if (DocOutputFormat.parse(pre_tok["--format=".len..])) |parsed_f| {
                    pre_fmt = parsed_f;
                } else {
                    pre_all_valid = false;
                    break;
                }
            }
        }
        if (pre_all_valid) {
            if (pre_fmt) |valid_fmt| options.format = valid_fmt;
        }
    }

    // [1] Parse `corex doc` flags (`=` and whitespace forms) in a single linear scan:
    var search_query_opt: ?[]const u8 = null;
    var signatures_mod_opt: ?[]const u8 = null;
    var positional_query_opt: ?[]const u8 = null;
    var saw_double_dash = false;
    var idx: usize = 0;
    while (idx < args.len) : (idx += 1) {
        const tok = args[idx];
        if (!saw_double_dash and std.mem.eql(u8, tok, "--")) {
            saw_double_dash = true;
            continue;
        }
        if (!saw_double_dash and std.mem.startsWith(u8, tok, "-")) {
            if (std.mem.eql(u8, tok, "--llm-guide")) {
                options.is_llm_guide = true;
            } else if (std.mem.eql(u8, tok, "--internal-core")) {
                options.allow_internal_core = true;
            } else if (std.mem.eql(u8, tok, "--signatures")) {
                options.is_signatures_mode = true;
                if (idx + 1 < args.len and !std.mem.startsWith(u8, args[idx + 1], "-")) {
                    const next_val = args[idx + 1];
                    if (std.mem.trim(u8, next_val, " \t\r\n").len == 0) {
                        try emitDocCliDiagnostic(
                            allocator,
                            io,
                            options.format,
                            stdout_writer,
                            stderr_writer,
                            stderr_style,
                            .e0001_unknown_cli_flag,
                            "`--signatures` `<module>` argument cannot be empty or whitespace-only",
                            "help: omit `<module>` or pass a valid path such as `corex doc --signatures cx/fs`",
                        );
                        return 1;
                    }
                    if (signatures_mod_opt == null and positional_query_opt == null) {
                        idx += 1;
                        signatures_mod_opt = next_val;
                    }
                }
            } else if (std.mem.startsWith(u8, tok, "--signatures=")) {
                options.is_signatures_mode = true;
                const val = tok["--signatures=".len..];
                if (std.mem.trim(u8, val, " \t\r\n").len == 0) {
                    try emitDocCliDiagnostic(
                        allocator,
                        io,
                        options.format,
                        stdout_writer,
                        stderr_writer,
                        stderr_style,
                        .e0001_unknown_cli_flag,
                        "`--signatures=` requires a non-empty `<module>` value",
                        "help: pass `--signatures` without `=` or `--signatures=cx/fs`",
                    );
                    return 1;
                }
                signatures_mod_opt = val;
            } else if (std.mem.eql(u8, tok, "--search")) {
                if (idx + 1 >= args.len) {
                    try emitDocCliDiagnostic(
                        allocator,
                        io,
                        options.format,
                        stdout_writer,
                        stderr_writer,
                        stderr_style,
                        .e0003_missing_cli_argument,
                        "`--search` requires a `<query>` argument",
                        "help: usage: `corex doc --search <query>`",
                    );
                    return 1;
                }
                idx += 1;
                const val = args[idx];
                if (std.mem.trim(u8, val, " \t\r\n").len == 0) {
                    try emitDocCliDiagnostic(
                        allocator,
                        io,
                        options.format,
                        stdout_writer,
                        stderr_writer,
                        stderr_style,
                        .e0001_unknown_cli_flag,
                        "`--search` `<query>` cannot be empty or whitespace-only",
                        "help: usage: `corex doc --search <query>`",
                    );
                    return 1;
                }
                options.is_search_mode = true;
                search_query_opt = val;
            } else if (std.mem.startsWith(u8, tok, "--search=")) {
                const val = tok["--search=".len..];
                if (std.mem.trim(u8, val, " \t\r\n").len == 0) {
                    try emitDocCliDiagnostic(
                        allocator,
                        io,
                        options.format,
                        stdout_writer,
                        stderr_writer,
                        stderr_style,
                        .e0001_unknown_cli_flag,
                        "`--search=` requires a non-empty `<query>` argument",
                        null,
                    );
                    return 1;
                }
                options.is_search_mode = true;
                search_query_opt = val;
            } else if (std.mem.eql(u8, tok, "--format")) {
                if (idx + 1 >= args.len) {
                    try emitDocCliDiagnostic(
                        allocator,
                        io,
                        .pretty,
                        stdout_writer,
                        stderr_writer,
                        stderr_style,
                        .e0022_invalid_cli_output_format,
                        "missing output format after `--format`",
                        "help: valid `corex doc` formats are `pretty`, `md`, and `json`",
                    );
                    return 1;
                }
                idx += 1;
                options.format = DocOutputFormat.parse(args[idx]) orelse {
                    const msg = try std.fmt.allocPrint(
                        allocator,
                        "invalid CLI output format `{s}` for `corex doc`",
                        .{args[idx]},
                    );
                    defer allocator.free(msg);
                    try emitDocCliDiagnostic(
                        allocator,
                        io,
                        .pretty,
                        stdout_writer,
                        stderr_writer,
                        stderr_style,
                        .e0022_invalid_cli_output_format,
                        msg,
                        "help: valid `corex doc` formats are `pretty`, `md`, and `json`",
                    );
                    return 1;
                };
            } else if (std.mem.startsWith(u8, tok, "--format=")) {
                const raw_fmt = tok["--format=".len..];
                options.format = DocOutputFormat.parse(raw_fmt) orelse {
                    const msg = try std.fmt.allocPrint(
                        allocator,
                        "invalid CLI output format `{s}` for `corex doc`",
                        .{raw_fmt},
                    );
                    defer allocator.free(msg);
                    try emitDocCliDiagnostic(
                        allocator,
                        io,
                        .pretty,
                        stdout_writer,
                        stderr_writer,
                        stderr_style,
                        .e0022_invalid_cli_output_format,
                        msg,
                        "help: valid `corex doc` formats are `pretty`, `md`, and `json`",
                    );
                    return 1;
                };
            } else if (std.mem.eql(u8, tok, "--out") or std.mem.eql(u8, tok, "-o")) {
                if (idx + 1 >= args.len) {
                    try emitDocCliDiagnostic(
                        allocator,
                        io,
                        options.format,
                        stdout_writer,
                        stderr_writer,
                        stderr_style,
                        .e0003_missing_cli_argument,
                        "`--out` requires a destination file `<path>`",
                        null,
                    );
                    return 1;
                }
                idx += 1;
                const val = args[idx];
                if (std.mem.trim(u8, val, " \t\r\n").len == 0) {
                    try emitDocCliDiagnostic(
                        allocator,
                        io,
                        options.format,
                        stdout_writer,
                        stderr_writer,
                        stderr_style,
                        .e0001_unknown_cli_flag,
                        "`--out` destination `<path>` cannot be empty or whitespace-only",
                        null,
                    );
                    return 1;
                }
                options.out_path = val;
            } else if (std.mem.startsWith(u8, tok, "--out=")) {
                const val = tok["--out=".len..];
                if (std.mem.trim(u8, val, " \t\r\n").len == 0) {
                    try emitDocCliDiagnostic(
                        allocator,
                        io,
                        options.format,
                        stdout_writer,
                        stderr_writer,
                        stderr_style,
                        .e0001_unknown_cli_flag,
                        "`--out=` requires a non-empty file `<path>`",
                        null,
                    );
                    return 1;
                }
                options.out_path = val;
            } else if (std.mem.eql(u8, tok, "--pkg")) {
                if (idx + 1 >= args.len) {
                    try emitDocCliDiagnostic(
                        allocator,
                        io,
                        options.format,
                        stdout_writer,
                        stderr_writer,
                        stderr_style,
                        .e0003_missing_cli_argument,
                        "`--pkg` requires a dependency package `<name>`",
                        null,
                    );
                    return 1;
                }
                idx += 1;
                const val = args[idx];
                if (std.mem.trim(u8, val, " \t\r\n").len == 0) {
                    try emitDocCliDiagnostic(
                        allocator,
                        io,
                        options.format,
                        stdout_writer,
                        stderr_writer,
                        stderr_style,
                        .e0001_unknown_cli_flag,
                        "`--pkg` dependency `<name>` cannot be empty or whitespace-only",
                        null,
                    );
                    return 1;
                }
                options.pkg_name = val;
            } else if (std.mem.startsWith(u8, tok, "--pkg=")) {
                const val = tok["--pkg=".len..];
                if (std.mem.trim(u8, val, " \t\r\n").len == 0) {
                    try emitDocCliDiagnostic(
                        allocator,
                        io,
                        options.format,
                        stdout_writer,
                        stderr_writer,
                        stderr_style,
                        .e0001_unknown_cli_flag,
                        "`--pkg=` requires a non-empty dependency `<name>`",
                        null,
                    );
                    return 1;
                }
                options.pkg_name = val;
            } else {
                const msg = try std.fmt.allocPrint(allocator, "unknown `corex doc` option `{s}`", .{tok});
                defer allocator.free(msg);
                try emitDocCliDiagnostic(
                    allocator,
                    io,
                    options.format,
                    stdout_writer,
                    stderr_writer,
                    stderr_style,
                    .e0001_unknown_cli_flag,
                    msg,
                    "help: run `corex doc --help` to view supported options",
                );
                return 1;
            }
            continue;
        }

        if (positional_query_opt != null) {
            const msg = try std.fmt.allocPrint(
                allocator,
                "unexpected extra positional argument `{s}` for `corex doc`",
                .{tok},
            );
            defer allocator.free(msg);
            try emitDocCliDiagnostic(
                allocator,
                io,
                options.format,
                stdout_writer,
                stderr_writer,
                stderr_style,
                .e0001_unknown_cli_flag,
                msg,
                "help: pass a single `<symbol>` or `<module>` path",
            );
            return 1;
        }
        positional_query_opt = tok;
    }

    if (options.is_llm_guide and
        (positional_query_opt != null or
            options.is_search_mode or
            options.is_signatures_mode or
            options.pkg_name != null))
    {
        try emitDocCliDiagnostic(
            allocator,
            io,
            options.format,
            stdout_writer,
            stderr_writer,
            stderr_style,
            .e0001_unknown_cli_flag,
            "`--llm-guide` cannot be combined with symbol queries, `--search`, `--signatures`, or `--pkg`",
            "help: run `corex doc --llm-guide` by itself (optionally with `--out <path>`)",
        );
        return 1;
    }
    if (options.is_search_mode and (positional_query_opt != null or options.is_signatures_mode)) {
        try emitDocCliDiagnostic(
            allocator,
            io,
            options.format,
            stdout_writer,
            stderr_writer,
            stderr_style,
            .e0001_unknown_cli_flag,
            "`--search` cannot be combined with a positional `<symbol>` query or `--signatures`",
            "help: run `corex doc --search <query>` without extra symbol arguments",
        );
        return 1;
    }
    if (signatures_mod_opt != null and positional_query_opt != null) {
        try emitDocCliDiagnostic(
            allocator,
            io,
            options.format,
            stdout_writer,
            stderr_writer,
            stderr_style,
            .e0001_unknown_cli_flag,
            "conflicting module arguments passed to `--signatures` and positional `<symbol>`",
            "help: pass a single module path via `corex doc --signatures <module>`",
        );
        return 1;
    }
    options.query_arg = search_query_opt orelse (signatures_mod_opt orelse positional_query_opt);

    // [2] Zero-heap `< 35 µs` fast path for `corex doc --llm-guide`:
    if (options.is_llm_guide) {
        if (options.out_path) |dest_path| {
            var guide_buf = std.Io.Writer.Allocating.init(allocator);
            defer guide_buf.deinit();
            try writeEmbeddedLlmGuide(&guide_buf.writer);
            try codegen_abi.atomicWriteOutputFile(io, allocator, dest_path, guide_buf.written());
        } else {
            try writeEmbeddedLlmGuide(stdout_writer);
        }
        return 0;
    }

    // [3] Validate explicit `<symbol>` / `<module>` query syntax before touching disk or caches:
    if (!options.is_search_mode) {
        if (options.query_arg) |explicit_query| {
            if (isMalformedOrEscapingDocQuery(explicit_query)) {
                const msg = try std.fmt.allocPrint(
                    allocator,
                    "invalid or escaping documentation query `{s}`",
                    .{explicit_query},
                );
                defer allocator.free(msg);
                try emitDocCliDiagnostic(
                    allocator,
                    io,
                    options.format,
                    stdout_writer,
                    stderr_writer,
                    stderr_style,
                    .e0021_unknown_doc_symbol,
                    msg,
                    "help: pass a canonical module or symbol path such as `cx/fs.write_atomic`",
                );
                return 1;
            }
        }
    }

    // [4] Initialize lazy `PkgCache` handle and defer stdlib `.cxd` load until needed (`< 1 ms` warm):
    var cache_inst_opt: ?pkg_cache.PkgCache = null;
    defer if (cache_inst_opt) |*c_inst| c_inst.deinit();
    if (pkg_cache.resolveCorexHome(allocator, environ_map)) |home_dir| {
        defer allocator.free(home_dir);
        cache_inst_opt = pkg_cache.PkgCache.init(allocator, home_dir, 64, 64 * 1024 * 1024) catch null;
    } else |_| {}
    const cache_ptr: ?*pkg_cache.PkgCache = if (cache_inst_opt != null) &cache_inst_opt.? else null;

    var stdlib_bundle_opt: ?LoadedCxdBundle = null;
    var has_probed_stdlib = false;
    defer if (stdlib_bundle_opt) |*sb| sb.deinit(allocator);

    var dep_bundle_opt: ?LoadedCxdBundle = if (options.pkg_name) |dep_n|
        try loadOrBuildDependencyPkgCxdBundle(allocator, io, cache_ptr, dep_n)
    else
        null;
    defer if (dep_bundle_opt) |*db_b| db_b.deinit(allocator);

    if (options.pkg_name != null and dep_bundle_opt == null) {
        const msg = try std.fmt.allocPrint(
            allocator,
            "unknown or unindexed dependency package `{s}`",
            .{options.pkg_name.?},
        );
        defer allocator.free(msg);
        try emitDocCliDiagnostic(
            allocator,
            io,
            options.format,
            stdout_writer,
            stderr_writer,
            stderr_style,
            .e0021_unknown_doc_symbol,
            msg,
            "help: verify `[dependencies]` in `corex.toml` and `corex.lock`",
        );
        return 1;
    }

    var out_alloc = std.Io.Writer.Allocating.init(allocator);
    defer out_alloc.deinit();

    // [5] Handle `--search <query>` across active views:
    if (options.is_search_mode) {
        if (dep_bundle_opt == null and !has_probed_stdlib) {
            has_probed_stdlib = true;
            stdlib_bundle_opt = try loadOrBuildStdlibCxdBundle(allocator, io, cache_ptr, options.corex_version);
        }
        var ws_bundle_opt: ?LoadedCxdBundle = null;
        defer if (ws_bundle_opt) |*wb| wb.deinit(allocator);
        if (options.pkg_name == null) {
            var ws_builder = CxdBuilder.init(allocator);
            defer ws_builder.deinit();
            if ((try indexDirectoryPackageIntoBuilder(allocator, io, &ws_builder, ".", "", false)) > 0) {
                const ws_bytes = try ws_builder.finishAlloc(allocator, @splat(0));
                ws_bundle_opt = .{
                    .view = try CxdView.parseAndValidate(ws_bytes),
                    .owned_bytes = ws_bytes,
                };
            }
        }

        var view_list: [3]CxdView = undefined;
        var view_len: usize = 0;
        if (dep_bundle_opt) |db_b| {
            view_list[view_len] = db_b.view;
            view_len += 1;
        } else {
            if (ws_bundle_opt) |wb| {
                view_list[view_len] = wb.view;
                view_len += 1;
            }
            if (stdlib_bundle_opt) |sb| {
                view_list[view_len] = sb.view;
                view_len += 1;
            }
        }

        try renderSymbolSearch(
            allocator,
            &out_alloc.writer,
            options.format,
            options.query_arg orelse "",
            options.allow_internal_core,
            view_list[0..view_len],
        );
        try flushDocOutput(allocator, io, options.out_path, stdout_writer, out_alloc.written());
        return 0;
    }

    // [6] Handle corpus export / overview when `<symbol>` is omitted (`corex doc --format=json`):
    if (options.query_arg == null and !options.is_signatures_mode) {
        if (dep_bundle_opt == null and !has_probed_stdlib) {
            has_probed_stdlib = true;
            stdlib_bundle_opt = try loadOrBuildStdlibCxdBundle(allocator, io, cache_ptr, options.corex_version);
        }
        var ws_bundle_opt: ?LoadedCxdBundle = null;
        defer if (ws_bundle_opt) |*wb| wb.deinit(allocator);
        if (options.pkg_name == null) {
            var ws_builder = CxdBuilder.init(allocator);
            defer ws_builder.deinit();
            if ((try indexDirectoryPackageIntoBuilder(allocator, io, &ws_builder, ".", "", false)) > 0) {
                const ws_bytes = try ws_builder.finishAlloc(allocator, @splat(0));
                ws_bundle_opt = .{
                    .view = try CxdView.parseAndValidate(ws_bytes),
                    .owned_bytes = ws_bytes,
                };
            }
        }

        var view_list: [3]CxdView = undefined;
        var view_len: usize = 0;
        if (dep_bundle_opt) |db_b| {
            view_list[view_len] = db_b.view;
            view_len += 1;
        } else {
            if (ws_bundle_opt) |wb| {
                view_list[view_len] = wb.view;
                view_len += 1;
            }
            if (stdlib_bundle_opt) |sb| {
                view_list[view_len] = sb.view;
                view_len += 1;
            }
        }
        try renderFullCorpusOrOverview(allocator, &out_alloc.writer, options, view_list[0..view_len]);
        try flushDocOutput(allocator, io, options.out_path, stdout_writer, out_alloc.written());
        return 0;
    }

    // [7] Normalize `<symbol>` / `<module>` query and enforce `--internal-core` firewall:
    const raw_target = options.query_arg orelse (if (options.pkg_name != null) "" else "cx");
    var norm = try normalizeDocQuery(allocator, raw_target, options.pkg_name);
    defer norm.deinit(allocator);

    const targets_core_stem = std.mem.eql(u8, norm.module_stem, "core") or
        std.mem.startsWith(u8, norm.module_stem, "core/");
    if (!options.allow_internal_core and
        (norm.namespace == .internal_core or
            (targets_core_stem and hasCwdFile(io, "core/lib.cx"))))
    {
        const msg = try std.fmt.allocPrint(
            allocator,
            "`{s}` belongs to internal compiler kernel `core/*`",
            .{norm.canonical_fqn},
        );
        defer allocator.free(msg);
        try emitDocCliDiagnostic(
            allocator,
            io,
            options.format,
            stdout_writer,
            stderr_writer,
            stderr_style,
            .e0021_unknown_doc_symbol,
            msg,
            "help: query the public `cx/*` stdlib surface instead, or pass `--internal-core`",
        );
        return 1;
    }

    // [8] Resolve target in Warm `.cxd` (`< 1 ms`) or Cold Workspace `.cx` (`< 4 ms`):
    var local_ws_bundle_opt: ?LoadedCxdBundle = null;
    defer if (local_ws_bundle_opt) |*lwb| lwb.deinit(allocator);
    var local_ws_disk_path_opt: ?[]u8 = null;
    defer if (local_ws_disk_path_opt) |dp| allocator.free(dp);
    var local_ws_sym_tail_opt: ?[]u8 = null;
    defer if (local_ws_sym_tail_opt) |st| allocator.free(st);

    var matched_view: ?CxdView = null;
    var matched_idx: u32 = 0;

    if (dep_bundle_opt) |db_b| {
        if (db_b.view.findSymbolIndex(norm.canonical_fqn) orelse
            try resolveCrossModuleImplOrReexportIndex(allocator, db_b.view, norm.module_stem, norm.symbol_tail)) |found_i|
        {
            matched_view = db_b.view;
            matched_idx = found_i;
        }
    } else if (norm.namespace == .stdlib_cx or norm.namespace == .internal_core) {
        if (!has_probed_stdlib) {
            has_probed_stdlib = true;
            stdlib_bundle_opt = try loadOrBuildStdlibCxdBundle(allocator, io, cache_ptr, options.corex_version);
        }
        if (stdlib_bundle_opt) |sb| {
            if (sb.view.findSymbolIndex(norm.canonical_fqn) orelse
                try resolveCrossModuleImplOrReexportIndex(allocator, sb.view, norm.module_stem, norm.symbol_tail)) |found_i|
            {
                matched_view = sb.view;
                matched_idx = found_i;
            }
        }
    } else {
        // Cold Workspace `1 File = 1 Module` $O(1)$ lookup (`0` stdlib `.cxd` I/O on workspace hits):
        if (try resolveWorkspaceModuleOrInlineModFileAlloc(
            allocator,
            io,
            norm.module_stem,
            norm.symbol_tail,
            options.allow_internal_core,
        )) |ws_file| {
            defer allocator.free(ws_file.effective_mod_fqn);
            local_ws_disk_path_opt = ws_file.disk_path;
            local_ws_sym_tail_opt = ws_file.effective_sym_tail;
            const eff_sym_tail = ws_file.effective_sym_tail;
            if (std.Io.Dir.cwd().readFileAlloc(io, ws_file.disk_path, allocator, .limited(16 * 1024 * 1024))) |src_b| {
                defer allocator.free(src_b);
                var ws_builder = CxdBuilder.init(allocator);
                defer ws_builder.deinit();
                var err_graph = WorkspaceErrorGraph.init(allocator);
                defer err_graph.deinit();

                try indexModuleSourceIntoCxdBuilderWithErrorGraph(
                    allocator,
                    &ws_builder,
                    src_b,
                    ws_file.disk_path,
                    ws_file.effective_mod_fqn,
                    0,
                    !options.is_signatures_mode,
                    if (options.is_signatures_mode) null else &err_graph,
                );

                const probe_fqn = if (eff_sym_tail.len > 0)
                    try std.fmt.allocPrint(allocator, "{s}.{s}", .{ ws_file.effective_mod_fqn, eff_sym_tail })
                else
                    try allocator.dupe(u8, ws_file.effective_mod_fqn);
                defer allocator.free(probe_fqn);

                // Lazily index up to `MAX_WORKSPACE_SIBLING_ERROR_FILES` (`8`) sibling `.cx` error modules (`T!E` / `@from`):
                if (!options.is_signatures_mode and eff_sym_tail.len > 0) {
                    const ErrorQueueItem = struct {
                        /// Owned target error type FQN (`"errors.AppError"`).
                        err_fqn: []u8,
                        /// Transitive `@from` / `@derive(From)` unwrapping depth (`0..MAX_ERROR_FROM_DEPTH`).
                        depth: u8,
                    };
                    var err_queue: std.ArrayListUnmanaged(ErrorQueueItem) = .empty;
                    defer {
                        for (err_queue.items) |q_item| allocator.free(q_item.err_fqn);
                        err_queue.deinit(allocator);
                    }
                    var visited_err_fqns: std.StringHashMapUnmanaged(void) = .empty;
                    defer {
                        var vit = visited_err_fqns.keyIterator();
                        while (vit.next()) |vk| allocator.free(vk.*);
                        visited_err_fqns.deinit(allocator);
                    }
                    var indexed_mod_stems: std.StringHashMapUnmanaged(void) = .empty;
                    defer {
                        var mit = indexed_mod_stems.keyIterator();
                        while (mit.next()) |mk| allocator.free(mk.*);
                        indexed_mod_stems.deinit(allocator);
                    }
                    var indexed_disk_paths: std.StringHashMapUnmanaged(void) = .empty;
                    defer {
                        var dit = indexed_disk_paths.keyIterator();
                        while (dit.next()) |dk| allocator.free(dk.*);
                        indexed_disk_paths.deinit(allocator);
                    }

                    const init_mod_dup = try allocator.dupe(u8, ws_file.effective_mod_fqn);
                    errdefer allocator.free(init_mod_dup);
                    try indexed_mod_stems.put(allocator, init_mod_dup, {});
                    const init_disk_dup = try allocator.dupe(u8, ws_file.disk_path);
                    errdefer allocator.free(init_disk_dup);
                    try indexed_disk_paths.put(allocator, init_disk_dup, {});

                    for (err_graph.targetsFor(probe_fqn)) |init_err_fqn| {
                        const dup_err = try allocator.dupe(u8, init_err_fqn);
                        errdefer allocator.free(dup_err);
                        try err_queue.append(allocator, .{ .err_fqn = dup_err, .depth = 0 });
                    }

                    var sibling_files_indexed: usize = 0;
                    var queue_head: usize = 0;
                    while (queue_head < err_queue.items.len) : (queue_head += 1) {
                        const cur_item = err_queue.items[queue_head];
                        if (visited_err_fqns.contains(cur_item.err_fqn)) continue;
                        const visited_dup = try allocator.dupe(u8, cur_item.err_fqn);
                        errdefer allocator.free(visited_dup);
                        try visited_err_fqns.put(allocator, visited_dup, {});

                        const split_err = splitSlashDotQuery(cur_item.err_fqn);
                        const err_mod_stem = split_err.mod_part;
                        const is_std_or_core = std.mem.eql(u8, err_mod_stem, "cx") or
                            std.mem.startsWith(u8, err_mod_stem, "cx/") or
                            std.mem.eql(u8, err_mod_stem, "core") or
                            std.mem.startsWith(u8, err_mod_stem, "core/");

                        if (!is_std_or_core and
                            split_err.sym_part.len > 0 and
                            !indexed_mod_stems.contains(err_mod_stem) and
                            sibling_files_indexed < MAX_WORKSPACE_SIBLING_ERROR_FILES)
                        {
                            const stem_dup = try allocator.dupe(u8, err_mod_stem);
                            errdefer allocator.free(stem_dup);
                            try indexed_mod_stems.put(allocator, stem_dup, {});

                            if (try resolveWorkspaceModuleFilePathAlloc(
                                allocator,
                                io,
                                err_mod_stem,
                                options.allow_internal_core,
                            )) |sib_file| {
                                defer allocator.free(sib_file.disk_path);
                                defer allocator.free(sib_file.effective_mod_fqn);
                                if (!indexed_disk_paths.contains(sib_file.disk_path)) {
                                    const disk_dup = try allocator.dupe(u8, sib_file.disk_path);
                                    errdefer allocator.free(disk_dup);
                                    try indexed_disk_paths.put(allocator, disk_dup, {});
                                    if (!indexed_mod_stems.contains(sib_file.effective_mod_fqn)) {
                                        const eff_dup = try allocator.dupe(u8, sib_file.effective_mod_fqn);
                                        errdefer allocator.free(eff_dup);
                                        try indexed_mod_stems.put(allocator, eff_dup, {});
                                    }
                                    if (std.Io.Dir.cwd().readFileAlloc(
                                        io,
                                        sib_file.disk_path,
                                        allocator,
                                        .limited(16 * 1024 * 1024),
                                    )) |sib_src| {
                                        defer allocator.free(sib_src);
                                        sibling_files_indexed += 1;
                                        try indexModuleSourceIntoCxdBuilderWithErrorGraph(
                                            allocator,
                                            &ws_builder,
                                            sib_src,
                                            sib_file.disk_path,
                                            sib_file.effective_mod_fqn,
                                            @intCast(sibling_files_indexed),
                                            true,
                                            &err_graph,
                                        );
                                    } else |_| {}
                                }
                            }
                        }

                        if (cur_item.depth < MAX_ERROR_FROM_DEPTH) {
                            for (err_graph.targetsFor(cur_item.err_fqn)) |next_err_fqn| {
                                if (!visited_err_fqns.contains(next_err_fqn)) {
                                    const next_dup = try allocator.dupe(u8, next_err_fqn);
                                    errdefer allocator.free(next_dup);
                                    try err_queue.append(allocator, .{
                                        .err_fqn = next_dup,
                                        .depth = cur_item.depth + 1,
                                    });
                                }
                            }
                        }
                    }
                }

                const ws_cxd = try ws_builder.finishAlloc(allocator, @splat(0));
                local_ws_bundle_opt = .{
                    .view = try CxdView.parseAndValidate(ws_cxd),
                    .owned_bytes = ws_cxd,
                };

                if (local_ws_bundle_opt.?.view.findSymbolIndex(probe_fqn) orelse
                    try resolveCrossModuleImplOrReexportIndex(
                        allocator,
                        local_ws_bundle_opt.?.view,
                        ws_file.effective_mod_fqn,
                        eff_sym_tail,
                    )) |ws_i|
                {
                    matched_view = local_ws_bundle_opt.?.view;
                    matched_idx = ws_i;
                }
            } else |_| {}
        }

        // Fallback probe in `cx` prelude (`corex doc Vec`, `corex doc String`, `corex doc fs`):
        if (matched_view == null) {
            if (!has_probed_stdlib) {
                has_probed_stdlib = true;
                stdlib_bundle_opt = try loadOrBuildStdlibCxdBundle(allocator, io, cache_ptr, options.corex_version);
            }
            if (stdlib_bundle_opt) |sb| {
                const cx_prefixed = try std.fmt.allocPrint(
                    allocator,
                    "{s}{s}",
                    .{ if (startsWithAsciiUpper(raw_target)) "cx." else "cx/", raw_target },
                );
                defer allocator.free(cx_prefixed);
                if (sb.view.findSymbolIndex(cx_prefixed)) |fb_i| {
                    matched_view = sb.view;
                    matched_idx = fb_i;
                }
            }
        }
    }

    // Lazily load stdlib `.cxd` only on symbol miss (for Jaro–Winkler hints) or cross-stdlib `T!E` error expansion:
    if (!has_probed_stdlib and dep_bundle_opt == null) {
        const needs_stdlib_for_miss = (matched_view == null);
        const needs_stdlib_for_err = if (matched_view) |mv| blk_err_dep: {
            if (options.is_signatures_mode) break :blk_err_dep false;
            const root_err_hash = mv.symbols[matched_idx].error_enum_path_hash;
            if (root_err_hash == 0) break :blk_err_dep false;
            var expected_top_fqn: ?[]const u8 = null;
            for (mv.entriesForSymbol(matched_idx)) |ent| {
                if (ent.kind == .returns) {
                    const ret_err = mv.entryType(ent);
                    if (ret_err.len > 0) expected_top_fqn = ret_err;
                }
            }
            break :blk_err_dep hasExternalErrorTypeReference(
                mv,
                root_err_hash,
                expected_top_fqn,
                0,
                &.{},
            );
        } else false;
        if (needs_stdlib_for_miss or needs_stdlib_for_err) {
            has_probed_stdlib = true;
            stdlib_bundle_opt = try loadOrBuildStdlibCxdBundle(allocator, io, cache_ptr, options.corex_version);
        }
    }

    var all_views_buf: [3]CxdView = undefined;
    var all_views_len: usize = 0;
    if (local_ws_bundle_opt) |lwb| {
        all_views_buf[all_views_len] = lwb.view;
        all_views_len += 1;
    }
    if (dep_bundle_opt) |db_b| {
        all_views_buf[all_views_len] = db_b.view;
        all_views_len += 1;
    }
    if (stdlib_bundle_opt) |sb| {
        all_views_buf[all_views_len] = sb.view;
        all_views_len += 1;
    }

    const active_view = matched_view orelse {
        // Build workspace index if needed so Jaro–Winkler hints cover workspace + stdlib symbols:
        var full_ws_opt: ?LoadedCxdBundle = null;
        defer if (full_ws_opt) |*fw| fw.deinit(allocator);
        if (local_ws_bundle_opt == null and dep_bundle_opt == null) {
            var fb_builder = CxdBuilder.init(allocator);
            defer fb_builder.deinit();
            if ((try indexDirectoryPackageIntoBuilder(allocator, io, &fb_builder, ".", "", true)) > 0) {
                const fb_bytes = try fb_builder.finishAlloc(allocator, @splat(0));
                full_ws_opt = .{
                    .view = try CxdView.parseAndValidate(fb_bytes),
                    .owned_bytes = fb_bytes,
                };
                if (all_views_len < all_views_buf.len) {
                    all_views_buf[all_views_len] = full_ws_opt.?.view;
                    all_views_len += 1;
                }
            }
        }

        const hint_opt = try collectTopJaroWinklerHintsAlloc(
            allocator,
            raw_target,
            norm.canonical_fqn,
            options.allow_internal_core,
            all_views_buf[0..all_views_len],
        );
        defer if (hint_opt) |h_s| allocator.free(h_s);

        const msg = try std.fmt.allocPrint(
            allocator,
            "unknown documentation symbol or module `{s}`",
            .{raw_target},
        );
        defer allocator.free(msg);
        try emitDocCliDiagnostic(
            allocator,
            io,
            options.format,
            stdout_writer,
            stderr_writer,
            stderr_style,
            .e0021_unknown_doc_symbol,
            msg,
            hint_opt,
        );
        return 1;
    };

    // [9] Render `--signatures` or single-symbol card (`pretty` / `md` / `json`):
    if (options.is_signatures_mode) {
        if (active_view.symbols[matched_idx].kind != .module) {
            const msg = try std.fmt.allocPrint(
                allocator,
                "`--signatures` expects a module path, found {s} `{s}`",
                .{ active_view.symbols[matched_idx].kind.asJsonStr(), active_view.symbolFqn(matched_idx) },
            );
            defer allocator.free(msg);
            try emitDocCliDiagnostic(
                allocator,
                io,
                options.format,
                stdout_writer,
                stderr_writer,
                stderr_style,
                .e0021_unknown_doc_symbol,
                msg,
                "help: pass a module such as `corex doc --signatures cx/fs`",
            );
            return 1;
        }
        try renderModuleSignatures(allocator, &out_alloc.writer, options.format, active_view, matched_idx);
        try flushDocOutput(allocator, io, options.out_path, stdout_writer, out_alloc.written());
        return 0;
    }

    const sast_summary_opt: ?FnRegionSummary = if (local_ws_disk_path_opt != null and
        active_view.symbols[matched_idx].kind.isCallable())
        tryProjectWorkspaceCallableSummary(
            allocator,
            io,
            local_ws_disk_path_opt.?,
            local_ws_sym_tail_opt orelse norm.symbol_tail,
            options.allow_internal_core,
        )
    else
        null;

    switch (options.format) {
        .pretty => try renderSymbolPrettyCard(
            allocator,
            &out_alloc.writer,
            stdout_style,
            active_view,
            matched_idx,
            all_views_buf[0..all_views_len],
            sast_summary_opt,
        ),
        .md => try renderSymbolMarkdown(
            allocator,
            &out_alloc.writer,
            active_view,
            matched_idx,
            all_views_buf[0..all_views_len],
            sast_summary_opt,
        ),
        .json => {
            try renderSymbolJsonObject(
                allocator,
                &out_alloc.writer,
                active_view,
                matched_idx,
                all_views_buf[0..all_views_len],
                sast_summary_opt,
                true,
            );
            try out_alloc.writer.writeByte('\n');
        },
    }

    try flushDocOutput(allocator, io, options.out_path, stdout_writer, out_alloc.written());
    return 0;
}

// ---------------------------------------- TESTS ----------------------------------------

test "test_embedded_llm_guide_inflates_within_bpe_and_deflate_budgets" {
    try std.testing.expect(EMBEDDED_LLM_GUIDE_DEFLATE.len > 0);
    try std.testing.expect(EMBEDDED_LLM_GUIDE_DEFLATE.len <= 4096);

    var out_buf = std.Io.Writer.Allocating.init(std.testing.allocator);
    defer out_buf.deinit();
    try writeEmbeddedLlmGuide(&out_buf.writer);

    const guide_utf8 = out_buf.written();
    const bpe_tokens = estimateCalibratedBpeTokens(guide_utf8);
    try std.testing.expect(bpe_tokens >= 1800 and bpe_tokens <= 2500);
}

test "test_normalize_doc_query_and_escaping_query_jail" {
    const allocator = std.testing.allocator;

    var q1 = try normalizeDocQuery(allocator, "cx.fs.File.open", null);
    defer q1.deinit(allocator);
    try std.testing.expectEqual(DocQueryNamespace.stdlib_cx, q1.namespace);
    try std.testing.expectEqualStrings("cx/fs.File.open", q1.canonical_fqn);
    try std.testing.expectEqualStrings("cx/fs", q1.module_stem);
    try std.testing.expectEqualStrings("File.open", q1.symbol_tail);

    var q2 = try normalizeDocQuery(allocator, "cx.test.fuzz.ChoiceCursor", null);
    defer q2.deinit(allocator);
    try std.testing.expectEqualStrings("cx/test/fuzz.ChoiceCursor", q2.canonical_fqn);

    var q3 = try normalizeDocQuery(allocator, "cx/fs.write_atomic", null);
    defer q3.deinit(allocator);
    try std.testing.expectEqualStrings("cx/fs.write_atomic", q3.canonical_fqn);
    try std.testing.expectEqualStrings("write_atomic", q3.symbol_tail);

    var q4 = try normalizeDocQuery(allocator, "core.atomic.MemoryOrder", null);
    defer q4.deinit(allocator);
    try std.testing.expectEqual(DocQueryNamespace.internal_core, q4.namespace);
    try std.testing.expectEqualStrings("core/atomic.MemoryOrder", q4.canonical_fqn);

    var q5 = try normalizeDocQuery(allocator, "./local_mod.MyType.parse", null);
    defer q5.deinit(allocator);
    try std.testing.expectEqual(DocQueryNamespace.workspace_local, q5.namespace);
    try std.testing.expectEqualStrings("local_mod.MyType.parse", q5.canonical_fqn);

    for ([_][]const u8{
        "",
        "   ",
        ".",
        "..",
        "./",
        "../core/panic",
        "..\\core\\panic",
        "/etc/passwd",
        "\\Windows\\win.ini",
        "C:/Windows/win.ini",
        "cx//fs",
        "cx/fs.",
        "cx/fs..File",
        "cx/fs\x00",
    }) |bad_query| {
        try std.testing.expect(isMalformedOrEscapingDocQuery(bad_query));
    }
    for ([_][]const u8{
        "cx/fs.write_atomic",
        "cx.fs.File.open",
        "./local_mod.MyType.parse",
        "Vec",
    }) |good_query| {
        try std.testing.expect(!isMalformedOrEscapingDocQuery(good_query));
    }

    try std.testing.expectEqualStrings("V?", splitReturnOkAndErrorTypes("(V?)!AllocError").ok_ty);
    try std.testing.expectEqualStrings("unit", splitReturnOkAndErrorTypes("()!IoError").ok_ty);
    try std.testing.expectEqualStrings("(u32, u64)", splitReturnOkAndErrorTypes("(u32, u64)!IoError").ok_ty);
    try std.testing.expectEqualStrings("(u32,)", splitReturnOkAndErrorTypes("(u32,)!IoError").ok_ty);
    try std.testing.expectEqualStrings("(&A) | (&B)", splitReturnOkAndErrorTypes("(&A) | (&B)").ok_ty);
}

test "test_jaro_winkler_similarity_ranks_close_typos_above_threshold" {
    const sim_typo = jaroWinklerSimilarity("cx/fs.write_atomic", "cx/fs.write_atomc");
    try std.testing.expect(sim_typo >= JARO_WINKLER_MIN_SCORE);
    const sim_far = jaroWinklerSimilarity("cx/fs.write_atomic", "cx/net.TcpListener");
    try std.testing.expect(sim_far < JARO_WINKLER_MIN_SCORE);
}

test "test_cycle_diamond_and_depth2_struct_from_inline_error_expansion" {
    const allocator = std.testing.allocator;
    var builder = CxdBuilder.init(allocator);
    defer builder.deinit();

    const hash_a = pkg_cxd_seam.computeSymbolPathHash("demo.ErrA");
    const hash_b = pkg_cxd_seam.computeSymbolPathHash("demo.ErrB");
    const hash_io = pkg_cxd_seam.computeSymbolPathHash("cx/io.IoError");
    const hash_kind = pkg_cxd_seam.computeSymbolPathHash("cx/io.IoErrorKind");
    try builder.addSymbol(.{
        .fqn = "cx/io.IoErrorKind",
        .parent_fqn = "cx/io",
        .signature = "pub enum IoErrorKind: u8",
        .file_path = "stdlib/cx/io.cx",
        .kind = .enum_type,
        .error_variants = &.{
            .{ .owner_enum_hash = hash_kind, .name = "NotFound", .doc_str = "Missing entry." },
        },
    });
    try builder.addSymbol(.{
        .fqn = "cx/io.IoError",
        .parent_fqn = "cx/io",
        .signature = "pub struct IoError",
        .file_path = "stdlib/cx/io.cx",
        .kind = .struct_type,
        .error_variants = &.{
            .{
                .owner_enum_hash = hash_io,
                .from_enum_hash = hash_kind,
                .name = "kind",
                .payload_ty = "IoErrorKind",
                .flags = pkg_cxd_seam.CXD_ERR_VAR_FROM_DELEGATE | pkg_cxd_seam.CXD_ERR_VAR_STRUCT_SUMMARY,
            },
        },
    });
    try builder.addSymbol(.{
        .fqn = "demo.ErrA",
        .parent_fqn = "demo",
        .signature = "pub enum ErrA",
        .file_path = "src/demo.cx",
        .kind = .enum_type,
        .error_variants = &.{
            .{ .owner_enum_hash = hash_a, .name = "BadHeader", .doc_str = "Invalid magic." },
            .{
                .owner_enum_hash = hash_a,
                .from_enum_hash = hash_b,
                .name = "Inner",
                .payload_ty = "ErrB",
                .flags = pkg_cxd_seam.CXD_ERR_VAR_FROM_DELEGATE,
            },
        },
    });
    // Deliberate `ErrB -> ErrA` cycle + depth-2 `ErrA -> ErrB -> IoError (struct) -> IoErrorKind`:
    try builder.addSymbol(.{
        .fqn = "demo.ErrB",
        .parent_fqn = "demo",
        .signature = "pub enum ErrB",
        .file_path = "src/demo.cx",
        .kind = .enum_type,
        .error_variants = &.{
            .{ .owner_enum_hash = hash_b, .name = "Timeout", .doc_str = "Deadline elapsed." },
            .{
                .owner_enum_hash = hash_b,
                .from_enum_hash = hash_io,
                .name = "Io",
                .payload_ty = "IoError",
                .flags = pkg_cxd_seam.CXD_ERR_VAR_FROM_DELEGATE,
            },
            .{
                .owner_enum_hash = hash_b,
                .from_enum_hash = hash_a,
                .name = "CycleBack",
                .payload_ty = "ErrA",
                .flags = pkg_cxd_seam.CXD_ERR_VAR_FROM_DELEGATE,
            },
        },
    });
    try builder.addSymbol(.{
        .fqn = "demo.run",
        .parent_fqn = "demo",
        .error_type_fqn = "demo.ErrA",
        .signature = "pub fn run(): unit!ErrA",
        .file_path = "src/demo.cx",
        .kind = .function,
        .entries = &.{
            .{ .kind = .returns, .name = "unit", .ty_str = "demo.ErrA" },
            .{ .kind = .error_variant, .name = "Inner.Timeout", .doc_str = "Custom caller timeout doc." },
        },
    });

    const bytes = try builder.finishAlloc(allocator, @splat(0));
    defer allocator.free(bytes);
    const view = try CxdView.parseAndValidate(bytes);
    const fn_idx = view.findSymbolIndex("demo.run") orelse return error.TestUnexpectedResult;

    var expanded = try expandInlineErrorVariants(allocator, view, fn_idx, &.{view});
    defer expanded.deinit(allocator);

    try std.testing.expectEqual(@as(usize, 4), expanded.variants.items.len);
    try std.testing.expectEqualStrings("BadHeader", expanded.variants.items[0].variant_label);
    try std.testing.expectEqualStrings("Inner.Timeout", expanded.variants.items[1].variant_label);
    try std.testing.expectEqualStrings("Custom caller timeout doc.", expanded.variants.items[1].doc_text);
    try std.testing.expectEqualStrings("Inner.Io.NotFound", expanded.variants.items[2].variant_label);
    try std.testing.expectEqualStrings("Inner.CycleBack", expanded.variants.items[3].variant_label);
}

test "test_compact_signature_spacing_param_pass_modes_and_json_diag_stdout" {
    const allocator = std.testing.allocator;
    const sample_src =
        "pub struct WatchId(\n" ++
        "    u32,\n" ++
        ")\n" ++
        "pub struct Demo {}\n" ++
        "impl Demo {\n" ++
        "    pub fn process[\n" ++
        "        K: Equatable & Hash,\n" ++
        "        P: str | [u8; 4],\n" ++
        "    ](\n" ++
        "        &mut self,\n" ++
        "        buf: &mut [u8],\n" ++
        "        out_buf: &out OutBuf,\n" ++
        "        data: &[u8],\n" ++
        "        reader: &dyn Read,\n" ++
        "        sink: own Vec[u8],\n" ++
        "        var mut_sink: own String,\n" ++
        "        raw_ptr: *u8,\n" ++
        "        ctx_ptr: *mut opaque,\n" ++
        "        particles: @soa [Particle],\n" ++
        "        /,\n" ++
        "        *,\n" ++
        "        offset: i32 = -1,\n" ++
        "        durability: DurabilityMode = .CrashSafe,\n" ++
        "    ): (u32, u64)!IoError {\n" ++
        "        return .Ok((0_u32, 0_u64));\n" ++
        "    }\n" ++
        "}\n";

    var builder = CxdBuilder.init(allocator);
    defer builder.deinit();
    try indexModuleSourceIntoCxdBuilder(allocator, &builder, sample_src, "src/demo.cx", "demo", 0, false);
    const cxd_bytes = try builder.finishAlloc(allocator, @splat(0));
    defer allocator.free(cxd_bytes);
    const view = try CxdView.parseAndValidate(cxd_bytes);

    const watch_idx = view.findSymbolIndex("demo.WatchId") orelse return error.TestUnexpectedResult;
    try std.testing.expectEqualStrings("pub struct WatchId(u32)", view.symbolSignature(watch_idx));

    const proc_idx = view.findSymbolIndex("demo.Demo.process") orelse return error.TestUnexpectedResult;
    const expected_sig =
        "pub fn process[K: Equatable & Hash, P: str | [u8; 4]](" ++
        "&mut self, buf: &mut [u8], out_buf: &out OutBuf, data: &[u8], reader: &dyn Read, " ++
        "sink: own Vec[u8], var mut_sink: own String, raw_ptr: *u8, ctx_ptr: *mut opaque, " ++
        "particles: @soa [Particle], /, *, offset: i32 = -1, durability: DurabilityMode = .CrashSafe" ++
        "): (u32, u64)!IoError";
    try std.testing.expectEqualStrings(expected_sig, view.symbolSignature(proc_idx));

    const entries = view.entriesForSymbol(proc_idx);
    try std.testing.expectEqual(CxdParamPassMode.mut_borrow, entries[0].param_meta.mode);
    try std.testing.expectEqualStrings("&mut [u8]", view.entryType(entries[0]));
    try std.testing.expectEqual(CxdParamPassMode.out_param, entries[1].param_meta.mode);
    try std.testing.expectEqualStrings("&out OutBuf", view.entryType(entries[1]));
    try std.testing.expectEqual(CxdParamPassMode.borrow, entries[2].param_meta.mode);
    try std.testing.expectEqualStrings("&[u8]", view.entryType(entries[2]));
    try std.testing.expectEqual(CxdParamPassMode.borrow, entries[3].param_meta.mode);
    try std.testing.expectEqualStrings("&dyn Read", view.entryType(entries[3]));
    try std.testing.expectEqual(CxdParamPassMode.own_val, entries[4].param_meta.mode);
    try std.testing.expectEqual(CxdParamPassMode.var_own, entries[5].param_meta.mode);
    try std.testing.expectEqualStrings("*u8", view.entryType(entries[6]));
    try std.testing.expectEqualStrings("*mut opaque", view.entryType(entries[7]));
    try std.testing.expectEqualStrings("@soa [Particle]", view.entryType(entries[8]));
    try std.testing.expectEqual(CxdParamZone.kw_only, entries[9].param_meta.zone);
    try std.testing.expectEqualStrings("-1", view.entryDefault(entries[9]));
    try std.testing.expectEqualStrings(".CrashSafe", view.entryDefault(entries[10]));
    try std.testing.expectEqualStrings("(u32, u64)", view.entryName(entries[11]));

    // Verify `--format=json` emits pure JSON batch envelope on `stdout` (`0` bytes on `stderr`):
    var stdout_buf: [2048]u8 = undefined;
    var stderr_buf: [2048]u8 = undefined;
    var stdout_fixed = std.Io.Writer.fixed(&stdout_buf);
    var stderr_fixed = std.Io.Writer.fixed(&stderr_buf);
    const rc_json = try runDocCommand(
        allocator,
        std.testing.io,
        null,
        &.{ "--format=json", "../escape/secret" },
        "0.1.0-test",
        StyleConfig.MONOCHROME,
        StyleConfig.MONOCHROME,
        &stdout_fixed,
        &stderr_fixed,
    );
    try std.testing.expectEqual(@as(u8, 1), rc_json);
    try std.testing.expectEqual(@as(usize, 0), stderr_fixed.buffered().len);
    var parsed_err = try std.json.parseFromSlice(std.json.Value, allocator, stdout_fixed.buffered(), .{});
    defer parsed_err.deinit();
    try std.testing.expectEqualStrings("doc", parsed_err.value.object.get("cmd").?.string);

    // Verify invalid `--format` (`E0022`) stays on `stderr` (`0` bytes on `stdout`):
    var out2_fixed = std.Io.Writer.fixed(&stdout_buf);
    var err2_fixed = std.Io.Writer.fixed(&stderr_buf);
    const rc_bad_fmt = try runDocCommand(
        allocator,
        std.testing.io,
        null,
        &.{"--format=bogus"},
        "0.1.0-test",
        StyleConfig.MONOCHROME,
        StyleConfig.MONOCHROME,
        &out2_fixed,
        &err2_fixed,
    );
    try std.testing.expectEqual(@as(u8, 1), rc_bad_fmt);
    try std.testing.expectEqual(@as(usize, 0), out2_fixed.buffered().len);
    try std.testing.expect(std.mem.indexOf(u8, err2_fixed.buffered(), "E0022") != null);
}

test "test_derive_from_struct_variants_use_cst_pkg_prefix_md_parity_and_cli_conflicts" {
    const allocator = std.testing.allocator;

    // [1] `--pkg json json_tape.Tape` prefixing & `> 12` segment query rejection:
    var pkg_q = try normalizeDocQuery(allocator, "json_tape.Tape", "json");
    defer pkg_q.deinit(allocator);
    try std.testing.expectEqualStrings("json/json_tape.Tape", pkg_q.canonical_fqn);
    try std.testing.expect(isMalformedOrEscapingDocQuery("a.b.c.d.e.f.g.h.i.j.k.l.m"));
    try std.testing.expect(!isMalformedOrEscapingDocQuery("a.b.c.d.e.f.g.h.i.j.k.Type"));

    // [2] `@derive(From)`, struct-style `{ … }` variants, `DR-30`/`DR-33` `use`, `impl @soa alias.Target`, & `!` shadowing:
    const sub_src =
        "pub enum SubErr {\n" ++
        "    /| Inner sub-operation timed out.\n" ++
        "    Timeout,\n" ++
        "    /| Malformed token span.\n" ++
        "    Syntax {\n" ++
        "        line: u32,\n" ++
        "        col: u32,\n" ++
        "    },\n" ++
        "}\n";
    const main_src =
        "pub(pkg) use ../../common/sub_err & .{SubErr, SubErr.{Timeout}};\n" ++
        "@derive(Debug, From)\n" ++
        "pub enum AppErr {\n" ++
        "    /| Outer request timed out.\n" ++
        "    Timeout,\n" ++
        "    /| Wrapped sub-error.\n" ++
        "    Sub(SubErr),\n" ++
        "}\n" ++
        "pub struct Target {}\n" ++
        "impl @soa alias.Target {\n" ++
        "    /| Executes query.\n" ++
        "    /|\n" ++
        "    /| ! Timeout: Custom outer timeout override.\n" ++
        "    pub fn exec(&self): u32!AppErr => .Ok(1_u32);\n" ++
        "}\n";

    var builder = CxdBuilder.init(allocator);
    defer builder.deinit();
    try indexModuleSourceIntoCxdBuilder(allocator, &builder, sub_src, "src/common/sub_err.cx", "common/sub_err", 0, true);
    try indexModuleSourceIntoCxdBuilder(allocator, &builder, main_src, "src/a/b/handler.cx", "a/b/handler", 1, true);
    const cxd_bytes = try builder.finishAlloc(allocator, @splat(0));
    defer allocator.free(cxd_bytes);
    const view = try CxdView.parseAndValidate(cxd_bytes);

    try std.testing.expect(view.findSymbolIndex("a/b/handler.soa.exec") == null);
    try std.testing.expect(view.findSymbolIndex("a/b/handler.alias.exec") == null);
    const exec_idx = view.findSymbolIndex("a/b/handler.Target.exec") orelse return error.TestUnexpectedResult;

    var expanded = try expandInlineErrorVariants(allocator, view, exec_idx, &.{view});
    defer expanded.deinit(allocator);
    try std.testing.expectEqual(@as(usize, 3), expanded.variants.items.len);
    try std.testing.expectEqualStrings("Timeout", expanded.variants.items[0].variant_label);
    try std.testing.expectEqualStrings("Custom outer timeout override.", expanded.variants.items[0].doc_text);
    try std.testing.expectEqualStrings("Sub.Timeout", expanded.variants.items[1].variant_label);
    try std.testing.expectEqualStrings("Inner sub-operation timed out.", expanded.variants.items[1].doc_text);
    try std.testing.expectEqualStrings("Sub.Syntax", expanded.variants.items[2].variant_label);
    try std.testing.expectEqualStrings("{ line: u32, col: u32 }", expanded.variants.items[2].payload_ty);

    // [3] `--format=md` & `pretty` contract parity (`alloc` + `fs` + `borrows: param #0`):
    var md_alloc = std.Io.Writer.Allocating.init(allocator);
    defer md_alloc.deinit();
    const fake_sum = FnRegionSummary{
        .ret_provenance_mask = 0b0000_0101,
        .inferred_effects_bits = (EffectCapabilityMask{ .fs = true, .alloc = true }).asBits(),
    };
    try renderSymbolMarkdown(allocator, &md_alloc.writer, view, exec_idx, &.{view}, fake_sum);
    try std.testing.expect(std.mem.indexOf(u8, md_alloc.written(), "`Sub.Syntax { line: u32, col: u32 }`") != null);
    try std.testing.expect(std.mem.indexOf(u8, md_alloc.written(), "`caps: [fs, alloc]`") != null);
    try std.testing.expect(std.mem.indexOf(u8, md_alloc.written(), "`borrows: param #0, #2`") != null);

    // [4] CLI flag conflict & empty-value `E0001` validation:
    for ([_][]const []const u8{
        &.{ "--llm-guide", "cx/fs" },
        &.{ "--llm-guide", "--search", "fs" },
        &.{ "--llm-guide", "--signatures" },
        &.{ "--llm-guide", "--pkg", "demo" },
        &.{ "--search", "fs", "cx/io" },
        &.{ "--search", "   " },
        &.{"--search="},
        &.{ "--out", "" },
        &.{ "--pkg", "  " },
        &.{ "--signatures", "" },
        &.{"--signatures="},
    }) |bad_cli| {
        var out_buf: [2048]u8 = undefined;
        var err_buf: [2048]u8 = undefined;
        var out_w = std.Io.Writer.fixed(&out_buf);
        var err_w = std.Io.Writer.fixed(&err_buf);
        const rc = try runDocCommand(
            allocator,
            std.testing.io,
            null,
            bad_cli,
            "0.1.0-test",
            StyleConfig.MONOCHROME,
            StyleConfig.MONOCHROME,
            &out_w,
            &err_w,
        );
        try std.testing.expectEqual(@as(u8, 1), rc);
        try std.testing.expect(std.mem.indexOf(u8, err_w.buffered(), "E0001") != null);
    }
}

test "test_sw047_inline_mod_sw029_cfg_type_alias_and_sw031_compile_assert_cxd" {
    const allocator = std.testing.allocator;
    const mod_src =
        "/# Encoding & Platform Width Primitives\n" ++
        "\n" ++
        "/| Platform C `long` integer width.\n" ++
        "pub type c_long = if @cfg(target.os == \"windows\") => i32 else i64;\n" ++
        "\n" ++
        "@compile_assert(@size_of[u32]() == 4_usize, \"u32 must be 4 bytes\");\n" ++
        "\n" ++
        "/| Shared codec error.\n" ++
        "pub enum CodecErr {\n" ++
        "    /| Malformed input byte.\n" ++
        "    BadByte,\n" ++
        "}\n" ++
        "\n" ++
        "/| Hexadecimal encoding and decoding namespace.\n" ++
        "pub mod Hex {\n" ++
        "    /| Local hex odd-length error.\n" ++
        "    pub enum HexOddErr {\n" ++
        "        /| Odd nibble count.\n" ++
        "        OddLen,\n" ++
        "    }\n" ++
        "\n" ++
        "    /| Decodes `input` using top-level `CodecErr`.\n" ++
        "    pub fn decode(input: str): u32!CodecErr => .Ok(0_u32);\n" ++
        "\n" ++
        "    /| Decodes `input` using module-local `HexOddErr`.\n" ++
        "    pub fn decode_odd(input: str): u32!HexOddErr => .Ok(0_u32);\n" ++
        "\n" ++
        "    /| Nested SIMD nibble helpers.\n" ++
        "    pub mod SIMD_OPS {\n" ++
        "        /| Computes encoded byte length.\n" ++
        "        pub fn encoded_len(byte_len: usize): usize => byte_len * 2_usize;\n" ++
        "    }\n" ++
        "}\n" ++
        "\n" ++
        "mod detail {\n" ++
        "    pub(super) fn helper(): u32 => 1_u32;\n" ++
        "}\n";

    var pub_builder = CxdBuilder.init(allocator);
    defer pub_builder.deinit();
    try indexModuleSourceIntoCxdBuilder(allocator, &pub_builder, mod_src, "stdlib/cx/encoding.cx", "cx/encoding", 0, false);
    const pub_bytes = try pub_builder.finishAlloc(allocator, @splat(0));
    defer allocator.free(pub_bytes);
    const pub_view = try CxdView.parseAndValidate(pub_bytes);

    // [1] `SW-029` `type T = if @cfg(…) => A else B;` renders full conditional signature:
    const clong_idx = pub_view.findSymbolIndex("cx/encoding.c_long") orelse return error.TestUnexpectedResult;
    try std.testing.expectEqualStrings(
        "pub type c_long = if @cfg(target.os == \"windows\") => i32 else i64",
        pub_view.symbolSignature(clong_idx),
    );

    // [2] `SW-047` `pub mod Hex`, nested `SIMD_OPS`, and child items resolve in $O(1)$, while private `detail` is omitted:
    const hex_idx = pub_view.findSymbolIndex("cx/encoding.Hex") orelse return error.TestUnexpectedResult;
    try std.testing.expectEqual(CxdSymbolKind.module, pub_view.symbols[hex_idx].kind);
    try std.testing.expectEqualStrings("pub mod Hex", pub_view.symbolSignature(hex_idx));
    try std.testing.expect(pub_view.findSymbolIndex("cx/encoding.detail") == null);

    const simd_len_idx = pub_view.findSymbolIndex("cx/encoding.Hex.SIMD_OPS.encoded_len") orelse return error.TestUnexpectedResult;
    try std.testing.expectEqualStrings(
        "pub fn encoded_len(byte_len: usize): usize",
        pub_view.symbolSignature(simd_len_idx),
    );

    // [3] Both outer-file `CodecErr` and `mod`-local `HexOddErr` expand inline `T!E` variants cleanly:
    const dec_idx = pub_view.findSymbolIndex("cx/encoding.Hex.decode") orelse return error.TestUnexpectedResult;
    var dec_err = try expandInlineErrorVariants(allocator, pub_view, dec_idx, &.{pub_view});
    defer dec_err.deinit(allocator);
    try std.testing.expectEqual(@as(usize, 1), dec_err.variants.items.len);
    try std.testing.expectEqualStrings("BadByte", dec_err.variants.items[0].variant_label);

    const odd_idx = pub_view.findSymbolIndex("cx/encoding.Hex.decode_odd") orelse return error.TestUnexpectedResult;
    var odd_err = try expandInlineErrorVariants(allocator, pub_view, odd_idx, &.{pub_view});
    defer odd_err.deinit(allocator);
    try std.testing.expectEqual(@as(usize, 1), odd_err.variants.items.len);
    try std.testing.expectEqualStrings("OddLen", odd_err.variants.items[0].variant_label);

    // [4] `classifyStdCoreTargetDiskPath` mounts `core/` & `stdlib/cx/` as `.std_core`:
    const core_cls = classifyStdCoreTargetDiskPath("core/mem.cx", "", true);
    try std.testing.expect(core_cls.is_std_core_pkg and core_cls.is_core_kernel);
    const std_cls = classifyStdCoreTargetDiskPath("stdlib/cx/path.cx", "", false);
    try std.testing.expect(std_cls.is_std_core_pkg and !std_cls.is_core_kernel);
    const user_cls = classifyStdCoreTargetDiskPath("src/app.cx", "", true);
    try std.testing.expect(!user_cls.is_std_core_pkg and !user_cls.is_core_kernel);
}

test "test_phase114h_equals_return_doc_and_compact_kw_arg_default_formatting" {
    const allocator = std.testing.allocator;
    const sample_src =
        "pub struct Opts {}\n" ++
        "impl Opts {\n" ++
        "    pub fn make(timeout: u32 = 30, *, retries: u32 = 3): Opts => Opts {};\n" ++
        "}\n" ++
        "/| Runs a request with `opts`.\n" ++
        "/|\n" ++
        "/| : opts: Request options.\n" ++
        "/| = Response status code\n" ++
        "/|   across retries.\n" ++
        "pub fn run(opts: Opts = Opts.make(timeout = 10, retries =)): u32 => 200_u32;\n" ++
        "\n" ++
        "/| Legacy `@returns` extraction fallback.\n" ++
        "/|\n" ++
        "/| @returns Fallback status.\n" ++
        "pub fn run_legacy(): u32 => 200_u32;\n";

    var builder = CxdBuilder.init(allocator);
    defer builder.deinit();
    try indexModuleSourceIntoCxdBuilder(allocator, &builder, sample_src, "src/req.cx", "req", 0, false);
    const cxd_bytes = try builder.finishAlloc(allocator, @splat(0));
    defer allocator.free(cxd_bytes);
    const view = try CxdView.parseAndValidate(cxd_bytes);

    const run_idx = view.findSymbolIndex("req.run") orelse return error.TestUnexpectedResult;
    try std.testing.expectEqualStrings(
        "pub fn run(opts: Opts = Opts.make(timeout=10, retries=)): u32",
        view.symbolSignature(run_idx),
    );
    const run_entries = view.entriesForSymbol(run_idx);
    try std.testing.expectEqualStrings("Opts.make(timeout=10, retries=)", view.entryDefault(run_entries[0]));
    try std.testing.expectEqual(CxdDocEntryKind.returns, run_entries[1].kind);
    try std.testing.expectEqualStrings("Response status code across retries.", view.entryDoc(run_entries[1]));

    const leg_idx = view.findSymbolIndex("req.run_legacy") orelse return error.TestUnexpectedResult;
    const leg_entries = view.entriesForSymbol(leg_idx);
    try std.testing.expectEqual(CxdDocEntryKind.returns, leg_entries[0].kind);
    try std.testing.expectEqualStrings("Fallback status.", view.entryDoc(leg_entries[0]));
}

test "test_doc_engine_wrapped_signature_quotes_braces_and_zone_barriers" {
    const allocator = std.testing.allocator;
    const sample_src =
        "pub struct Opts {\n" ++
        "    pub a: u32 = 1,\n" ++
        "    pub b: u32 = 2,\n" ++
        "}\n" ++
        "/| Formats `items` with quoted delimiter, paren, and struct-literal defaults.\n" ++
        "pub fn format_items(\n" ++
        "    items: &[str],\n" ++
        "    /, *,\n" ++
        "    sep: str = \",\",\n" ++
        "    close_tok: str = \")\",\n" ++
        "    raw_fence: str = r#\"(\" ) ,\"#,\n" ++
        "    quote_ch: char = ')',\n" ++
        "    opts: Opts = Opts { a: 1, b: 2 },\n" ++
        "): (u32, u64)!IoError => .Ok((0_u32, 0_u64));\n";

    var builder = CxdBuilder.init(allocator);
    defer builder.deinit();
    try indexModuleSourceIntoCxdBuilder(allocator, &builder, sample_src, "src/fmt_demo.cx", "fmt_demo", 0, false);
    const cxd_bytes = try builder.finishAlloc(allocator, @splat(0));
    defer allocator.free(cxd_bytes);
    const view = try CxdView.parseAndValidate(cxd_bytes);

    const fn_idx = view.findSymbolIndex("fmt_demo.format_items") orelse return error.TestUnexpectedResult;
    const compact_sig = view.symbolSignature(fn_idx);
    try std.testing.expect(compact_sig.len > 85);

    var wrapped: std.ArrayListUnmanaged([]u8) = .empty;
    defer {
        for (wrapped.items) |line_str| allocator.free(line_str);
        wrapped.deinit(allocator);
    }
    try appendWrappedSignatureLines(allocator, compact_sig, 85, &wrapped);

    try std.testing.expectEqual(@as(usize, 9), wrapped.items.len);
    try std.testing.expectEqualStrings("pub fn format_items(", wrapped.items[0]);
    try std.testing.expectEqualStrings("    items: &[str],", wrapped.items[1]);
    try std.testing.expectEqualStrings("    /, *,", wrapped.items[2]);
    try std.testing.expectEqualStrings("    sep: str = \",\",", wrapped.items[3]);
    try std.testing.expectEqualStrings("    close_tok: str = \")\",", wrapped.items[4]);
    try std.testing.expectEqualStrings("    raw_fence: str = r#\"(\" ) ,\"#,", wrapped.items[5]);
    try std.testing.expectEqualStrings("    quote_ch: char = ')',", wrapped.items[6]);
    try std.testing.expectEqualStrings("    opts: Opts = Opts { a: 1, b: 2 },", wrapped.items[7]);
    try std.testing.expectEqualStrings("): (u32, u64)!IoError", wrapped.items[8]);

    // Verify `\"` escapes, bare `#*"…"#*` raw literals, and `'\\''` char escapes:
    var raw_wrapped: std.ArrayListUnmanaged([]u8) = .empty;
    defer {
        for (raw_wrapped.items) |line_str| allocator.free(line_str);
        raw_wrapped.deinit(allocator);
    }
    try appendWrappedSignatureLines(
        allocator,
        "pub(pkg) fn scan(src: str, /, *, esc: str = \"\\\"),\", bare_raw: str = #\"(),\"#, ch: char = '\\''): bool",
        85,
        &raw_wrapped,
    );
    try std.testing.expectEqual(@as(usize, 7), raw_wrapped.items.len);
    try std.testing.expectEqualStrings("pub(pkg) fn scan(", raw_wrapped.items[0]);
    try std.testing.expectEqualStrings("    src: str,", raw_wrapped.items[1]);
    try std.testing.expectEqualStrings("    /, *,", raw_wrapped.items[2]);
    try std.testing.expectEqualStrings("    esc: str = \"\\\"),\",", raw_wrapped.items[3]);
    try std.testing.expectEqualStrings("    bare_raw: str = #\"(),\"#,", raw_wrapped.items[4]);
    try std.testing.expectEqualStrings("    ch: char = '\\'',", raw_wrapped.items[5]);
    try std.testing.expectEqualStrings("): bool", raw_wrapped.items[6]);
}
