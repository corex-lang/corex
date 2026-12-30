//! Diagnostic Rule Contracts & Canonical `.cx` Rewrite Cards (`--explain`)
//!
//! Implements `< 2 ms` zero-daemon `--explain=<code_or_slug>` card lookup and rendering (`ADR-28A`,
//! `DR-28` Section 2.1) across all 251 CoreX `DiagnosticCode` entries (`E0001`–`W0501`), supporting
//! both monochrome/ANSI rounded Unicode terminal cards and machine-readable JSON objects.
//!
//! Every entry in `EXPLAIN_CARDS` is verified 1-to-1 at `comptime` against `DIAGNOSTIC_CATALOG` for
//! index bijection, `<= 250` calibrated BPE token footprint, and zero banned typography or emojis.

const std = @import("std");
const style = @import("../cli/style.zig");
const diag = @import("diagnostic.zig");
const json_renderer = @import("json_renderer.zig");

const Glyphs = style.Glyphs;
const StyleConfig = style.StyleConfig;
const CliDiagFormat = diag.CliDiagFormat;
const DiagnosticCode = diag.DiagnosticCode;
const DiagnosticSink = diag.DiagnosticSink;

// ---------------------------------------- TYPES ----------------------------------------

/// Static specification of a `--explain` contract and bad-vs.-canonical `.cx` exemplar pair.
pub const ExplainCardSpec = struct {
    /// Target `DiagnosticCode` verified 1-to-1 at `comptime` against its `EXPLAIN_CARDS` index.
    code: DiagnosticCode,
    /// Optional concise headline override (`null` falls back to `DiagnosticDescriptor.title`).
    custom_title: ?[]const u8 = null,
    /// Optional concise parenthetical note on `✗ Violating .cx (…)` (`null` omits parenthetical).
    bad_note: ?[]const u8 = null,
    /// Optional concise parenthetical note on `✓ Canonical .cx Rewrite (…)` (`null` omits parenthetical).
    good_note: ?[]const u8 = null,
    /// Optional detailed rule contract (`null` falls back to `DiagnosticDescriptor.explanation`).
    custom_contract: ?[]const u8 = null,
    /// Minimal violating `.cx` (or manifest/CLI) snippet illustrating the error or warning.
    bad_cx: []const u8,
    /// Minimal canonical CoreX v1.0 rewrite satisfying the compiler, SAST, and linter.
    good_cx: []const u8,
};

/// Resolved zero-allocation view over a `DiagnosticCode`'s `--explain` card metadata.
pub const ExplainCardView = struct {
    /// Canonical `DiagnosticCode` enum handle.
    code: DiagnosticCode,
    /// Card headline string.
    title: []const u8,
    /// Rule contract and MVS/SAST invariant explanation.
    contract: []const u8,
    /// Optional parenthetical note describing why `bad_cx` fails.
    bad_note: ?[]const u8,
    /// Optional parenthetical note describing why `good_cx` is canonical.
    good_note: ?[]const u8,
    /// Minimal violating `.cx` exemplar.
    bad_cx: []const u8,
    /// Minimal canonical `.cx` rewrite.
    good_cx: []const u8,
};

// --------------------------------------- CONSTS ----------------------------------------

/// Target word-wrap column width for contract prose lines inside TTY `--explain` cards.
pub const MAX_CARD_PROSE_COLS: usize = 83;

/// Maximum calibrated BPE token budget permitted for any single `--explain` card (`ADR-28A`).
pub const MAX_EXPLAIN_CARD_BPE_TOKENS: usize = 250;

/// Minimum Jaro–Winkler similarity threshold (`0.78`) used for `E0019` `--explain` typo hints.
pub const EXPLAIN_SUGGESTION_MIN_SCORE: f64 = 0.78;

/// Complete 1-to-1 catalog of `--explain` cards indexed by `@backingInt(DiagnosticCode)`.
pub const EXPLAIN_CARDS = [diag.DIAGNOSTIC_CATALOG.len]ExplainCardSpec{
    // E00xx; CLI, Workspace, Manifest & VFS (indices 0..24):
    .{
        .code = .e0001_unknown_cli_flag,
        .bad_cx = "// CLI: corex check --unknown-flag src/main.cx",
        .good_cx = "// CLI: corex check --format=ndjson --deny-warnings src/main.cx",
    },
    .{
        .code = .e0002_unknown_cli_subcommand,
        .bad_cx = "// CLI: corex compile src/main.cx",
        .good_cx = "// CLI: corex build src/main.cx",
    },
    .{
        .code = .e0003_missing_cli_argument,
        .bad_cx = "// CLI: corex check --max-errors",
        .good_cx = "// CLI: corex check --max-errors=20",
    },
    .{
        .code = .e0004_source_file_io_error,
        .bad_cx = "// CLI: corex check src/missing_file.cx",
        .good_cx = "// CLI: corex check src/main.cx",
    },
    .{
        .code = .e0005_source_file_size_exceeded,
        .bad_cx = "// Embedding a > 64 MiB generated table as `.cx` source literals.",
        .good_cx = "const MODEL_WEIGHTS: &[u8] = @embed_bytes(\"assets/weights.bin\");",
    },
    .{
        .code = .e0006_invalid_target_triple,
        .bad_cx = "// CLI: corex build --target=arm99-invalid-os",
        .good_cx = "// CLI: corex build --target=x86_64-linux-musl",
    },
    .{
        .code = .e0007_codegen_backend_failure,
        .bad_cx = "@link(section=\"invalid\\x00sec\")\npub fn entry() {}",
        .good_cx = "pub fn entry() {}",
    },
    .{
        .code = .e0008_linker_invocation_failed,
        .bad_cx = "@link(lib=\"nonexistent_native_lib_xyz\")\nextern \"C\" { fn ext_call(); }",
        .good_cx = "extern \"C\" { fn puts(msg: *u8): i32; }",
    },
    .{
        .code = .e0009_c_header_translation_failed,
        .bad_cx = "const C_API = @c_import(\"missing_header.h\");",
        .good_cx = "const C_API = @c_import(\"include/zlib.h\");",
    },
    .{
        .code = .e0010_unsatisfiable_dependency_graph,
        .bad_cx = "// corex.toml: http = \">=2.0.0, <1.0.0\"",
        .good_cx = "// corex.toml: http = \"^1.2.0\"",
    },
    .{
        .code = .e0011_native_links_collision,
        .bad_cx = "// Two workspace packages both declare `links = \"sqlite3\"` in `corex.toml`.",
        .good_cx = "// Deduplicate native `links = \"sqlite3\"` into one dedicated `-sys` package.",
    },
    .{
        .code = .e0012_cross_major_cxi_type_mismatch,
        .bad_cx = "use http_v1.Request;\nuse http_v2.send;\npub fn relay(req: Request, /) { send(req); }",
        .good_cx = "use http_v2.{Request, send};\npub fn relay(req: Request, /) { send(req); }",
    },
    .{
        .code = .e0013_invalid_manifest_or_pkg_name,
        .bad_cx = "// corex.toml:\n// [package]\n// name = \"My_Invalid_Pkg\"",
        .good_cx = "// corex.toml:\n// [package]\n// name = \"my-valid-pkg\"\n// version = \"0.1.0\"",
    },
    .{
        .code = .e0014_lockfile_drift_or_corrupt,
        .bad_cx = "// Edited `[dependencies]` in `corex.toml` and ran `corex build --locked` without syncing `corex.lock`.",
        .good_cx = "// Run `corex lock` locally to refresh `corex.lock`, then verify with `corex build --locked`.",
    },
    .{
        .code = .e0015_cache_integrity_mismatch,
        .bad_cx = "// Corrupted `.cxtree` or blob digest under `~/.corex/cache`.",
        .good_cx = "// Re-fetch verified artifacts via `corex fetch --verify`.",
    },
    .{
        .code = .e0016_offline_or_fetch_failed,
        .bad_cx = "// Running `corex build --offline` before dependencies are populated in cache.",
        .good_cx = "// Pre-warm cache online with `corex fetch`, then run `corex build --offline`.",
    },
    .{
        .code = .e0017_stray_tool_config_dotfile,
        .bad_cx = "// Standalone `.corexfmt.toml` or `.corex-lint.toml` file in workspace root.",
        .good_cx = "// Consolidate all `[lint]` and `[lsp]` settings inside `corex.toml`.",
    },
    .{
        .code = .e0018_forbidden_tool_config_key,
        .bad_cx = "// corex.toml:\n// [fmt]\n// indent_width = 2",
        .good_cx = "// corex.toml:\n// [lint]\n// disable = [\"W0501\"]",
    },
    .{
        .code = .e0019_invalid_lint_rule_or_glob,
        .bad_cx = "// CLI: corex check --explain=W9999",
        .good_cx = "// CLI: corex check --explain=W0405",
    },
    .{
        .code = .e0020_tool_setting_out_of_range,
        .bad_cx = "// corex.toml:\n// [lint.settings]\n// max-line-length = 12",
        .good_cx = "// corex.toml:\n// [lint.settings]\n// max-line-length = 120",
    },
    .{
        .code = .e0021_unknown_doc_symbol,
        .bad_cx = "// CLI: corex doc cx/fs.write_atomik",
        .good_cx = "// CLI: corex doc cx/fs.write_atomic",
    },
    .{
        .code = .e0022_invalid_cli_output_format,
        .bad_cx = "// CLI: corex check --format=xml",
        .good_cx = "// CLI: corex check --format=ndjson",
    },
    .{
        .code = .e0023_invalid_or_missing_module_file,
        .bad_cx = "// Retired `src/net/mod.cx` or `src/net/index.cx` barrel file.",
        .good_cx = "// Name the module file `src/net.cx` (with optional `src/net/*.cx` submodules).",
    },
    .{
        .code = .e0024_module_root_escape_or_reexport_cycle,
        .bad_cx = "use ../../outside_pkg.Helper;",
        .good_cx = "use ./sibling.Helper;",
    },
    .{
        .code = .e0025_private_or_jailed_module_import,
        .bad_cx = "use external_pkg/internal/secret_codec.encode;",
        .good_cx = "use external_pkg/codec.encode;",
    },

    // E01xx; Lexical Scanning, UTF-8 & Literal Rules (indices 25..35):
    .{
        .code = .e0101_invalid_utf8_sequence,
        .bad_cx = "// Source file saved with raw Latin-1 / invalid UTF-8 bytes.",
        .good_cx = "pub const GREETING: str = \"UTF-8 source file\";",
    },
    .{
        .code = .e0102_unterminated_string_literal,
        .bad_cx = "pub const LABEL: str = \"unterminated;",
        .good_cx = "pub const LABEL: str = \"terminated\";",
    },
    .{
        .code = .e0103_invalid_numeric_literal,
        .bad_cx = "pub const MASK: u32 = 0x_DEAD__BEEF;",
        .good_cx = "pub const MASK: u32 = 0xDEAD_BEEF_u32;",
    },
    .{
        .code = .e0104_token_limit_exceeded,
        .bad_cx = "// Single `.cx` file exceeding `4,194,304` lexical tokens.",
        .good_cx = "// Split generated data across `@embed_bytes` binary assets or smaller modules.",
    },
    .{
        .code = .e0112_retired_path_separator,
        .bad_cx = "use cx::col::Vec;",
        .good_cx = "use cx/col.Vec;",
    },
    .{
        .code = .e0113_retired_logical_and,
        .bad_cx = "pub fn is_in_range(val: u32, /): bool => val >= 10 && val <= 20;",
        .good_cx = "pub fn is_in_range(val: u32, /): bool => val >= 10 and val <= 20;",
    },
    .{
        .code = .e0114_invalid_brace_escape,
        .bad_cx = "pub fn tag(id: u32, /) { println(f\"\\{id={id}\\}\"); }",
        .good_cx = "pub fn tag(id: u32, /) { println(f\"{{id={id}}}\"); }",
    },
    .{
        .code = .e0115_multiline_string_opening,
        .bad_cx = "pub const DOC: str = \"\"\"hello\"\"\";",
        .good_cx = "pub const DOC: str = \"\n    hello\n    \";",
    },
    .{
        .code = .e0116_multiline_string_indent,
        .bad_cx = "pub const SQL: str = \"\n  SELECT 1\n    \";",
        .good_cx = "pub const SQL: str = \"\n    SELECT 1\n    \";",
    },
    .{
        .code = .e0117_non_ascii_byte_literal,
        .bad_cx = "pub const RAW: &[u8] = b\"π\";",
        .good_cx = "pub const RAW: &[u8] = b\"\\xCF\\x80\";",
    },
    .{
        .code = .e0118_block_doc_comment_forbidden,
        .bad_cx = "/// Retired doc prefix\n/* block comment */\npub fn reset() {}",
        .good_cx = "/| Resets parser state.\n// Line comment:\npub fn reset() {}",
    },

    // E02xx; Syntax Parsing, Recovery & Casing (indices 36..88):
    .{
        .code = .e0201_unexpected_token,
        .bad_cx = "pub fn add(lhs: u32, rhs: u32, /): u32 => lhs + * rhs;",
        .good_cx = "pub fn add(lhs: u32, rhs: u32, /): u32 => lhs + rhs;",
    },
    .{
        .code = .e0202_unclosed_delimiter,
        .bad_cx = "pub fn pair(val: u32, /): (u32, u32) => (val, val;",
        .good_cx = "pub fn pair(val: u32, /): (u32, u32) => (val, val);",
    },
    .{
        .code = .e0203_parse_depth_exceeded,
        .bad_cx = "// Deeply nested machine-generated expression exceeding `MAX_PARSE_DEPTH`.",
        .good_cx = "// Flatten generated chains into iterative table loops.",
    },
    .{
        .code = .e0214_invalid_condition_binding,
        .bad_cx = "pub fn unwrap_or_zero(opt: u32?, /): u32 => if opt is not .Some(val) => val else 0;",
        .good_cx = "pub fn unwrap_or_zero(opt: u32?, /): u32 => if opt is .Some(val) => val else 0;",
    },
    .{
        .code = .e0215_invalid_walrus_position,
        .bad_cx = "pub fn is_above_threshold(lhs: u32, rhs: u32, /): bool => lhs > 0 or (sum := lhs + rhs) > 5;",
        .good_cx = "pub fn is_above_threshold(lhs: u32, rhs: u32, /): bool => lhs > 0 and (sum := lhs + rhs) > sum - lhs;",
    },
    .{
        .code = .e0216_retired_if_while_let,
        .bad_cx = "pub fn read_opt(opt: u32?, /): u32 { if let .Some(val) = opt { return val; } return 0; }",
        .good_cx = "pub fn read_opt(opt: u32?, /): u32 => if opt is .Some(val) => val else 0;",
    },
    .{
        .code = .e0218_direct_core_import_forbidden,
        .bad_cx = "use core/mem.size_of;",
        .good_cx = "pub const WORD_BYTES: usize = @size_of[usize]();",
    },
    .{
        .code = .e0219_retired_logical_or,
        .bad_cx = "pub fn is_edge(ch: u8, /): bool => ch == b' ' || ch == b'\\n';",
        .good_cx = "pub fn is_edge(ch: u8, /): bool => ch == b' ' or ch == b'\\n';",
    },
    .{
        .code = .e0220_retired_bang_prefix,
        .bad_cx = "pub fn is_non_empty(items: &[u8], /): bool => !items.is_empty();",
        .good_cx = "pub fn is_non_empty(items: &[u8], /): bool => not items.is_empty();",
    },
    .{
        .code = .e0221_retired_mutability_or_param_mode,
        .bad_cx = "pub fn bump(): u32 { let mut count = 0_u32; count += 1; return count; }",
        .good_cx = "pub fn bump(): u32 { var count = 0_u32; count += 1; return count; }",
    },
    .{
        .code = .e0222_chained_result_type,
        .bad_cx = "pub type NestedRes = u32!IoError!ParseError;",
        .good_cx = "pub type NestedRes = (u32!IoError)!ParseError;",
    },
    .{
        .code = .e0223_retired_attribute_colon,
        .bad_cx = "@repr(C, align: 16)\npub struct AlignedBlock { pub word: u64 }",
        .good_cx = "@repr(C, align=16)\npub struct AlignedBlock { pub word: u64 }",
    },
    .{
        .code = .e0224_retired_semicolon_member_sep,
        .bad_cx = "pub struct Pair { pub left: u32; pub right: u32; }",
        .good_cx = "pub struct Pair { pub left: u32, pub right: u32 }",
    },
    .{
        .code = .e0225_retired_noalloc_attribute,
        .bad_cx = "@noalloc\npub fn add_one(val: u32, /): u32 => val + 1;",
        .good_cx = "@no_alloc\npub fn add_one(val: u32, /): u32 => val + 1;",
    },
    .{
        .code = .e0226_retired_const_raw_ptr,
        .bad_cx = "pub unsafe fn read_byte(ptr: *const u8, /): u8 => ptr.*;",
        .good_cx = "/| Reads one byte from `ptr`.\n/|\n" ++
            "/| unsafe: `ptr` must be valid for a 1-byte read.\n" ++
            "pub unsafe fn read_byte(ptr: *u8, /): u8 => ptr.*;",
    },
    .{
        .code = .e0227_retired_prefix_deref,
        .bad_cx = "pub fn load_val(slot: &u32, /): u32 => *slot;",
        .good_cx = "pub fn load_val(slot: &u32, /): u32 => slot.*;",
    },
    .{
        .code = .e0228_invalid_param_zone_separator,
        .bad_cx = "pub fn can_open_file(/, path: str, *, /): bool => not path.is_empty();",
        .good_cx = "pub fn can_open_file(path: str, /, *, readonly: bool = true): bool => readonly and not path.is_empty();",
    },
    .{
        .code = .e0229_misplaced_module_doc_comment,
        .bad_cx = "pub const VERSION: u32 = 1;\n/# Misplaced module header.",
        .good_cx = "/# Module Header Placed First\npub const VERSION: u32 = 1;",
    },
    .{
        .code = .e0230_unattached_doc_comment,
        .bad_cx = "/| Orphaned doc comment.\n\n// Separator comment:\npub fn run() {}",
        .good_cx = "/| Attached item docstring.\npub fn run() {}",
    },
    .{
        .code = .e0231_visibility_on_impl_block,
        .bad_cx = "pub impl Counter { pub fn reset(&mut self) { self.val = 0; } }",
        .good_cx = "impl Counter { pub fn reset(&mut self) { self.val = 0; } }",
    },
    .{
        .code = .e0232_inline_method_in_type_decl,
        .bad_cx = "pub struct Counter { val: u32, pub fn len(&self): u32 => self.val; }",
        .good_cx = "pub struct Counter { val: u32 }\nimpl Counter { pub fn len(&self): u32 => self.val; }",
    },
    .{
        .code = .e0233_invalid_elif_keyword,
        .bad_cx = "pub fn sign(val: i32, /): i32 { if val > 0 { return 1; } elif val < 0 { return -1; } return 0; }",
        .good_cx = "pub fn sign(val: i32, /): i32 { if val > 0 { return 1; } else if val < 0 { return -1; } return 0; }",
    },
    .{
        .code = .e0234_non_binding_wildcard_let_var,
        .bad_cx = "pub fn ignore(val: u32, /) { let _ = val + 1; }",
        .good_cx = "pub fn ignore(val: u32, /) { _ = val + 1; }",
    },
    .{
        .code = .e0235_all_wildcard_destructuring_assign,
        .bad_cx = "pub fn drop_pair(pair: (u32, u32), /) { (_, _) = pair; }",
        .good_cx = "pub fn drop_pair(pair: (u32, u32), /) { _ = pair; }",
    },
    .{
        .code = .e0236_missing_colon_before_type,
        .bad_cx = "pub struct Header { pub magic u32 }",
        .good_cx = "pub struct Header { pub magic: u32 }",
    },
    .{
        .code = .e0237_inline_if_missing_else,
        .bad_cx = "pub fn maybe_inc(flag: bool, val: u32, /): u32 => if flag => val + 1;",
        .good_cx = "pub fn maybe_inc(flag: bool, val: u32, /): u32 => if flag => val + 1 else val;",
    },
    .{
        .code = .e0238_mixed_if_arrow_and_block,
        .bad_cx = "pub fn clamp_pos(val: i32, /): i32 => if val > 0 => val else { 0 };",
        .good_cx = "pub fn clamp_pos(val: i32, /): i32 => if val > 0 => val else 0;",
    },
    .{
        .code = .e0239_retired_layout_or_link_attribute,
        .bad_cx = "@[packed]\npub struct RawHdr { pub tag: u8, pub len: u16 }",
        .good_cx = "@repr(C, packed=true)\npub struct RawHdr { pub tag: u8, pub len: u16 }",
    },
    .{
        .code = .e0240_invalid_suppression_selector,
        .bad_cx = "@allow(style)\npub fn helper() {}",
        .good_cx = "@expect(W0501, reason=\"hot dispatch table intentionally unrolled\")\npub fn helper() {}",
    },
    .{
        .code = .e0241_retired_eq_fn_body,
        .bad_cx = "pub fn double(val: u32, /): u32 = val * 2;",
        .good_cx = "pub fn double(val: u32, /): u32 => val * 2;",
    },
    .{
        .code = .e0242_arrow_fn_with_block,
        .bad_cx = "pub fn double(val: u32, /): u32 => { return val * 2; }",
        .good_cx = "pub fn double(val: u32, /): u32 => val * 2;",
    },
    .{
        .code = .e0243_braced_stmt_trailing_call_or_index,
        .bad_cx = "pub fn pick(flag: bool, lhs: fn(): u32, rhs: fn(): u32, /): u32 { return if flag { lhs } else { rhs }(); }",
        .good_cx = "pub fn pick(flag: bool, lhs: fn(): u32, rhs: fn(): u32, /): u32 => (if flag => lhs else rhs)();",
    },
    .{
        .code = .e0244_retired_arrow_return_type,
        .bad_note = "Rust/Zig `->` return type delimiter is retired",
        .good_note = "use `:` before return types and `=>` for 1-expression bodies",
        .custom_contract = "CoreX uses `:` exclusively for return type annotations on `fn`, `fn(A): B` types, and `|x|: T => expr` closures.",
        .bad_cx = "pub fn parse_port(val: u16) -> u32 { return val as u32; }",
        .good_cx = "pub fn parse_port(val: u16, /): u32 => val as u32;",
    },
    .{
        .code = .e0245_malformed_closure_body_delimiter,
        .bad_cx = "pub fn apply(func: fn(u32): u32, /): u32 => func(1);\npub fn run(): u32 => apply(|val: u32|: u32 val + 1);",
        .good_cx = "pub fn apply(func: fn(u32): u32, /): u32 => func(1);\npub fn run(): u32 => apply(|val: u32|: u32 => val + 1);",
    },
    .{
        .code = .e0246_unparenthesized_postfix_callable_type,
        .bad_cx = "pub type OptionalHook = fn(u32): bool?;",
        .good_cx = "pub type OptionalHook = (fn(u32): bool)?;",
    },
    .{
        .code = .e0250_retired_mod_declaration,
        .bad_note = "Rust `mod foo;` declarations do not exist in CoreX",
        .good_note = "`1 file == 1 module`; import directly with `use ./foo`",
        .custom_contract = "CoreX discovers `.cx` files automatically from the filesystem (`1 file == 1 module`); `mod` items are retired.",
        .bad_cx = "mod parser;\nuse parser.parse_header;",
        .good_cx = "use ./parser.parse_header;",
    },
    .{
        .code = .e0251_glob_import_forbidden,
        .bad_note = "wildcard `*` imports obscure symbol provenance",
        .good_note = "project imported symbols explicitly",
        .custom_contract = "Wildcard `use ….*` imports are forbidden so every identifier in a `.cx` file resolves deterministically in `O(1)`.",
        .bad_cx = "use cx/fs.*;",
        .good_cx = "use cx/fs.{File, FsError};",
    },
    .{
        .code = .e0252_invalid_use_placement_or_alias,
        .bad_note = "mid-file `use` or non-matching alias casing",
        .good_note = "place `use` in the file header with matching alias casing",
        .bad_cx = "pub fn load() {\n    use cx/fs as FsMod;\n}",
        .good_cx = "use cx/fs as vfs;\npub fn load() {}",
    },
    .{
        .code = .e0253_retired_use_tree_self_item,
        .bad_note = "retired `as alias.{…}` or `{self, …}` syntax",
        .good_note = "bind module and symbols together with `& .`",
        .custom_contract = "Bind both a module namespace and direct symbols with spaced `& .` " ++
            "(`use ./fs & .FsError;` or `use cx/fs as vfs & .{A, B};`).",
        .bad_cx = "use cx/fs as vfs.{BufReader, File};",
        .good_cx = "use cx/fs as vfs & .{BufReader, File};",
    },
    .{
        .code = .e0254_retired_dot_or_super_module_path,
        .bad_note = "`super.` and dotted module segments are retired",
        .good_note = "use `/` for module navigation and `.` for symbol projection",
        .custom_contract = "Module paths navigate directories with `/` (`./`, `../`, `cx/`, `pkg/`) and project exported items after `.`.",
        .bad_cx = "use super.codec.Frame;",
        .good_cx = "use ../codec.Frame;",
    },
    .{
        .code = .e0255_invalid_modal_cast_syntax,
        .bad_cx = "pub fn narrow(val: u64, /): u8 => val as % u8;",
        .good_cx = "pub fn narrow(val: u64, /): u8 => val as% u8;",
    },
    .{
        .code = .e0256_retired_bound_or_where_syntax,
        .bad_cx = "pub fn hash_key[K: Equatable + Hash](key: &K, /): u64 where K: Copy => 0;",
        .good_cx = "pub fn hash_key[K: Equatable & Hash & Copy](key: &K, /): u64 => 0;",
    },
    .{
        .code = .e0257_retired_soa_syntax,
        .bad_cx = "pub fn step(particles: &mut #soa [Particle], /) {}",
        .good_cx = "pub fn step(particles: &mut @soa [Particle], /) {}",
    },
    .{
        .code = .e0258_retired_distinct_or_tilde_syntax,
        .bad_cx = "pub type UserId = distinct u64;",
        .good_cx = "@repr(transparent)\npub struct UserId(pub u64);",
    },
    .{
        .code = .e0259_retired_subscript_or_extern_static,
        .bad_cx = "extern \"C\" { static mut ERRNO: i32; }",
        .good_cx = "extern \"C\" { var ERRNO: i32; }",
    },
    .{
        .code = .e0260_invalid_or_retired_control_label,
        .bad_cx = "pub fn scan(rows: &[u32], /) { outer: for item in rows { if item == 0 { break outer; } } }",
        .good_cx = "pub fn scan(rows: &[u32], /) { ^outer for item in rows { if item == 0 { break ^outer; } } }",
    },
    .{
        .code = .e0261_retired_at_pattern_binding,
        .bad_cx = "pub fn clamp_tag(opt: u32?, /): u32 => match opt { whole @ .Some(1..=9) => 1, _ => 0 };",
        .good_cx = "pub fn clamp_tag(opt: u32?, /): u32 => match opt { _whole := .Some(1..=9) => 1, _ => 0 };",
    },
    .{
        .code = .e0262_retired_if_match_guard,
        .bad_cx = "pub fn classify(val: i32, /): u8 => match val { n if n > 0 => 1, _ => 0 };",
        .good_cx = "pub fn classify(val: i32, /): u8 => match val { n where n > 0 => 1, _ => 0 };",
    },
    .{
        .code = .e0263_retired_let_else_stmt,
        .bad_cx = "pub fn unwrap_or_ret(opt: u32?, /): u32 { let .Some(val) = opt else { return 0; }; return val; }",
        .good_cx = "pub fn unwrap_or_ret(opt: u32?, /): u32 => opt orelse 0;",
    },
    .{
        .code = .e0264_retired_pipeline_operator,
        .bad_cx = "pub fn norm(text: str, /): str => text |> trim_spaces();",
        .good_cx = "pub fn norm(text: str, /): str => trim_spaces(text);",
    },
    .{
        .code = .e0265_invalid_call_or_attr_kw_arg,
        .bad_cx = "pub fn connect(host: str, *, port: u16 = 443) {}\npub fn run(port: u16, /) { connect(\"db\", port: port); }",
        .good_cx = "pub fn connect(host: str, *, port: u16 = 443) {}\npub fn run(port: u16, /) { connect(\"db\", port=); }",
    },
    .{
        .code = .e0266_eq_in_struct_literal_or_pattern,
        .bad_cx = "pub struct Point { pub x: i32, pub y: i32 }\npub fn make(x: i32, /): Point => Point { x = x, y = 0 };",
        .good_cx = "pub struct Point { pub x: i32, pub y: i32 }\npub fn make(x: i32, /): Point => Point { x, y: 0 };",
    },
    .{
        .code = .e0267_multidim_array_comma_len,
        .bad_cx = "pub type Mat2x3 = [f32; 2, 3];",
        .good_cx = "pub type Mat2x3 = [[f32; 3]; 2];",
    },

    // E03xx; MIR SAST Memory, Ownership, Capabilities & Exclusivity (indices 89..113):
    .{
        .code = .e0301_use_after_free,
        .bad_cx = "pub fn bad_read(box_ptr: own OwnPtr[u32], /): u32 {\n    box_ptr.free();\n    return box_ptr.as_ref().*;\n}",
        .good_cx = "pub fn good_read(box_ptr: own OwnPtr[u32], /): u32 {\n    let val = box_ptr.as_ref().*;\n    box_ptr.free();\n    return val;\n}",
    },
    .{
        .code = .e0302_use_after_move,
        .bad_note = "`buf` is moved via `own` and read again afterwards",
        .good_note = "borrow `&buf` before transferring ownership with `own`",
        .custom_contract = "Once a non-`Copy` (`AutoDrop` or `@linear`) binding is moved via `own`, any subsequent read or borrow is rejected.",
        .bad_cx = "pub fn send_and_len(buf: own Vec[u8], /): usize {\n    consume(own buf);\n    return buf.len();\n}",
        .good_cx = "pub fn send_and_len(buf: own Vec[u8], /): usize {\n    let count = buf.len();\n    consume(own buf);\n    return count;\n}",
    },
    .{
        .code = .e0303_uninitialized_memory_read,
        .bad_cx = "pub fn pick(flag: bool, /): u32 {\n    var out: u32;\n    if flag { out = 7; }\n    return out;\n}",
        .good_cx = "pub fn pick(flag: bool, /): u32 => if flag => 7 else 0;",
    },
    .{
        .code = .e0304_resource_or_memory_leak,
        .bad_note = "`@linear` `File` handle exits scope without `.close()`",
        .good_note = "consume `@linear` handles on all paths or register `defer`/`errdefer`",
        .custom_contract = "`@linear` resources (`File`, `StagedAtomicFile`, `Arena`, `TaskHandle`) " ++
            "must be explicitly consumed on every exit path.",
        .bad_cx = "pub fn touch(path: &Path, /): unit!FsError {\n    var file = File.create(path)?;\n    file.sync(.Fast)?;\n    return .Ok(());\n}",
        .good_cx = "pub fn touch(path: &Path, /): unit!FsError {\n" ++
            "    var file = File.create(path)?;\n" ++
            "    defer file.close();\n" ++
            "    file.sync(.Fast)?;\n" ++
            "    return .Ok(());\n" ++
            "}",
    },
    .{
        .code = .e0305_exclusivity_violation,
        .bad_note = "overlapping `&mut buf` loan while a prior loan remains live",
        .good_note = "sequence mutable operations or split disjoint slices",
        .custom_contract = "Mutable Value Semantics (`MVS`) forbids overlapping `&mut T` and `&T`/`&mut T` loans over the same storage path.",
        .bad_cx = "pub fn dup_head(buf: &mut Vec[u8], /) {\n    let first = &buf[0];\n    buf.push(first.*);\n}",
        .good_cx = "pub fn dup_head(buf: &mut Vec[u8], /) {\n    let first_val = buf[0];\n    buf.push(first_val);\n}",
    },
    .{
        .code = .e0306_region_escape_violation,
        .bad_note = "reference to stack local `tmp` escapes returning function",
        .good_note = "return an owned value or borrow from an input parameter",
        .custom_contract = "References tied to stack locals or lexical `Arena` regions cannot outlive their owning frame or `with` block.",
        .bad_cx = "pub fn dangling_slice(): &[u8] {\n    let tmp: [u8; 4] = [1, 2, 3, 4];\n    return &tmp;\n}",
        .good_cx = "pub fn owned_array(): [u8; 4] => [1, 2, 3, 4];",
    },
    .{
        .code = .e0307_static_buffer_overflow,
        .bad_note = "Pentagon abstract domain proved index `4` >= length `4`",
        .good_note = "keep indices within `0..len` or use `.get_copy(idx)`",
        .custom_contract = "Pentagon relational bounds analysis rejects array and slice accesses proven out-of-bounds at compile time.",
        .bad_cx = "pub fn last_word(words: &[u32; 4], /): u32 => words[4];",
        .good_cx = "pub fn last_word(words: &[u32; 4], /): u32 => words[3];",
    },
    .{
        .code = .e0308_unterminated_cstr_ffi,
        .bad_cx = "extern \"C\" { fn puts(@null_terminated text: *u8): i32; }\n" ++
            "unsafe fn log(msg: str, /) { _ = puts(msg.as_ptr()); }",
        .good_cx = "extern \"C\" { fn puts(@null_terminated text: *u8): i32; }\n" ++
            "/| Writes NUL-terminated `cstr` to stdout.\n" ++
            "pub fn log(cstr: &CStr, /) { _ = unsafe { puts(cstr.as_ptr()) }; }",
    },
    .{
        .code = .e0309_concurrent_exclusivity_or_escape,
        .bad_cx = "// Capturing `&mut counter` concurrently across two `grp.spawn(async || …)` tasks.",
        .good_cx = "// Accumulate per-task results from `task.join().await?` after concurrency joins.",
    },
    .{
        .code = .e0310_mismatched_ffi_deallocator,
        .bad_cx = "// Releasing an `@owned_by_caller @free_with(c_free)` pointer via `System.dealloc`.",
        .good_cx = "// Release `@free_with(c_free)` FFI pointers exclusively with `c_free(raw_ptr)`.",
    },
    .{
        .code = .e0311_unchecked_nullable_ffi_ptr,
        .bad_cx = "extern \"C\" { @may_be_null fn getenv(key: *u8): *u8; }\n" ++
            "unsafe fn first(key_ptr: *u8, /): u8 => getenv(key_ptr).*;",
        .good_cx = "extern \"C\" { @may_be_null fn getenv(key: *u8): *u8; }\n" ++
            "/| Reads the first byte of environment variable `key_ptr`.\n" ++
            "unsafe fn first(key_ptr: *u8, /): u8 {\n" ++
            "    let ptr = getenv(key_ptr);\n" ++
            "    return if ptr.is_null() => 0 else ptr.*;\n" ++
            "}",
    },
    .{
        .code = .e0312_unproven_ffi_slice_len,
        .bad_cx = "extern \"C\" { fn c_read(@byte_len(cap) dst: *mut u8, cap: usize); }\n" ++
            "unsafe fn bad(buf: &mut [u8; 8], /) { c_read(buf.as_mut_ptr(), 64); }",
        .good_cx = "extern \"C\" { fn c_read(@byte_len(cap) dst: *mut u8, cap: usize); }\n" ++
            "/| Fills `buf` up to its proven 8-byte capacity.\n" ++
            "pub fn good(buf: &mut [u8; 8], /) { unsafe { c_read(buf.as_mut_ptr(), buf.len()); } }",
    },
    .{
        .code = .e0313_double_free_or_close,
        .bad_cx = "pub fn close_twice(file: own File, /) {\n    file.close();\n    file.close();\n}",
        .good_cx = "pub fn close_once(file: own File, /) {\n    file.close();\n}",
    },
    .{
        .code = .e0315_wire_layout_contract_violation,
        .bad_cx = "@derive(Copy, IntoBytes)\n@repr(C)\npub struct PacketHdr { pub tag: u8, pub seq: u32 }",
        .good_cx = "@derive(Copy, IntoBytes)\n@repr(C, zero_pad=true)\npub struct PacketHdr { pub tag: u8, pub seq: u32 }",
    },
    .{
        .code = .e0316_max_stack_budget_exceeded,
        .bad_note = "4 KiB stack array exceeds `@max_stack(512)` budget",
        .good_note = "keep stack frames within budget or use `context.scratch`",
        .custom_contract = "Functions annotated with `@max_stack(N)` must be non-recursive and stay within `N` worst-case call-tree stack bytes.",
        .bad_cx = "@max_stack(512)\npub fn hash_page(): u8 {\n    let page: [u8; 4_096] = [0; 4_096];\n    return page[0];\n}",
        .good_cx = "@max_stack(512)\npub fn hash_block(): u8 {\n    let block: [u8; 64] = [0; 64];\n    return block[0];\n}",
    },
    .{
        .code = .e0317_async_inline_frame_exceeded,
        .bad_cx = "pub async fn huge_task(): u8 {\n    let scratch: [u8; 32_768] = [0; 32_768];\n    return scratch[0];\n}",
        .good_cx = "pub async fn compact_task(buf: &[u8], /): u8 => buf.get_copy(0) orelse 0;",
    },
    .{
        .code = .e0320_no_alloc_contract_violation,
        .bad_note = "`Vec.push` may grow on `context.allocator` inside `@no_alloc`",
        .good_note = "write into a pre-allocated slice or `FixedBuffer`",
        .custom_contract = "`@no_alloc` functions must perform zero dynamic heap or growable slab allocations " ++
            "across all transitive callees.",
        .bad_cx = "@no_alloc\npub fn append_tag(out: &mut Vec[u8], /) {\n    out.push(0x42_u8);\n}",
        .good_cx = "@no_alloc\n" ++
            "pub fn write_tag(out: &mut [u8], /): bool {\n" ++
            "    if out.is_empty() { return false; }\n" ++
            "    out[0] = 0x42_u8;\n" ++
            "    return true;\n" ++
            "}",
    },
    .{
        .code = .e0321_no_panic_contract_violation,
        .custom_title = "NoPanicContractViolation (`@no_panic` MIR SAST Pass 4)",
        .bad_note = "unproven slice index carries `may_panic`",
        .good_note = "use `@no_panic` `.get_copy(idx)` + `orelse`",
        .custom_contract = "Functions annotated with `@no_panic` (or implementing a `@no_panic` trait method) " ++
            "must retain zero un-elided `may_panic` trap edges after Pentagon bounds/range checks " ++
            "(`bounds.check`, `/ 0`, `INT_MIN / -1`, checked `+`/`-`/`*`, `<<`, or `panic(…)`).",
        .bad_cx = "@no_panic\npub fn first_byte(buf: &[u8], /): u8 => buf[0];",
        .good_cx = "@no_panic\npub fn first_byte(buf: &[u8], /): u8 => buf.get_copy(0) orelse 0_u8;",
    },
    .{
        .code = .e0322_no_block_contract_violation,
        .bad_note = "blocking filesystem I/O inside `@no_block` audio/IRQ path",
        .good_note = "keep `@no_block` paths lock-free and I/O-free",
        .custom_contract = "`@no_block` functions cannot acquire OS locks, sleep, perform blocking I/O, or invoke global heap deallocation.",
        .bad_cx = "@no_block\npub fn on_audio_tick(path: &Path, /) {\n    _ = cx.fs.exists(path);\n}",
        .good_cx = "@no_block\npub fn on_audio_tick(samples: &mut [f32], /) {\n    for item in samples { item.* = 0.0; }\n}",
    },
    .{
        .code = .e0323_trait_impl_effect_escalation,
        .bad_cx = "pub trait Hasher { @no_panic fn write_u8(&mut self, byte: u8, /); }\n" ++
            "impl Hasher for BadHash { pub fn write_u8(&mut self, byte: u8, /) { panic(\"boom\"); } }",
        .good_cx = "pub trait Hasher { @no_panic fn write_u8(&mut self, byte: u8, /); }\n" ++
            "impl Hasher for GoodHash { @no_panic pub fn write_u8(&mut self, byte: u8, /) { self.acc ^= byte as u64; } }",
    },
    .{
        .code = .e0324_package_capability_violation,
        .bad_note = "dependency reaches `net` capability denied by `allow_caps`",
        .good_note = "restrict dependency to pure APIs or grant `allow_caps = [\"net\"]`",
        .custom_contract = "Workspace packages and dependencies cannot transitively exercise OS capabilities " ++
            "(`fs`, `net`, `env`, `process`, `ffi`) beyond `corex.toml` and `corex.lock` ceilings.",
        .bad_cx = "// corex.toml: serde-json = { version = \"1.4.3\", allow_caps = [] } // reaches `net`!",
        .good_cx = "// Replace compromised dependency or audit with `corex check --explain-caps serde-json net`.",
    },
    .{
        .code = .e0325_comptime_sandbox_violation,
        .bad_cx = "pub const HOST_USER: str = comptime { cx.env.get_var(\"USER\") catch \"none\" };",
        .good_cx = "pub const DEFAULT_USER: str = \"anonymous\";",
    },
    .{
        .code = .e0326_embed_path_escape,
        .bad_cx = "const SECRET: &[u8] = @embed_bytes(\"../../etc/passwd\");",
        .good_cx = "const SCHEMA: &[u8] = @embed_bytes(\"assets/schema.json\");",
    },
    .{
        .code = .e0327_forbidden_sandbox_bypass_attribute,
        .bad_cx = "@link(section=\".init_array\")\npub fn pre_main_hook() {}",
        .good_cx = "pub fn explicit_init() {}",
    },
    .{
        .code = .e0328_scratch_arena_ping_pong_conflict,
        .bad_cx = "// Callee resets `context.scratch[0]` while returning or mutating a slice allocated in `context.scratch[0]`.",
        .good_cx = "// Alternate `context.scratch[0]` and `context.scratch[1]` across output vs. temporary scratch scopes.",
    },

    // E04xx; Type System, Inference, Traits, Bounds & Error Semantics (indices 114..173):
    .{
        .code = .e0400_ambiguous_overload,
        .bad_cx = "// Calling an overloaded group where two candidates match the argument coercions equally.",
        .good_cx = "// Annotate the literal suffix explicitly (`42_u32` vs. `42_u64`) to select one candidate.",
    },
    .{
        .code = .e0401_type_mismatch,
        .bad_note = "braced `{ … }` value function omits explicit `return` or mismatches type",
        .good_note = "use `=> expr;` for 1-liners or explicit `return expr;` in `{ … }`",
        .custom_contract = "Every expression must match its expected static type, and braced `{ … }` non-`unit` " ++
            "functions require explicit `return expr;`.",
        .bad_cx = "pub fn compute_port(base: u16, /): u32 {\n    let widened = base as u32;\n    widened + 80_u32\n}",
        .good_cx = "pub fn compute_port(base: u16, /): u32 {\n    let widened = base as u32;\n    return widened + 80_u32;\n}",
    },
    .{
        .code = .e0402_unsatisfied_trait_bound,
        .bad_cx = "pub struct RawBox { ptr: *u8 }\n" ++
            "pub fn clone_val[T: Copy](val: T, /): T => val;\n" ++
            "pub fn bad(item: &RawBox, /) { _ = clone_val(item.*); }",
        .good_cx = "@derive(Copy)\n" ++
            "pub struct TagId { id: u32 }\n" ++
            "pub fn clone_val[T: Copy](val: T, /): T => val;\n" ++
            "pub fn good(item: TagId, /): TagId => clone_val(item);",
    },
    .{
        .code = .e0403_unresolved_symbol,
        .bad_cx = "pub fn area(side: u32, /): u32 => side * unknown_side;",
        .good_cx = "pub fn area(side: u32, /): u32 => side * side;",
    },
    .{
        .code = .e0404_bind_once_group_conflict,
        .bad_cx = "pub fn add_same(lhs: Unsigned, rhs: Unsigned, /): u64 => (lhs as u64) + (rhs as u64);\n" ++
            "pub fn bad(): u64 => add_same(1_u16, 2_u32);",
        .good_cx = "pub fn add_any[A: Unsigned, B: Unsigned](lhs: A, rhs: B, /): u64 => (lhs as u64) + (rhs as u64);",
    },
    .{
        .code = .e0405_distinct_type_mixing,
        .bad_cx = "pub struct Port(pub u16);\npub fn next_port(port: Port, /): u16 => port + 1_u16;",
        .good_cx = "pub struct Port(pub u16);\npub fn next_port(port: Port, /): u16 => port.0 + 1_u16;",
    },
    .{
        .code = .e0406_range_refinement_violation,
        .bad_cx = "pub const BAD_BYTE: u8 = 300;",
        .good_cx = "pub const GOOD_BYTE: u8 = 255;",
    },
    .{
        .code = .e0407_invalid_contextual_variant,
        .bad_cx = "pub fn make_unknown() { let item = .Idle; _ = item; }",
        .good_cx = "pub enum State { Idle, Busy }\npub fn make_idle(): State => .Idle;",
    },
    .{
        .code = .e0408_duplicate_definition,
        .bad_cx = "pub const LIMIT: u32 = 8;\npub const LIMIT: u32 = 16;",
        .good_cx = "pub const MIN_LIMIT: u32 = 8;\npub const MAX_LIMIT: u32 = 16;",
    },
    .{
        .code = .e0409_private_symbol_access,
        .bad_cx = "// Accessing ` secret_helper()` across module boundaries without `pub` or `pub(pkg)`.",
        .good_cx = "pub(pkg) fn shared_helper(): u32 => 1;",
    },
    .{
        .code = .e0410_try_outside_fallible_fn,
        .bad_cx = "pub fn must_read(res: u32!IoError, /): u32 => res?;",
        .good_cx = "pub fn try_read(res: u32!IoError, /): u32!IoError => .Ok(res?);",
    },
    .{
        .code = .e0411_missing_from_error_conversion,
        .bad_cx = "pub enum AppErr { Parse }\npub fn load(res: u32!IoError, /): u32!AppErr => .Ok(res?);",
        .good_cx = "@derive(From)\npub enum AppErr { Parse, @from Io(IoError) }\npub fn load(res: u32!IoError, /): u32!AppErr => .Ok(res?);",
    },
    .{
        .code = .e0412_let_else_not_diverging,
        .bad_cx = "// Guard fallback branch falls through without returning, breaking, or panicking.",
        .good_cx = "pub fn unwrap_or(opt: u32?, fallback: u32, /): u32 => opt orelse fallback;",
    },
    .{
        .code = .e0413_unhandled_must_use_or_result,
        .bad_cx = "pub fn flush_log(writer: &mut BufWriter, /) {\n    writer.flush();\n}",
        .good_cx = "pub fn flush_log(writer: &mut BufWriter, /): unit!IoError {\n    writer.flush()?;\n    return .Ok(());\n}",
    },
    .{
        .code = .e0414_bare_wildcard_result_discard,
        .bad_cx = "pub fn best_effort(writer: &mut BufWriter, /) {\n    _ = writer.flush();\n}",
        .good_cx = "pub fn best_effort(writer: &mut BufWriter, /) {\n    writer.flush() catch {};\n}",
    },
    .{
        .code = .e0415_non_exhaustive_match,
        .bad_cx = "pub enum Mode { Fast, Safe }\npub fn code(mode: Mode, /): u8 => match mode { .Fast => 1 };",
        .good_cx = "pub enum Mode { Fast, Safe }\npub fn code(mode: Mode, /): u8 => match mode { .Fast => 1, .Safe => 2 };",
    },
    .{
        .code = .e0416_invalid_dollar_length_expr,
        .bad_cx = "pub fn last_idx(items: &[u8], /): usize => $ - 1;",
        .good_cx = "pub fn tail_view(items: &[u8], /): &[u8] => items[1..$];",
    },
    .{
        .code = .e0418_irrefutable_is_binding,
        .bad_cx = "pub fn has_val(opt: u32?, /): bool => if opt is anything => true else false;",
        .good_cx = "pub fn has_val(opt: u32?, /): bool => opt is .Some(_);",
    },
    .{
        .code = .e0419_invalid_call_arguments,
        .bad_cx = "pub fn connect(host: str, *, timeout_ms: u32 = 100) {}\npub fn run() { connect(timeout_ms=50, \"localhost\"); }",
        .good_cx = "pub fn connect(host: str, *, timeout_ms: u32 = 100) {}\npub fn run() { connect(\"localhost\", timeout_ms=50); }",
    },
    .{
        .code = .e0420_missing_call_site_own,
        .bad_note = "passing named `AutoDrop` binding `payload` to `own` parameter without `own`",
        .good_note = "mark ownership transfer explicitly at the call site with `own payload`",
        .custom_contract = "Passing a named non-`Copy` binding to an `own T` parameter requires an explicit `own expr` marker at the call site.",
        .bad_cx = "pub fn enqueue(queue: &mut Vec[String], payload: own String, /) {\n    queue.push(payload);\n}",
        .good_cx = "pub fn enqueue(queue: &mut Vec[String], payload: own String, /) {\n    queue.push(own payload);\n}",
    },
    .{
        .code = .e0421_non_copy_value_parameter,
        .bad_cx = "pub fn inspect_name(name: String, /): usize => name.len();",
        .good_cx = "pub fn inspect_name(name: &String, /): usize => name.len();",
    },
    .{
        .code = .e0422_out_param_contract_violation,
        .bad_cx = "pub fn init_slot(flag: bool, out_val: &out u32, /) {\n    if flag { out_val.* = 1; }\n}",
        .good_cx = "pub fn init_slot(flag: bool, out_val: &out u32, /) {\n    out_val.* = if flag => 1 else 0;\n}",
    },
    .{
        .code = .e0423_invalid_bitfield_or_enum_cast,
        .bad_cx = "pub enum State { Idle, Active }\npub fn raw(st: State, /): u8 => st as u8;",
        .good_cx = "pub enum State: u8 { Idle = 0, Active = 1 }\npub fn raw(st: State, /): u8 => st as u8;",
    },
    .{
        .code = .e0424_retired_slice_field_access,
        .bad_cx = "pub fn count(bytes: &[u8], /): usize => bytes.len;",
        .good_cx = "pub fn count(bytes: &[u8], /): usize => bytes.len();",
    },
    .{
        .code = .e0425_invalid_opaque_type_usage,
        .bad_cx = "pub unsafe fn load_opaque(handle: *opaque, /): opaque => handle.*;",
        .good_cx = "/| Casts `handle` to `*u32`.\n/|\n" ++
            "/| unsafe: `handle` must point to an aligned `u32`.\n" ++
            "pub unsafe fn load_u32(handle: *opaque, /): u32 => handle.cast[u32]().*;",
    },
    .{
        .code = .e0426_non_trailing_generic_default,
        .bad_cx = "pub struct Table[K = str, V] { pub key: K, pub val: V }",
        .good_cx = "pub struct Table[V, K = str] { pub val: V, pub key: K }",
    },
    .{
        .code = .e0427_invalid_error_composition,
        .bad_cx = "pub fn parse_num(text: str, /): u32!Unsigned => .Ok(0);",
        .good_cx = "pub enum ParseErr { Invalid }\n" ++
            "pub fn parse_num(text: str, /): u32!ParseErr => if text.is_empty() => .Err(.Invalid) else .Ok(0);",
    },
    .{
        .code = .e0428_named_arg_for_positional_only,
        .bad_cx = "pub fn scale(factor: u32, /): u32 => factor * 2;\npub fn run(): u32 => scale(factor=4);",
        .good_cx = "pub fn scale(factor: u32, /): u32 => factor * 2;\npub fn run(): u32 => scale(4);",
    },
    .{
        .code = .e0429_positional_arg_for_keyword_only,
        .bad_cx = "pub fn open(path: str, /, *, sync: bool = false) {}\npub fn run() { open(\"a.log\", true); }",
        .good_cx = "pub fn open(path: str, /, *, sync: bool = false) {}\npub fn run() { open(\"a.log\", sync=true); }",
    },
    .{
        .code = .e0430_non_default_after_default_param,
        .bad_cx = "pub fn slice_win(start: u32 = 0, end: u32): u32 => end -| start;",
        .good_cx = "pub fn slice_win(end: u32, start: u32 = 0): u32 => end -| start;",
    },
    .{
        .code = .e0431_invalid_format_specifier,
        .bad_cx = "pub fn show(label: str, /) { println(f\"{label:#08x}\"); }",
        .good_cx = "pub fn show(code: u32, /) { println(f\"{code:#08x}\"); }",
    },
    .{
        .code = .e0432_missing_struct_field_initializer,
        .bad_cx = "pub struct Point { pub x: i32, pub y: i32 }\npub fn origin_x(): Point => Point { x: 0 };",
        .good_cx = "pub struct Point { pub x: i32, pub y: i32 = 0 }\npub fn origin_x(): Point => Point { x: 0, .. };",
    },
    .{
        .code = .e0433_inaccessible_field_or_visibility,
        .bad_cx = "// Constructing `ForeignStruct { private_field: 1 }` outside its defining module.",
        .good_cx = "// Invoke the type's public constructor `ForeignStruct.new(1)`.",
    },
    .{
        .code = .e0434_invalid_parallel_assign_target,
        .bad_cx = "pub fn bad_swap(lhs: u32, /) { var rhs = 2_u32; (lhs, rhs) = (rhs, lhs); }",
        .good_cx = "pub fn good_swap(): (u32, u32) { var lhs = 1_u32; var rhs = 2_u32; (lhs, rhs) = (rhs, lhs); return (lhs, rhs); }",
    },
    .{
        .code = .e0435_invalid_cfg_predicate,
        .bad_cx = "@cfg(undeclared_feature_xyz)\npub fn fast_path() {}",
        .good_cx = "@cfg(os == \"linux\" or os == \"windows\")\npub fn fast_path() {}",
    },
    .{
        .code = .e0436_builder_item_outside_scope,
        .bad_cx = "// Calling a `@builder_item` DSL helper outside its enclosing `@builder` block.",
        .good_cx = "// Invoke `@builder_item` calls exclusively inside the parent `@builder` trailing closure.",
    },
    .{
        .code = .e0437_invalid_labeled_match_continue,
        .bad_cx = "pub fn step(tag: u8, /): u8 => ^fsm match tag { 0 => continue ^fsm, _ => tag };",
        .good_cx = "pub fn step(tag: u8, /): u8 => ^fsm match tag { 0 => continue ^fsm 1_u8, _ => tag };",
    },
    .{
        .code = .e0438_await_outside_async_context,
        .bad_cx = "pub fn sync_caller(fut: TaskHandle[u32], /): u32 => fut.join().await;",
        .good_cx = "pub async fn async_caller(fut: own TaskHandle[u32], /): u32 => fut.join().await;",
    },
    .{
        .code = .e0439_pointless_unit_or_used_discard,
        .bad_cx = "pub fn log_msg() { _ = println(\"ready\"); }",
        .good_cx = "pub fn log_msg() { println(\"ready\"); }",
    },
    .{
        .code = .e0440_invalid_repr_or_inline_attribute,
        .bad_cx = "@repr(transparent, packed=true)\npub struct BadWrap(pub u32);",
        .good_cx = "@repr(transparent)\npub struct GoodWrap(pub u32);",
    },
    .{
        .code = .e0441_unaligned_packed_field_borrow,
        .bad_cx = "@repr(C, packed=true)\npub struct Wire { pub tag: u8, pub seq: u32 }\npub fn ref_seq(hdr: &Wire, /): &u32 => &hdr.seq;",
        .good_cx = "@repr(C, packed=true)\npub struct Wire { pub tag: u8, pub seq: u32 }\npub fn copy_seq(hdr: &Wire, /): u32 => hdr.seq;",
    },
    .{
        .code = .e0442_invalid_multi_target_impl,
        .bad_cx = "impl[T: Copy] T { pub fn zero(): u32 => 0; }",
        .good_cx = "impl u16 | u32 | u64 { pub fn widen_u64(self): u64 => self as u64; }",
    },
    .{
        .code = .e0443_duplicate_impl_target,
        .bad_cx = "impl u32 | u16 | u32 { pub fn id(self): Self => self; }",
        .good_cx = "impl u16 | u32 { pub fn id(self): Self => self; }",
    },
    .{
        .code = .e0444_reified_or_hole_in_item_signature,
        .bad_cx = "pub fn first_word(buf: &[u32; _], /): _ => buf[0];",
        .good_cx = "pub const HEADER: [u8; _] = [0x7F, b'C', b'X'];\npub fn first_word[const N: usize](buf: &[u32; N], /): u32 => buf[0];",
    },
    .{
        .code = .e0445_runtime_fmt_string_to_str,
        .bad_cx = "pub fn label(port: u16, /): str => f\"port={port}\";",
        .good_cx = "pub fn label(port: u16, /): String => String.fmt(f\"port={port}\");",
    },
    .{
        .code = .e0446_invalid_match_ref_enum_binding,
        .bad_note = "bare binding moves non-`Copy` `String` out of borrowed `&CowStr`",
        .good_note = "bind borrowed non-`Copy` payloads explicitly with `&text`",
        .custom_contract = "Matching a borrowed `&Enum` copies `Copy` payloads automatically, " ++
            "while non-`Copy` payloads require an explicit `&binding`.",
        .bad_cx = "pub fn view(cow: &CowStr, /): str => match cow {\n    .Borrowed(slice) => slice,\n    .Owned(text) => text.as_str(),\n};",
        .good_cx = "pub fn view(cow: &CowStr, /): str => match cow {\n    .Borrowed(slice) => slice,\n    .Owned(&text) => text.as_str(),\n};",
    },
    .{
        .code = .e0447_errdefer_in_infallible_fn,
        .bad_cx = "pub fn cleanup(arena: own Arena, /) {\n    errdefer arena.release();\n    arena.release();\n}",
        .good_cx = "pub fn cleanup(arena: own Arena, /) {\n    defer arena.release();\n}",
    },
    .{
        .code = .e0448_invalid_memory_order,
        .bad_cx = "pub fn load_flag(slot: &u32, /): u32 => @atomic_load(slot, .Release);",
        .good_cx = "pub fn load_flag(slot: &u32, /): u32 => @atomic_load(slot, .Acquire);",
    },
    .{
        .code = .e0449_invalid_contextual_null,
        .bad_cx = "pub fn empty_opt(): u32? => .null;",
        .good_cx = "pub fn empty_opt(): u32? => .None;",
    },
    .{
        .code = .e0450_invalid_simd_unaligned_store,
        .bad_cx = "// Passing an immutable `*u8` destination to `@simd_store_unaligned`.",
        .good_cx = "// Pass a mutable `*mut Elem` pointer and `Simd[Elem, N]` vector inside `unsafe { … }`.",
    },
    .{
        .code = .e0451_invalid_modal_cast,
        .bad_note = "plain `as` rejects narrowing `u64 -> u8` conversions",
        .good_note = "select `as%` (truncate), `as|` (saturate), or `as?` (checked `u8?`)",
        .custom_contract = "Plain `as` allows strictly lossless widening casts; lossy or range-checked casts " ++
            "must state intent via `as%`, `as|`, or `as?`.",
        .bad_cx = "pub fn low_byte(word: u64, /): u8 => word as u8;",
        .good_cx = "pub fn low_byte(word: u64, /): u8 => word as% u8;",
    },
    .{
        .code = .e0452_invalid_ptr_or_bit_cast,
        .bad_cx = "pub fn addr_of(ptr: *u8, /): usize => ptr as usize;",
        .good_cx = "pub fn addr_of(ptr: *u8, /): usize => ptr.addr();",
    },
    .{
        .code = .e0453_invalid_bit_field_spec,
        .bad_cx = "pub bit_field Flags: u8 { pub ok: bool, pub count: u8[6] }",
        .good_cx = "pub bit_field Flags: u8 { pub ok: bool, _: 1 = 0, pub count: u8[6] }",
    },
    .{
        .code = .e0454_invalid_dyn_existential,
        .bad_cx = "pub fn flush_all(sink: dyn Writer, /) {}",
        .good_cx = "pub fn flush_all(sink: &mut dyn Writer, /) {}",
    },
    .{
        .code = .e0455_invalid_extern_global_access,
        .bad_cx = "extern \"C\" { var C_COUNTER: i32; }\npub fn read_c(): i32 => C_COUNTER;",
        .good_cx = "extern \"C\" { var C_COUNTER: i32; }\n" ++
            "/| Reads `C_COUNTER`.\n/|\n" ++
            "/| unsafe: Caller must synchronize concurrent C mutations.\n" ++
            "pub unsafe fn read_c(): i32 => C_COUNTER;",
    },
    .{
        .code = .e0456_invalid_control_label_target,
        .bad_cx = "pub fn run() { for idx in 0..4 { break ^missing; } }",
        .good_cx = "pub fn run() { ^loop_a for idx in 0..4 { if idx == 2 { break ^loop_a; } } }",
    },
    .{
        .code = .e0457_refutable_let_or_mutating_guard,
        .bad_cx = "pub fn first_opt(opt: u32?, /): u32 { let .Some(val) = opt; return val; }",
        .good_cx = "pub fn first_opt(opt: u32?, /): u32 => opt orelse 0;",
    },
    .{
        .code = .e0458_invalid_range_rest_or_repeat_pattern,
        .bad_cx = "pub fn is_zero_quad(quad: [u8; 4], /): bool => match quad { [val; 4] => val == 0, _ => false };",
        .good_cx = "pub fn is_zero_quad(quad: [u8; 4], /): bool => match quad { [0; _] => true, _ => false };",
    },
    .{
        .code = .e0459_invalid_error_capture_or_for_own,
        .bad_cx = "pub fn drain(items: own Vec[String], /) { for own item in items { _ = item; } }",
        .good_cx = "pub fn drain(items: own Vec[String], /) { for item in own items { _ = item; } }",
    },
    .{
        .code = .e0460_unconstrained_inferred_array_or_type_hole,
        .bad_cx = "pub fn zero_pair(): [u8; 2] {\n    let buf = [0_u8; _];\n    return buf;\n}",
        .good_cx = "pub fn zero_pair(): [u8; 2] {\n    let buf: [u8; 2] = [0_u8; _];\n    return buf;\n}",
    },

    // E05xx; Comptime Virtual Machine & MIR Lowering (indices 174..184):
    .{
        .code = .e0501_comptime_step_limit_exceeded,
        .bad_cx = "pub const INF: u32 = comptime { var n = 0_u32; loop { n +%= 1; } };",
        .good_cx = "pub const BOUNDED: u32 = comptime { var n = 0_u32; while n < 16 { n += 1; } n };",
    },
    .{
        .code = .e0502_integer_constant_overflow,
        .bad_cx = "pub const OVER: u8 = 250_u8 + 10_u8;",
        .good_cx = "pub const WRAPPED: u8 = 250_u8 +% 10_u8;",
    },
    .{
        .code = .e0503_forbidden_comptime_operation,
        .bad_cx = "pub const ADDR: usize = comptime { let val = 1_u32; (&raw val).addr() };",
        .good_cx = "pub const ALIGN: usize = @align_of[u32]();",
    },
    .{
        .code = .e0504_comptime_out_of_bounds,
        .bad_cx = "pub const BAD_ELEM: u8 = comptime { let arr: [u8; 2] = [1, 2]; arr[5] };",
        .good_cx = "pub const GOOD_ELEM: u8 = comptime { let arr: [u8; 2] = [1, 2]; arr[1] };",
    },
    .{
        .code = .e0505_comptime_uninitialized_read,
        .bad_cx = "// Reading uninitialized virtual memory bytes through a raw pointer during `comptime`.",
        .good_cx = "// Initialize all fields or zero-fill buffers before reading in `comptime`.",
    },
    .{
        .code = .e0506_comptime_invalid_pointer,
        .bad_cx = "pub const BAD_DEREF: u8 = comptime { unsafe { ((*u8).null).* } };",
        .good_cx = "pub const SAFE_VAL: u8 = 0_u8;",
    },
    .{
        .code = .e0507_comptime_arithmetic_trap,
        .bad_cx = "pub const RATIO: u32 = 100_u32 / 0_u32;",
        .good_cx = "pub const RATIO: u32 = 100_u32 / 4_u32;",
    },
    .{
        .code = .e0508_comptime_resource_limit_exceeded,
        .bad_cx = "// Allocating > 64 MiB on the `MirVm` virtual heap or exceeding `MAX_MONOMORPH_DEPTH`.",
        .good_cx = "// Bound recursive generic instantiations and `comptime` table allocations.",
    },
    .{
        .code = .e0509_comptime_evaluation_cycle,
        .bad_cx = "pub const FIRST_VAL: u32 = SECOND_VAL + 1;\npub const SECOND_VAL: u32 = FIRST_VAL + 1;",
        .good_cx = "pub const FIRST_VAL: u32 = 1;\npub const SECOND_VAL: u32 = FIRST_VAL + 1;",
    },
    .{
        .code = .e0510_compile_assertion_failed,
        .bad_cx = "comptime { @compile_assert(@size_of[u32]() == 8_usize, \"expected 8B\"); }",
        .good_cx = "comptime { @compile_assert(@size_of[u32]() == 4_usize, \"u32 is 4B\"); }",
    },
    .{
        .code = .e0523_invalid_comptime_reflection,
        .bad_cx = "pub fn bad_variant(): str => @variant_name[u32](0);",
        .good_cx = "pub enum Kind { A, B }\npub fn first_variant(): str => @variant_name[Kind](0);",
    },

    // W00xx; Subsystem & Suppression Warnings (indices 185..188):
    .{
        .code = .w0001_deprecated_cli_option,
        .bad_cx = "// CLI: passing a deprecated command-line flag alias.",
        .good_cx = "// CLI: use canonical `--format=ndjson` and `--deny-warnings` flags.",
    },
    .{
        .code = .w0002_unused_suppression,
        .bad_cx = "@expect(W0405, reason=\"stale suppression\")\npub fn clean(): u32 => 1;",
        .good_cx = "pub fn clean(): u32 => 1;",
    },
    .{
        .code = .w0003_missing_suppression_reason,
        .bad_cx = "@expect(W0501)\npub fn large_hot_loop() {}",
        .good_cx = "@expect(W0501, reason=\"branchless dispatch table intentionally unrolled\")\npub fn large_hot_loop() {}",
    },
    .{
        .code = .w0004_prefer_expect_over_allow,
        .bad_cx = "@allow(W0501, reason=\"hot dispatch table\")\npub fn dispatch() {}",
        .good_cx = "@expect(W0501, reason=\"hot dispatch table\")\npub fn dispatch() {}",
    },

    // W01xx; Lexical & Unicode Security Warnings (indices 189..198):
    .{
        .code = .w0101_redundant_escape_sequence,
        .bad_cx = "pub const TAG: str = \"core\\x\";",
        .good_cx = "pub const TAG: str = \"corex\";",
    },
    .{
        .code = .w0102_unicode_trojan_control,
        .bad_cx = "// String or comment containing invisible UAX #9 BiDi override `U+202E`.",
        .good_cx = "// Strip invisible Trojan Source control codepoints (`corex check --fix`).",
    },
    .{
        .code = .w0103_confusable_ident,
        .bad_cx = "// Identifier mixing Cyrillic `а` (`U+0430`) with Latin `dmin`.",
        .good_cx = "pub const ADMIN_ROLE: str = \"admin\";",
    },
    .{
        .code = .w0104_ambiguous_unicode_text,
        .bad_cx = "pub const QUOTE: str = “smart quotes”;",
        .good_cx = "pub const QUOTE: str = \"straight ASCII quotes\";",
    },
    .{
        .code = .w0119_useless_format_string,
        .bad_cx = "pub fn banner() { println(f\"ready\"); }",
        .good_cx = "pub fn banner() { println(\"ready\"); }",
    },
    .{
        .code = .w0120_uninterpolated_fmt_placeholder,
        .bad_cx = "pub fn log_port(port: u16, /) { println(\"listening on {port}\"); }",
        .good_cx = "pub fn log_port(port: u16, /) { println(f\"listening on {port}\"); }",
    },
    .{
        .code = .w0121_needless_raw_string_hashes,
        .bad_cx = "pub const REGEX: str = ###\"\\d+\"###;",
        .good_cx = "pub const REGEX: str = #\"\\d+\"#;",
    },
    .{
        .code = .w0122_ungrouped_numeric_literal,
        .bad_cx = "pub const TIMEOUT_NS: u64 = 1000000;",
        .good_cx = "pub const TIMEOUT_NS: u64 = 1_000_000;",
    },
    .{
        .code = .w0123_non_upper_hex_literal,
        .bad_cx = "pub const MAGIC: u32 = 0xdead_beef_u32;",
        .good_cx = "pub const MAGIC: u32 = 0xDEAD_BEEF_u32;",
    },
    .{
        .code = .w0124_line_too_long,
        .bad_cx = "// Single physical source line exceeding `[lint.settings].max-line-length` (`150` cols).",
        .good_cx = "// Run `corex fmt` to wrap code within 100 columns and docstrings within 150 columns.",
    },

    // W02xx; Casing, Idioms, Docstring Order & Import Locality (indices 199..218):
    .{
        .code = .w0201_non_canonical_identifier_case,
        .bad_cx = "pub struct packet_header { pub MaxSize: u32 }",
        .good_cx = "pub struct PacketHeader { pub max_size: u32 }",
    },
    .{
        .code = .w0202_non_idiomatic_construct,
        .bad_note = "redundant `k=k`, `{ f: f }`, outer parens, `: unit`, or 1-item `use` braces",
        .good_note = "idiomatic `k=` and `{ f }` shorthands with clean CoreX surface form",
        .custom_contract = "`W0202` normalizes redundant `k=k` call kwargs (`k=`), `{ f: f }` struct fields (`{ f }`), " ++
            "outer parens, `: unit`, and 1-item `use` braces.",
        .bad_cx = "pub fn dial(host: str, *, port: u16 = 80) {}\npub fn run(port: u16, /) { dial(\"db\", port=port); }",
        .good_cx = "pub fn dial(host: str, *, port: u16 = 80) {}\npub fn run(port: u16, /) { dial(\"db\", port=); }",
    },
    .{
        .code = .w0203_single_char_ident,
        .bad_cx = "pub fn parse_byte(s: str, /): u8 => s.as_bytes().get_copy(0) orelse 0;",
        .good_cx = "pub fn parse_byte(text: str, /): u8 => text.as_bytes().get_copy(0) orelse 0;",
    },
    .{
        .code = .w0204_shadowed_binding,
        .bad_cx = "pub fn adjust(count: u32, /): u32 { let count = count + 1; return count; }",
        .good_cx = "pub fn adjust(count: u32, /): u32 => count + 1;",
    },
    .{
        .code = .w0205_bool_predicate_naming,
        .bad_cx = "pub fn valid_header(tag: u8, /): bool => tag == 0x7F;",
        .good_cx = "pub fn is_valid_header(tag: u8, /): bool => tag == 0x7F;",
    },
    .{
        .code = .w0206_getter_prefix_noise,
        .bad_cx = "impl Packet { pub fn get_len(&self): usize => self.len; }",
        .good_cx = "impl Packet { pub fn len(&self): usize => self.len; }",
    },
    .{
        .code = .w0207_conversion_prefix_mismatch,
        .bad_cx = "impl Buffer { pub fn to_slice(&self): &[u8] => self.data.as_slice(); }",
        .good_cx = "impl Buffer { pub fn as_slice(&self): &[u8] => self.data.as_slice(); }",
    },
    .{
        .code = .w0208_redundant_literal_type,
        .bad_cx = "pub fn init_port(): u16 { let port: u16 = 8080_u16; return port; }",
        .good_cx = "pub fn init_port(): u16 => 8080_u16;",
    },
    .{
        .code = .w0209_needless_trailing_return,
        .bad_cx = "pub fn reset_count(slot: &mut u32, /) {\n    slot.* = 0;\n    return;\n}",
        .good_cx = "pub fn reset_count(slot: &mut u32, /) {\n    slot.* = 0;\n}",
    },
    .{
        .code = .w0210_manual_assign_or_swap,
        .bad_cx = "pub fn add_step(total: &mut u32, step: u32, /) { total.* = total.* + step; }",
        .good_cx = "pub fn add_step(total: &mut u32, step: u32, /) { total.* += step; }",
    },
    .{
        .code = .w0211_unit_expression_body,
        .bad_cx = "pub fn clear_slot(slot: &mut u32, /) => slot.* = 0;",
        .good_cx = "pub fn clear_slot(slot: &mut u32, /) { slot.* = 0; }",
    },
    .{
        .code = .w0212_redundant_attr_some,
        .bad_cx = "@deprecated(since=.Some(\"0.2.0\"))\npub fn old_api() {}",
        .good_cx = "@deprecated(since=\"0.2.0\")\npub fn old_api() {}",
    },
    .{
        .code = .w0213_duplicate_doc_entry,
        .bad_note = "duplicate `: port:` parameter tag in `/|` docstring",
        .good_note = "document each parameter or error variant at most once",
        .bad_cx = "/| Binds `port`.\n/|\n/| : port: TCP port.\n/| : port: Duplicate entry.\npub fn bind_port(port: u16, /) {}",
        .good_cx = "/| Binds `port`.\n/|\n/| : port: TCP port.\npub fn bind_port(port: u16, /) {}",
    },
    .{
        .code = .w0214_redundant_doc_type,
        .bad_note = "repeating `: u16` inside `/|` `: port:` tag",
        .good_note = "keep `/|` tags type-free; types render from the AST signature",
        .bad_cx = "/| Binds `port`.\n/|\n/| : port (u16): TCP port.\npub fn bind_port(port: u16, /) {}",
        .good_cx = "/| Binds `port`.\n/|\n/| : port: TCP port.\npub fn bind_port(port: u16, /) {}",
    },
    .{
        .code = .w0215_non_canonical_doc_order,
        .bad_note = "retired `/| =>` or `/| ->` return marker or out-of-order `: param:` tags",
        .good_note = "order `/|` tags as `: param:` -> `=` -> `! Variant:` -> `?` -> `unsafe:`",
        .bad_cx = "/| Parses `input`.\n/|\n/| => Decoded integer.\n/| : input: Raw slice.\npub fn parse_u32(input: str, /): u32 => 0;",
        .good_cx = "/| Parses `input`.\n/|\n/| : input: Raw slice.\n/| = Decoded integer.\npub fn parse_u32(input: str, /): u32 => 0;",
    },
    .{
        .code = .w0216_noncanonical_import_locality,
        .bad_cx = "// Inside `src/net/tcp.cx`: `use my_pkg/net/frame.Frame;` for a same-folder sibling.",
        .good_cx = "use ./frame.Frame;",
    },
    .{
        .code = .w0217_intra_package_barrel_import,
        .bad_cx = "// Importing `use ../net.Frame;` through a barrel facade inside the same package.",
        .good_cx = "use ../net/frame.Frame;",
    },
    .{
        .code = .w0218_redundant_modal_cast,
        .bad_cx = "pub fn widen(byte_val: u8, /): u32 => byte_val as% u32;",
        .good_cx = "pub fn widen(byte_val: u8, /): u32 => byte_val as u32;",
    },
    .{
        .code = .w0220_exclusive_char_range_pattern,
        .bad_cx = "pub fn is_lower(ch: u8, /): bool => match ch { b'a'..b'z' => true, _ => false };",
        .good_cx = "pub fn is_lower(ch: u8, /): bool => match ch { b'a'..=b'z' => true, _ => false };",
    },
    .{
        .code = .w0221_multiline_or_pattern_guard,
        .bad_cx = "pub fn is_matching_tag(tag: u8, ok: bool, /): bool => match tag {\n    1\n    | 2 where ok => true,\n    _ => false,\n};",
        .good_cx = "pub fn is_matching_tag(tag: u8, ok: bool, /): bool => match tag {\n    (1\n    | 2) where ok => true,\n    _ => false,\n};",
    },

    // W03xx; MIR Dataflow, Simulation & Performance Warnings (indices 219..227):
    .{
        .code = .w0308_unused_region_allocation,
        .bad_cx = "pub fn noop() { var arena = Arena.new(); arena.release(); }",
        .good_cx = "pub fn noop() {}",
    },
    .{
        .code = .w0314_unproven_bounds_access,
        .bad_cx = "// Under `--sast-strict`: `buf[idx]` without a dominating length check.",
        .good_cx = "pub fn read_at(buf: &[u8], idx: usize, /): u8 => buf.get_copy(idx) orelse 0;",
    },
    .{
        .code = .w0329_vacated_projection_panic_abort,
        .bad_cx = "// Indexing a panicking helper while mutating a non-`Copy` element via `subscript`.",
        .good_cx = "// Compute fallible/checked indices before entering the `subscript` mutation.",
    },
    .{
        .code = .w0330_ambient_dead_capability_in_dep,
        .bad_cx = "// Third-party dependency contains unreachable `extern \"C\"` / `unsafe` functions.",
        .good_cx = "// Audit dead capabilities with `corex check --caps` and `--explain-caps`.",
    },
    .{
        .code = .w0332_nondeterministic_sim_source,
        .bad_cx = "// Calling unrouted host `extern \"C\"` wall-clock or OS entropy inside `corex test --sim`.",
        .good_cx = "// Use `cx/time.Instant.now()` and `context.rng` routed through `SimWorld`.",
    },
    .{
        .code = .w0333_redundant_private_contract,
        .bad_cx = "@no_alloc @no_panic\nfn internal_add(lhs: u32, rhs: u32, /): u32 => lhs +% rhs;",
        .good_cx = "fn internal_add(lhs: u32, rhs: u32, /): u32 => lhs +% rhs;",
    },
    .{
        .code = .w0334_redundant_move_clone,
        .bad_cx = "pub fn forward(text: own String, /): String => text.clone();",
        .good_cx = "pub fn forward(text: own String, /): String => own text;",
    },
    .{
        .code = .w0335_string_concat_in_loop,
        .bad_cx = "// Repeatedly growing a `String` via formatting temporary allocations inside a loop.",
        .good_cx = "// Pre-allocate `var out = String.with_capacity(cap);` and append slices directly.",
    },
    .{
        .code = .w0336_unreachable_errdefer,
        .bad_cx = "pub fn always_ok(): u32!IoError {\n    var count = 0_u32;\n    errdefer count = 0;\n    return .Ok(count);\n}",
        .good_cx = "pub fn always_ok(): u32!IoError => .Ok(0_u32);",
    },

    // W04xx; Semantic Hygiene, Simplifications & Doc Contracts (indices 228..249):
    .{
        .code = .w0401_unreachable_pattern_arm,
        .bad_cx = "pub fn bucket(tag: u8, /): u8 => match tag { _ => 0, 1 => 1 };",
        .good_cx = "pub fn bucket(tag: u8, /): u8 => match tag { 1 => 1, _ => 0 };",
    },
    .{
        .code = .w0402_unused_binding,
        .bad_cx = "pub fn constant_one(unused_arg: u32, /): u32 => 1;",
        .good_cx = "pub fn constant_one(_unused_arg: u32, /): u32 => 1;",
    },
    .{
        .code = .w0403_deprecated_symbol,
        .bad_cx = "// Calling a function marked `@deprecated(note=\"use write_atomic\")`.",
        .good_cx = "// Migrate to the suggested replacement API or run `corex upgrade`.",
    },
    .{
        .code = .w0404_unused_import,
        .bad_note = "`Path` is imported in `use` header but never referenced",
        .good_note = "keep only referenced symbols (`corex check --fix` prunes automatically)",
        .bad_cx = "use cx/path.{Path, PathBuf};\npub fn make_buf(): PathBuf => PathBuf.new();",
        .good_cx = "use cx/path.PathBuf;\npub fn make_buf(): PathBuf => PathBuf.new();",
    },
    .{
        .code = .w0405_unused_mut_binding,
        .bad_note = "`var count` is never reassigned or `&mut`-borrowed",
        .good_note = "declare immutable bindings with `let`",
        .bad_cx = "pub fn next_seq(base: u32, /): u32 {\n    var count = base + 1;\n    return count;\n}",
        .good_cx = "pub fn next_seq(base: u32, /): u32 => base + 1;",
    },
    .{
        .code = .w0406_unused_pkg_visibility,
        .bad_cx = "pub(pkg) fn local_only_helper(): u32 => 7;",
        .good_cx = "fn local_only_helper(): u32 => 7;",
    },
    .{
        .code = .w0407_needless_bool_branch,
        .bad_cx = "pub fn is_zero(val: u32, /): bool => if val == 0 => true else false;",
        .good_cx = "pub fn is_zero(val: u32, /): bool => val == 0;",
    },
    .{
        .code = .w0408_collapsible_if,
        .bad_cx = "pub fn maybe_log(is_ready: bool, is_verbose: bool, /) { " ++
            "if is_ready { if is_verbose { println(\"ok\"); } } }",
        .good_cx = "pub fn maybe_log(is_ready: bool, is_verbose: bool, /) { " ++
            "if is_ready and is_verbose { println(\"ok\"); } }",
    },
    .{
        .code = .w0409_simplifiable_match,
        .bad_cx = "pub fn on_some(opt: u32?, /) { match opt { .Some(val) => println(f\"{val}\"), _ => {} } }",
        .good_cx = "pub fn on_some(opt: u32?, /) { if opt is .Some(val) { println(f\"{val}\"); } }",
    },
    .{
        .code = .w0410_manual_orelse_or_try,
        .bad_cx = "pub fn unwrap_zero(opt: u32?, /): u32 => match opt { .Some(val) => val, .None => 0 };",
        .good_cx = "pub fn unwrap_zero(opt: u32?, /): u32 => opt orelse 0;",
    },
    .{
        .code = .w0411_single_use_temp,
        .bad_cx = "pub fn double_inc(val: u32, /): u32 {\n    let out = val * 2 + 1;\n    return out;\n}",
        .good_cx = "pub fn double_inc(val: u32, /): u32 => val * 2 + 1;",
    },
    .{
        .code = .w0412_clone_on_copy,
        .bad_cx = "pub fn copy_u32(val: u32, /): u32 => val.clone();",
        .good_cx = "pub fn copy_u32(val: u32, /): u32 => val;",
    },
    .{
        .code = .w0413_trivially_copy_pass_by_ref,
        .bad_cx = "pub fn add_port(port: &u16, offset: u16, /): u16 => port.* +% offset;",
        .good_cx = "pub fn add_port(port: u16, offset: u16, /): u16 => port +% offset;",
    },
    .{
        .code = .w0414_identical_operands,
        .bad_cx = "pub fn has_changed(prev: u32, _curr: u32, /): bool => prev != prev;",
        .good_cx = "pub fn has_changed(prev: u32, curr: u32, /): bool => prev != curr;",
    },
    .{
        .code = .w0415_unknown_doc_param,
        .bad_note = "`: wrong_name:` does not match parameter `limit`",
        .good_note = "match `: param:` names exactly to the declaration signature",
        .bad_cx = "/| Caps throughput.\n/|\n/| : wrong_name: Byte ceiling.\npub fn set_cap(limit: usize, /) { _ = limit; }",
        .good_cx = "/| Caps throughput.\n/|\n/| : limit: Byte ceiling.\npub fn set_cap(limit: usize, /) { _ = limit; }",
    },
    .{
        .code = .w0416_partial_doc_params,
        .bad_note = "documents `: host:` while omitting required `: port:`",
        .good_note = "document all non-`self` value parameters once any `: param:` is present",
        .bad_cx = "/| Connects to peer.\n/|\n/| : host: Peer hostname.\npub fn dial(host: str, port: u16, /) { _ = (host, port); }",
        .good_cx = "/| Connects to peer.\n/|\n" ++
            "/| : host: Peer hostname.\n" ++
            "/| : port: Peer TCP port.\n" ++
            "pub fn dial(host: str, port: u16, /) { _ = (host, port); }",
    },
    .{
        .code = .w0417_invalid_doc_marker,
        .bad_note = "`/| ! Err:` on an infallible function or `: field:` on a `struct` header",
        .good_note = "use only sigils matching the item kind and return type",
        .bad_cx = "/| Point in 2D space.\n/|\n/| : x: Horizontal coordinate.\npub struct Point { pub x: i32 }",
        .good_cx = "/| Point in 2D space.\npub struct Point {\n    /| Horizontal coordinate.\n    pub x: i32,\n}",
    },
    .{
        .code = .w0418_unknown_doc_error_variant,
        .bad_note = "`! Timeout:` is not a variant of `ParseErr`",
        .good_note = "reference actual variants of the returned error `enum`",
        .bad_cx = "pub enum ParseErr { Empty }\n" ++
            "/| Parses tag.\n/|\n/| ! Timeout: Never returned.\n" ++
            "pub fn parse_tag(text: str, /): u8!ParseErr => if text.is_empty() => .Err(.Empty) else .Ok(1);",
        .good_cx = "pub enum ParseErr { Empty }\n" ++
            "/| Parses tag.\n/|\n/| ! Empty: `text` is empty.\n" ++
            "pub fn parse_tag(text: str, /): u8!ParseErr => if text.is_empty() => .Err(.Empty) else .Ok(1);",
    },
    .{
        .code = .w0419_unsorted_doc_error_variants,
        .bad_note = "`! Overflow:` precedes `! Empty:` contrary to `enum ParseErr` order",
        .good_note = "sort `! Variant:` entries in `enum` declaration order",
        .bad_cx = "pub enum ParseErr { Empty, Overflow }\n" ++
            "/| Parses byte.\n/|\n/| ! Overflow: Too large.\n/| ! Empty: Empty input.\n" ++
            "pub fn parse_b(text: str, /): u8!ParseErr => if text.is_empty() => .Err(.Empty) else .Ok(0);",
        .good_cx = "pub enum ParseErr { Empty, Overflow }\n" ++
            "/| Parses byte.\n/|\n/| ! Empty: Empty input.\n/| ! Overflow: Too large.\n" ++
            "pub fn parse_b(text: str, /): u8!ParseErr => if text.is_empty() => .Err(.Empty) else .Ok(0);",
    },
    .{
        .code = .w0420_missing_unsafe_doc,
        .bad_note = "`pub unsafe fn` lacks mandatory `/| unsafe:` precondition tag",
        .good_note = "document caller safety invariants with `/| unsafe:`",
        .bad_cx = "/| Reads one word from `ptr`.\npub unsafe fn read_word(ptr: *u64, /): u64 => ptr.*;",
        .good_cx = "/| Reads one word from `ptr`.\n/|\n" ++
            "/| unsafe: `ptr` must be non-null and 8-byte aligned.\n" ++
            "pub unsafe fn read_word(ptr: *u64, /): u64 => ptr.*;",
    },
    .{
        .code = .w0421_broken_doc_link,
        .bad_note = "`[NonExistentType]` does not resolve in scope",
        .good_note = "link to valid in-scope `[SymbolPath]` targets",
        .bad_cx = "/| Constructs a [NonExistentType] counter.\npub struct Counter { pub val: u32 }",
        .good_cx = "/| Constructs a [Counter] instance.\npub struct Counter { pub val: u32 }",
    },
    .{
        .code = .w0422_redundant_bit_field_subwidth,
        .bad_cx = "pub bit_field PacketWord: u16 { pub kind: u8[8], pub flags: u8[8] }",
        .good_cx = "pub bit_field PacketWord: u16 { pub kind: u8, pub flags: u8 }",
    },

    // W05xx; MIR Optimizer Cost Warnings (index 250):
    .{
        .code = .w0501_inlining_budget_exceeded,
        .bad_cx = "@inline\npub fn huge_parser_table() {\n    // Body exceeds MIR inlining instruction budget.\n}",
        .good_cx = "pub fn huge_parser_table() {\n    // Let MIR cost model outline cold or large bodies.\n}",
    },
};

// -------------------------------------- INTERNALS --------------------------------------

/// Estimates the calibrated `o200k_base` / `cl100k_base` BPE token count of `text` (`~3.4` bytes/token + punctuation splits).
fn estimateCalibratedBpeTokens(text: []const u8) usize {
    if (text.len == 0) return 0;
    var word_bytes: usize = 0;
    var punct_tokens: usize = 0;
    for (text) |byte_val| {
        if (std.ascii.isAlphanumeric(byte_val) or byte_val == '_' or byte_val >= 0x80) {
            word_bytes += 1;
        } else if (byte_val != ' ') {
            punct_tokens += 1;
        }
    }
    return ((word_bytes + 3) / 4) + ((punct_tokens + 1) / 2);
}

/// Appends word-wrapped slices of `paragraph` (`<= max_cols` visible columns per line) into `out_lines`.
fn wrapParagraphIntoLines(
    paragraph: []const u8,
    max_cols: usize,
    out_lines: *[64][]const u8,
    line_count: *usize,
) void {
    var remaining = std.mem.trim(u8, paragraph, " \t\r");
    if (remaining.len == 0) {
        if (line_count.* < out_lines.len) {
            out_lines[line_count.*] = "";
            line_count.* += 1;
        }
        return;
    }

    while (remaining.len > 0 and line_count.* < out_lines.len) {
        if (style.measureVisibleWidth(remaining) <= max_cols) {
            out_lines[line_count.*] = remaining;
            line_count.* += 1;
            break;
        }

        var best_split: usize = 0;
        var byte_cursor: usize = 0;
        var cols_so_far: usize = 0;
        while (byte_cursor < remaining.len) {
            const seq_len = std.unicode.utf8ByteSequenceLength(remaining[byte_cursor]) catch 1;
            const next_cursor = @min(remaining.len, byte_cursor + seq_len);
            if (cols_so_far + 1 > max_cols) break;
            cols_so_far += 1;
            if (remaining[byte_cursor] == ' ') {
                best_split = byte_cursor;
            }
            byte_cursor = next_cursor;
        }

        if (best_split == 0) {
            best_split = @max(byte_cursor, 1);
        }
        out_lines[line_count.*] = std.mem.trimEnd(u8, remaining[0..best_split], " ");
        line_count.* += 1;
        remaining = std.mem.trimStart(u8, remaining[best_split..], " ");
    }
}

/// Writes a single padded card row (`│ <text>   │\n`) with optional semantic styling on a leading status glyph.
fn writeCardBodyRow(
    style_config: StyleConfig,
    writer: *std.Io.Writer,
    inner_width: usize,
    lead_glyph_opt: ?struct { glyph: []const u8, role: style.StyleRole },
    body_text: []const u8,
    code_indent_spaces: usize,
) std.Io.Writer.Error!void {
    try style_config.writeStyled(writer, .dim, Glyphs.VERTICAL);
    try writer.writeByte(' ');

    var used_cols: usize = 0;
    if (code_indent_spaces > 0) {
        try writer.splatByteAll(' ', code_indent_spaces);
        used_cols += code_indent_spaces;
    }
    if (lead_glyph_opt) |lead_spec| {
        try style_config.writeStyled(writer, lead_spec.role, lead_spec.glyph);
        try writer.writeByte(' ');
        used_cols += style.measureVisibleWidth(lead_spec.glyph) + 1;
        try style_config.writeStyled(writer, .bold, body_text);
        used_cols += style.measureVisibleWidth(body_text);
    } else {
        try writer.writeAll(body_text);
        used_cols += style.measureVisibleWidth(body_text);
    }

    try writer.splatByteAll(' ', (inner_width -| used_cols) + 1);
    try style_config.writeStyled(writer, .dim, Glyphs.VERTICAL);
    try writer.writeByte('\n');
}

comptime {
    @setEvalBranchQuota(4_000_000);
    std.debug.assert(EXPLAIN_CARDS.len == diag.DIAGNOSTIC_CATALOG.len);
    const banned_internal_tags = [_][]const u8{ "DR-", "SW-", "ADR-", "RDG-", "STD-", "UR-" };
    for (EXPLAIN_CARDS, 0..) |card_spec, idx| {
        std.debug.assert(card_spec.code.asInt() == idx);
        std.debug.assert(card_spec.bad_cx.len > 0);
        std.debug.assert(card_spec.good_cx.len > 0);
        std.debug.assert(!std.mem.eql(u8, card_spec.bad_cx, card_spec.good_cx));

        const descriptor = diag.DIAGNOSTIC_CATALOG[idx];
        const eff_title = card_spec.custom_title orelse descriptor.title;
        const eff_contract = card_spec.custom_contract orelse descriptor.explanation;
        const eff_bad_note = card_spec.bad_note orelse "";
        const eff_good_note = card_spec.good_note orelse "";

        for ([_][]const u8{
            eff_title,
            eff_contract,
            eff_bad_note,
            eff_good_note,
            card_spec.bad_cx,
            card_spec.good_cx,
        }) |checked_text| {
            std.debug.assert(!style.hasBannedEmoji(checked_text));
            std.debug.assert(std.mem.indexOf(u8, checked_text, "\xE2\x80\x94") == null);
            std.debug.assert(std.mem.indexOf(u8, checked_text, "...") == null);
        }
        for ([_][]const u8{
            card_spec.custom_title orelse "",
            card_spec.custom_contract orelse "",
            eff_bad_note,
            eff_good_note,
            card_spec.bad_cx,
            card_spec.good_cx,
        }) |card_owned_text| {
            for (banned_internal_tags) |banned_tag| {
                std.debug.assert(std.mem.indexOf(u8, card_owned_text, banned_tag) == null);
            }
        }
        std.debug.assert(std.mem.indexOfScalar(u8, card_spec.bad_cx, '\t') == null);
        std.debug.assert(std.mem.indexOfScalar(u8, card_spec.good_cx, '\t') == null);

        const total_tokens = estimateCalibratedBpeTokens(eff_title) +
            estimateCalibratedBpeTokens(eff_contract) +
            estimateCalibratedBpeTokens(eff_bad_note) +
            estimateCalibratedBpeTokens(eff_good_note) +
            estimateCalibratedBpeTokens(card_spec.bad_cx) +
            estimateCalibratedBpeTokens(card_spec.good_cx) + 24;
        std.debug.assert(total_tokens <= MAX_EXPLAIN_CARD_BPE_TOKENS);
    }
}

// ------------------------------------- PUBLIC API --------------------------------------

/// Returns the `ExplainCardView` for `code` in $O(1)$ time.
pub fn getExplainCard(code: DiagnosticCode) ExplainCardView {
    const spec = EXPLAIN_CARDS[code.asInt()];
    const descriptor = code.asDescriptor();
    return .{
        .code = code,
        .title = spec.custom_title orelse descriptor.title,
        .contract = spec.custom_contract orelse descriptor.explanation,
        .bad_note = spec.bad_note,
        .good_note = spec.good_note,
        .bad_cx = spec.bad_cx,
        .good_cx = spec.good_cx,
    };
}

/// Resolves `"E0321"`, `"W0405"`, `"unused-mut-binding"`, or `"W0405/unused-mut-binding"` to its `DiagnosticCode`.
pub fn resolveExplainSelector(raw_selector: []const u8) ?DiagnosticCode {
    return diag.resolveDiagnosticCodeSelector(raw_selector);
}

/// Looks up an `ExplainCardView` by diagnostic code string, lint slug, or combined `"W0xxx/slug"`.
pub fn lookupExplainCard(raw_selector: []const u8) ?ExplainCardView {
    return getExplainCard(resolveExplainSelector(raw_selector) orelse return null);
}

/// Computes the top Jaro–Winkler match (`>= 0.78`) across all 251 diagnostic codes and 64 lint slugs (`0` heap allocs).
pub fn suggestClosestExplainSelector(raw_selector: []const u8) ?[]const u8 {
    const trimmed = std.mem.trim(u8, raw_selector, " \t\r\n");
    if (trimmed.len == 0 or trimmed.len > 64) return null;

    // Strip optional `W0xxx/` prefix if user typed a partial combined selector:
    const query_tail = if (std.mem.indexOfScalar(u8, trimmed, '/')) |slash_pos|
        (if (slash_pos + 1 < trimmed.len) trimmed[slash_pos + 1 ..] else trimmed[0..slash_pos])
    else
        trimmed;

    var upper_buf: [64]u8 = undefined;
    var slug_buf: [64]u8 = undefined;
    for (trimmed, 0..) |ch_byte, i| {
        upper_buf[i] = std.ascii.toUpper(ch_byte);
    }
    for (query_tail, 0..) |ch_byte, i| {
        slug_buf[i] = if (ch_byte == '_') '-' else std.ascii.toLower(ch_byte);
    }
    const norm_upper = upper_buf[0..trimmed.len];
    const norm_slug = slug_buf[0..query_tail.len];

    var best_score: f64 = 0.0;
    var best_match: ?[]const u8 = null;

    for (diag.DIAGNOSTIC_CATALOG) |descriptor| {
        const code_score = diag.jaroWinklerSimilarity(norm_upper, descriptor.code_str);
        if (code_score >= EXPLAIN_SUGGESTION_MIN_SCORE and (best_match == null or code_score > best_score)) {
            best_score = code_score;
            best_match = descriptor.code_str;
        }
    }
    for (diag.DIAGNOSTIC_LINT_CATALOG) |lint_meta| {
        const slug_score = diag.jaroWinklerSimilarity(norm_slug, lint_meta.slug);
        if (slug_score >= EXPLAIN_SUGGESTION_MIN_SCORE and (best_match == null or slug_score > best_score)) {
            best_score = slug_score;
            best_match = lint_meta.slug;
        }
    }
    return best_match;
}

/// Emits an actionable `E0019` diagnostic with a Jaro–Winkler typo suggestion when `--explain` lookup fails.
pub fn emitUnknownExplainSelectorDiagnostic(
    sink: *DiagnosticSink,
    raw_selector: []const u8,
) !void {
    const trimmed = std.mem.trim(u8, raw_selector, " \t\r\n");
    var msg_buf: [192]u8 = undefined;
    const message = std.fmt.bufPrint(
        &msg_buf,
        "unknown diagnostic code or lint rule selector `{s}` passed to `--explain`",
        .{trimmed},
    ) catch "unknown diagnostic code or lint rule selector passed to `--explain`";

    var help_buf: [192]u8 = undefined;
    const help_note: []const u8 = if (suggestClosestExplainSelector(trimmed)) |closest_match|
        (std.fmt.bufPrint(
            &help_buf,
            "help: did you mean `{s}`?",
            .{closest_match},
        ) catch "help: pass a valid code (`E0321`) or lint slug (`unused-mut-binding`)")
    else
        "help: pass a valid diagnostic code (e.g., `E0321`) or lint rule slug (e.g., `unused-mut-binding`)";

    try sink.emit(.{
        .code = .e0019_invalid_lint_rule_or_glob,
        .severity = .err,
        .message = message,
        .notes = &.{help_note},
    });
}

/// Renders the `--explain` card for `code` in machine JSON (`json`/`ndjson`/`sarif`) or rounded Unicode box (`pretty`).
pub fn renderExplainCard(
    writer: *std.Io.Writer,
    code: DiagnosticCode,
    format: CliDiagFormat,
    style_config: StyleConfig,
) std.Io.Writer.Error!void {
    const card = getExplainCard(code);

    // [1] Machine-readable JSON / SARIF modes (`--format=json`, `--format=ndjson`, or `--format=sarif`):
    if (format == .json or format == .ndjson) {
        try writer.writeAll("{\"v\":1,\"code\":\"");
        try writer.writeAll(code.asCodeStr());
        if (code.asLintRuleId()) |rule_id| {
            try writer.writeByte('/');
            try writer.writeAll(rule_id.asSlug());
        }
        try writer.writeAll("\",\"title\":");
        try json_renderer.writeJsonString(writer, card.title);
        try writer.writeAll(",\"severity\":\"");
        try writer.writeAll(if (code.defaultSeverity() == .err) "error" else "warn");
        try writer.writeAll("\",\"contract\":");
        try json_renderer.writeJsonString(writer, card.contract);
        try writer.writeAll(",\"bad_cx\":");
        try json_renderer.writeJsonString(writer, card.bad_cx);
        try writer.writeAll(",\"good_cx\":");
        try json_renderer.writeJsonString(writer, card.good_cx);
        try writer.writeAll("}\n");
        return;
    } else if (format == .sarif) {
        try writer.writeAll("{\"$schema\":");
        try json_renderer.writeJsonString(writer, json_renderer.SARIF_2_1_0_SCHEMA_URI);
        try writer.writeAll(
            ",\"version\":\"2.1.0\",\"runs\":[{\"tool\":{\"driver\":{\"name\":\"corex\"," ++
                "\"informationUri\":\"https://corex-lang.org\",\"rules\":[{\"id\":\"",
        );
        try writer.writeAll(code.asCodeStr());
        if (code.asLintRuleId()) |rule_id| {
            try writer.writeByte('/');
            try writer.writeAll(rule_id.asSlug());
        }
        try writer.writeAll("\",\"shortDescription\":{\"text\":");
        try json_renderer.writeJsonString(writer, card.title);
        try writer.writeAll("},\"fullDescription\":{\"text\":");
        try json_renderer.writeJsonString(writer, card.contract);
        try writer.writeAll("},\"defaultConfiguration\":{\"level\":\"");
        try writer.writeAll(if (code.defaultSeverity() == .err) "error" else "warning");
        try writer.writeAll("\"}}]}},\"results\":[]}]}\n");
        return;
    }

    // [2] Human-readable monochrome/ANSI rounded Unicode card (`DR-28` §2.1):
    var header_buf: [256]u8 = undefined;
    const header_title = if (code.asLintRuleId()) |rule_id|
        (std.fmt.bufPrint(
            &header_buf,
            "{s}/{s} · {s}",
            .{ code.asCodeStr(), rule_id.asSlug(), card.title },
        ) catch card.title)
    else
        (std.fmt.bufPrint(
            &header_buf,
            "{s} · {s}",
            .{ code.asCodeStr(), card.title },
        ) catch card.title);

    var bad_hdr_buf: [192]u8 = undefined;
    const bad_label = if (card.bad_note) |note_str|
        (std.fmt.bufPrint(&bad_hdr_buf, "Violating `.cx` ({s}):", .{note_str}) catch "Violating `.cx`:")
    else
        "Violating `.cx`:";

    var good_hdr_buf: [192]u8 = undefined;
    const good_label = if (card.good_note) |note_str|
        (std.fmt.bufPrint(&good_hdr_buf, "Canonical `.cx` Rewrite ({s}):", .{note_str}) catch "Canonical `.cx` Rewrite:")
    else
        "Canonical `.cx` Rewrite:";

    var wrapped_contract: [64][]const u8 = undefined;
    var contract_line_count: usize = 0;
    var para_iter = std.mem.splitScalar(u8, card.contract, '\n');
    while (para_iter.next()) |para_slice| {
        wrapParagraphIntoLines(para_slice, MAX_CARD_PROSE_COLS, &wrapped_contract, &contract_line_count);
    }

    // Measure maximum inner visible column width across title, contract, and exemplar lines:
    const title_cols = style.measureVisibleWidth(header_title);
    var inner_width: usize = title_cols + 3;
    for (wrapped_contract[0..contract_line_count]) |prose_line| {
        inner_width = @max(inner_width, style.measureVisibleWidth(prose_line));
    }
    inner_width = @max(inner_width, 2 + style.measureVisibleWidth(bad_label));
    inner_width = @max(inner_width, 2 + style.measureVisibleWidth(good_label));

    var bad_lines_iter = std.mem.splitScalar(u8, card.bad_cx, '\n');
    while (bad_lines_iter.next()) |code_line| {
        inner_width = @max(inner_width, 2 + style.measureVisibleWidth(code_line));
    }
    var good_lines_iter = std.mem.splitScalar(u8, card.good_cx, '\n');
    while (good_lines_iter.next()) |code_line| {
        inner_width = @max(inner_width, 2 + style.measureVisibleWidth(code_line));
    }

    // Emit top border (`╭─ E0321 · Title ────╮`):
    try style_config.writeStyled(writer, .dim, Glyphs.TOP_LEFT);
    try style_config.writeStyled(writer, .dim, Glyphs.HORIZONTAL);
    try writer.writeByte(' ');
    try style_config.writeStyled(writer, .bold, header_title);
    try writer.writeByte(' ');
    try style_config.writeRepeated(
        writer,
        .dim,
        Glyphs.HORIZONTAL,
        (inner_width -| (title_cols + 2)) + 1,
    );
    try style_config.writeStyled(writer, .dim, Glyphs.TOP_RIGHT);
    try writer.writeByte('\n');

    // Emit contract prose rows:
    for (wrapped_contract[0..contract_line_count]) |prose_line| {
        try writeCardBodyRow(style_config, writer, inner_width, null, prose_line, 0);
    }

    // Emit horizontal section divider (`├────────┤`):
    try style_config.writeStyled(writer, .dim, Glyphs.T_RIGHT);
    try style_config.writeRepeated(writer, .dim, Glyphs.HORIZONTAL, inner_width + 2);
    try style_config.writeStyled(writer, .dim, Glyphs.T_LEFT);
    try writer.writeByte('\n');

    // Emit `✗ Violating .cx` block, blank separator row, and `✓ Canonical .cx Rewrite` block:
    try writeCardBodyRow(
        style_config,
        writer,
        inner_width,
        .{ .glyph = Glyphs.FAILURE, .role = .err },
        bad_label,
        0,
    );
    var emit_bad_iter = std.mem.splitScalar(u8, card.bad_cx, '\n');
    while (emit_bad_iter.next()) |code_line| {
        try writeCardBodyRow(style_config, writer, inner_width, null, code_line, 2);
    }

    try writeCardBodyRow(style_config, writer, inner_width, null, "", 0);

    try writeCardBodyRow(
        style_config,
        writer,
        inner_width,
        .{ .glyph = Glyphs.SUCCESS, .role = .success },
        good_label,
        0,
    );
    var emit_good_iter = std.mem.splitScalar(u8, card.good_cx, '\n');
    while (emit_good_iter.next()) |code_line| {
        try writeCardBodyRow(style_config, writer, inner_width, null, code_line, 2);
    }

    // Emit bottom border (`╰────────╯`):
    try style_config.writeStyled(writer, .dim, Glyphs.BOTTOM_LEFT);
    try style_config.writeRepeated(writer, .dim, Glyphs.HORIZONTAL, inner_width + 2);
    try style_config.writeStyled(writer, .dim, Glyphs.BOTTOM_RIGHT);
    try writer.writeByte('\n');
}

// ---------------------------------------- TESTS ----------------------------------------

test "test_explain_cards_complete_251_coverage_tty_json_and_typo_hints" {
    try std.testing.expectEqual(@as(usize, 251), EXPLAIN_CARDS.len);

    // [1] Verify selector lookup across code, slug, and combined `W0xxx/slug`:
    try std.testing.expectEqual(
        DiagnosticCode.e0321_no_panic_contract_violation,
        resolveExplainSelector("E0321").?,
    );
    try std.testing.expectEqual(
        DiagnosticCode.w0405_unused_mut_binding,
        resolveExplainSelector("W0405").?,
    );
    try std.testing.expectEqual(
        DiagnosticCode.w0405_unused_mut_binding,
        resolveExplainSelector("unused-mut-binding").?,
    );
    try std.testing.expectEqual(
        DiagnosticCode.w0405_unused_mut_binding,
        resolveExplainSelector("W0405/unused-mut-binding").?,
    );
    try std.testing.expectEqual(
        DiagnosticCode.e0021_unknown_doc_symbol,
        resolveExplainSelector("E0021").?,
    );
    try std.testing.expectEqual(
        DiagnosticCode.e0022_invalid_cli_output_format,
        resolveExplainSelector("E0022").?,
    );

    // [2] Verify every single one of the 251 cards renders cleanly in both TTY and valid JSON:
    for (diag.DIAGNOSTIC_CATALOG) |descriptor| {
        var tty_buf: [8192]u8 = undefined;
        var tty_writer = std.Io.Writer.fixed(&tty_buf);
        try renderExplainCard(&tty_writer, descriptor.code, .pretty, StyleConfig.MONOCHROME);
        const tty_out = tty_writer.buffered();
        try std.testing.expect(std.mem.startsWith(u8, tty_out, "╭─ "));
        try std.testing.expect(std.mem.indexOf(u8, tty_out, "✗ Violating `.cx`") != null);
        try std.testing.expect(std.mem.indexOf(u8, tty_out, "✓ Canonical `.cx` Rewrite") != null);
        try std.testing.expect(!style.hasBannedEmoji(tty_out));

        var json_buf: [8192]u8 = undefined;
        var json_writer = std.Io.Writer.fixed(&json_buf);
        try renderExplainCard(&json_writer, descriptor.code, .json, StyleConfig.MONOCHROME);
        var parsed_json = try std.json.parseFromSlice(
            std.json.Value,
            std.testing.allocator,
            json_writer.buffered(),
            .{},
        );
        defer parsed_json.deinit();
        try std.testing.expectEqual(@as(i64, 1), parsed_json.value.object.get("v").?.integer);

        var sarif_buf: [8192]u8 = undefined;
        var sarif_writer = std.Io.Writer.fixed(&sarif_buf);
        try renderExplainCard(&sarif_writer, descriptor.code, .sarif, StyleConfig.MONOCHROME);
        var parsed_sarif = try std.json.parseFromSlice(
            std.json.Value,
            std.testing.allocator,
            sarif_writer.buffered(),
            .{},
        );
        defer parsed_sarif.deinit();
        try std.testing.expectEqualStrings("2.1.0", parsed_sarif.value.object.get("version").?.string);
    }

    // [3] Verify `E0321` matches `DR-28` §2.1 `first_byte` exemplar:
    var e0321_buf: [4096]u8 = undefined;
    var e0321_writer = std.Io.Writer.fixed(&e0321_buf);
    try renderExplainCard(&e0321_writer, .e0321_no_panic_contract_violation, .pretty, StyleConfig.MONOCHROME);
    try std.testing.expect(
        std.mem.indexOf(u8, e0321_writer.buffered(), "buf.get_copy(0) orelse 0_u8") != null,
    );

    // [4] Verify Jaro–Winkler typo suggestions (`>= 0.78`) and `E0019` emission:
    try std.testing.expectEqualStrings("E0321", suggestClosestExplainSelector("e0321").?);
    try std.testing.expectEqualStrings(
        "unused-mut-binding",
        suggestClosestExplainSelector("unused-mut-bindng").?,
    );

    var err_sink = DiagnosticSink.init(std.testing.allocator);
    defer err_sink.deinit();
    try emitUnknownExplainSelectorDiagnostic(&err_sink, "unused-mut-bindng");
    try std.testing.expectEqual(@as(u32, 1), err_sink.error_count);
    try std.testing.expectEqual(
        DiagnosticCode.e0019_invalid_lint_rule_or_glob,
        err_sink.asSlice()[0].code,
    );
}
