//! Zero-Legacy Automated Source Upgrade Rule Catalog (`DR-14`, `DR-21`–`DR-24`, `DR-26`, & `DR-29`–`DR-32`)
//!
//! Defines the strongly typed rule identifiers, four-tier rewrite engine classifications, and static
//! metadata catalog (`UPGRADE_RULE_CATALOG`) governing `corex upgrade` across all `UpgradeRuleId` rules.
//!
//! Enforces CoreX's Zero-Legacy Firewall (`AGENTS.md` §2): retired surface syntax and stdlib APIs are
//! migrated exclusively through deterministic workspace-layout, token, lossless CST, and `TypeId`-aware
//! semantic rewrites rather than carrying backward-compatibility branches inside the active compiler.

const std = @import("std");
const diagnostic = @import("diag/diagnostic.zig");

const DiagnosticCode = diagnostic.DiagnosticCode;
const EditPriority = diagnostic.EditPriority;
const FixApplicability = diagnostic.FixApplicability;

// ---------------------------------------- TYPES ----------------------------------------

// ---------------------- Upgrade Taxonomy ----------------------

/// Four-tier execution stage in the `corex upgrade` rewrite pipeline (`DR-14` §2.2 & `DR-30` §4.2).
pub const UpgradeEngineTier = enum(u8) {
    /// Tier 0 workspace & filesystem module relocation pass (`UR-30-00`).
    tier0_workspace_layout = 0,
    /// Tier 1 raw `TokenBuffer` / `DocAst` pre-parse lexical canonicalization shim (`UR-21-00`, `UR-22-00`, `UR-23-00`, `UR-29-02`).
    tier1_token_shim = 1,
    /// Tier 2 lossless `LosslessCstArena` + `AstArena` structural pattern rewriter.
    tier2_cst_pattern = 2,
    /// Tier 3 `CompilerDb` `DefMap`- and `TypeId`-aware semantic modernizer.
    tier3_semantic_modernizer = 3,

    /// Returns the numeric zero-based tier index (`0`–`3`) of `self`.
    pub inline fn asNumber(self: UpgradeEngineTier) u8 {
        return @backingInt(self);
    }

    /// Returns the canonical human-readable tier label for CLI tables and `--explain` cards.
    pub inline fn asLabel(self: UpgradeEngineTier) []const u8 {
        return switch (self) {
            .tier0_workspace_layout => "Tier 0 Workspace Layout",
            .tier1_token_shim => "Tier 1 Token Shim",
            .tier2_cst_pattern => "Tier 2 CST Pattern",
            .tier3_semantic_modernizer => "Tier 3 Semantic Modernizer",
        };
    }

    /// Returns `true` if `self` requires `CompilerDb` semantic `DefMap` or `TypeId` resolution.
    pub inline fn isSemantic(self: UpgradeEngineTier) bool {
        return self == .tier3_semantic_modernizer;
    }
};

/// Language specification wave introducing a `corex upgrade` migration rule.
pub const UpgradeWave = enum(u8) {
    /// Phase 7.5 Language Ergonomics, Expressivity & Orthogonality Elevation (`DR-21`).
    dr21_phase75 = 21,
    /// Phase 7.6 Canonical Syntax Consolidation & Expressivity Elevation (`DR-22`).
    dr22_phase76 = 22,
    /// Phase 10.6 Syntactic Orthogonality, Doc-Comment Canonicalization & Zero-Legacy Purity (`DR-23`).
    dr23_phase106 = 23,
    /// Phase 11.1b Aesthetic Purity, Comment/Quote Orthogonality & Ceremony Reduction (`DR-24`).
    dr24_phase111b = 24,
    /// Phase 11.4a Final Pre-Self-Hosting Surface Grammar, Multi-Target Impl & Overflow Assignment Lock (`DR-26`).
    dr26_phase114a = 26,
    /// Phase 11.4a Universal `:` Return-Type Syntax, Co-Designed Closures & `->` Retirement (`DR-29`).
    dr29_phase114a = 29,
    /// Phase 11.4a Strict `1 File == 1 Module` Topology & Dual-Axis `/` + `.` Imports (`DR-30`).
    dr30_phase114a = 30,
    /// Phase 11.4a `@soa` Layout Modifier & `#soa` Token Retirement (`DR-31`).
    dr31_phase114a = 31,
    /// Phase 11.4a Symmetric `^label` Control Flow, `:=` Sub-Patterns, `where` Guards & `|>` Retirement (`DR-32`).
    dr32_phase114a = 32,

    /// Returns the canonical research specification identifier (`"DR-21"`–`"DR-32"`).
    pub inline fn asSpecCode(self: UpgradeWave) []const u8 {
        return switch (self) {
            .dr21_phase75 => "DR-21",
            .dr22_phase76 => "DR-22",
            .dr23_phase106 => "DR-23",
            .dr24_phase111b => "DR-24",
            .dr26_phase114a => "DR-26",
            .dr29_phase114a => "DR-29",
            .dr30_phase114a => "DR-30",
            .dr31_phase114a => "DR-31",
            .dr32_phase114a => "DR-32",
        };
    }
};

/// Contiguous 1-byte identifier for every canonical `corex upgrade` rule (`0..48`).
pub const UpgradeRuleId = enum(u8) {
    /// `UR-21-00`: Rewrites `::` path separators to `.` and root `std` module paths to `cx`.
    ur_21_00_path_coloncolon_and_std_root = 0,
    /// `UR-21-01`: Rewrites `if let $pat = $scrut $then` to `if $scrut is $pat $then`.
    ur_21_01_if_let_to_is_condition = 1,
    /// `UR-21-02`: Rewrites `while let $pat = $scrut $body` to `while $scrut is $pat $body`.
    ur_21_02_while_let_to_is_condition = 2,
    /// `UR-21-03`: Rewrites diverging `let .Some($id) = $expr else { $div; };` guards to `orelse`.
    ur_21_03_let_some_else_to_orelse = 3,
    /// `UR-21-04`: Lifts type-level generic arguments from `Type.fn[T](…)` to `Type[T].fn(…)`.
    ur_21_04_type_level_generic_args = 4,
    /// `UR-21-05`: Rewrites `$opt.unwrap_or($def)` and `$opt.unwrap()` to `orelse`.
    ur_21_05_option_unwrap_to_orelse = 5,
    /// `UR-21-06`: Rewrites `cx.mem.with_arena(&mut $arena, || $blk)` to `with context.allocator`.
    ur_21_06_with_arena_to_with_context = 6,
    /// `UR-21-07`: Rewrites `$s[$lo .. $s.len() - $k]` end-relative slice bounds to `$s[$lo..$-$k]`.
    ur_21_07_end_relative_dollar_slices = 7,
    /// `UR-22-00`: Rewrites `&&` to `and`, `@noalloc` to `@no_alloc`, `Numeric` to `Number`, and `\{`/`\}` to `{{`/`}}`.
    ur_22_00_lexical_token_canonicalization = 8,
    /// `UR-22-01`: Rewrites infix `||` to `or` (preserving closure `||`) and `let mut`/`var mut`/`mut $id` to `var`.
    ur_22_01_logical_or_and_var_bindings = 9,
    /// `UR-22-02`: Rewrites `ref`, `ref mut`, `inout`, `sink`, `set`, `own $id: $ty`, and `mut self` to `&`, `&mut`, `&out`, and `$id: own $ty`.
    ur_22_02_parameter_and_ownership_modes = 10,
    /// `UR-22-03`: Rewrites `Result[$ok, $err]` to `$ok!$err` and `Option[$t]` to `$t?` with precedence parens.
    ur_22_03_postfix_option_and_infix_result = 11,
    /// `UR-22-04`: Rewrites `@$attr($k = $v)` to `@$attr($k: $v)`, `bit_field $N: $U`, `enum $N: $I`, `,` fields, and omits `-> unit`.
    ur_22_04_attributes_enums_and_bitfields = 12,
    /// `UR-22-05`: Rewrites `*const $ty` to `*$ty`, `c_void` targets to `opaque`, `extern "c"` to `"C"`, and `@test fn` to `test "…"`.
    ur_22_05_ffi_pointers_and_prose_tests = 13,
    /// `UR-22-06`: Rewrites `!$e` to `not`/`~` by `TypeId`, prefix `*$p` to `$p.*`, and `.len`/`.ptr` to `.len()`/`.as_ptr()`.
    ur_22_06_semantic_unary_deref_and_slice_methods = 14,
    /// `UR-23-00`: Rewrites `/** … */` and `/*! … */` block doc comments to `/|` or `/#` line docs (`E0118`).
    ur_23_00_block_doc_comments_to_line_docs = 15,
    /// `UR-23-01`: Hoists inline `mod` `/#` docs to outer `/|`, downgrades mid-file `/#`, and attaches `/|` (`E0229`, `E0230`).
    ur_23_01_doc_comment_placement_and_attachment = 16,
    /// `UR-23-02`: Rewrites `elif`, `elsif`, and `elseif` branch tokens to `"else if"` (`E0233`).
    ur_23_02_elif_to_else_if = 17,
    /// `UR-23-03`: Strips `[Vis]` on `impl` blocks and extracts inline nominal type methods into adjacent `impl` blocks (`E0231`, `E0232`).
    ur_23_03_impl_visibility_and_inline_type_methods = 18,
    /// `UR-23-04`: Rewrites wildcard `let _ =` / `var _ =` / `(_, _) =` and refines `unit` / `T!E` / `AutoDrop` discards (`E0234`–`E0439`).
    ur_23_04_canonical_wildcard_discard_stmt = 19,
    /// `UR-23-05`: Rewrites unambiguous `PascalCase` foreign scalar type names (`U32`, `Bool`, `Void`, …) to lowercase primitives (`E0403`).
    ur_23_05_foreign_scalar_type_names = 20,
    /// `UR-23-06`: Inserts missing `:` before type annotations in parameters, fields, closures, and bindings (`E0236`).
    ur_23_06_missing_colon_before_type = 21,
    /// `UR-24-00`: Rewrites `//!` to `/#`, `///` to `/|`, `/* … */` to `// …` (hoisting mid-line), and stray `\t` tabs (`E0116`, `E0118`).
    ur_24_00_doc_prefixes_block_comments_and_tabs = 22,
    /// `UR-24-01`: Rewrites legacy `"""…"""` to `"<newline> … "` and adds `f` / `f#` prefix on interpolated strings (`E0115`, `W0120`).
    ur_24_01_f_strings_and_multiline_dedent = 23,
    /// `UR-24-02`: Unescapes `{{`/`}}` and `\{`/`\}` in 0-hole plain strings to literal `{`/`}` (`E0114`).
    ur_24_02_plain_string_brace_unescape = 24,
    /// `UR-24-03`: Coalesces retired layout/linkage attributes into canonical `@repr(…)` and `@link(…)` (`E0239`).
    ur_24_03_consolidated_repr_and_link_attrs = 25,
    /// `UR-24-04`: Unwraps grouped `@[a, b]` and `@(a, b)` attribute lists into `@a @b` (`E0239`).
    ur_24_04_unwrap_grouped_attribute_lists = 26,
    /// `UR-24-05`: Strips redundant `@inline`, `@no_alloc`, `@no_panic`, and `@no_block` on non-`pub`/generic/`=> expr;` functions (`W0333`).
    ur_24_05_strip_redundant_private_contracts = 27,
    /// `UR-24-06`: Rewrites `1..=4`-condition pure single-line value `if { a } else { b }` expressions to `if cond => a else b` (`W0202`).
    ur_24_06_inline_fat_arrow_if_expr = 28,
    /// `UR-29-00`: Rewrites retired `-> ReturnType` clauses on callables and callable types to `: ReturnType` (`E0244`).
    ur_29_00_colon_return_types = 29,
    /// `UR-29-01`: Rewrites return-typed closures `|$p| -> $R { $e }` to `|$p|: $R => $e` or `|$p|: $R { $stmts }` (`E0245`).
    ur_29_01_typed_closure_fat_arrow = 30,
    /// `UR-29-02`: Rewrites legacy `/| ->` return docstring sigils and embedded code fences to `/| =>`.
    ur_29_02_return_docstring_fat_arrow = 31,
    /// `UR-30-00`: Relocates `root.cx`/`src/mod.cx` to `lib.cx` and nested `**/mod.cx` to `<dir>.cx` with `@cfg(…);` headers (`E0023`).
    ur_30_00_relocate_mod_and_root_files = 32,
    /// `UR-30-01`: Removes retired `mod <name>;` declarations and unwraps inline `mod <name> { … }` blocks (`E0250`).
    ur_30_01_remove_mod_declarations = 33,
    /// `UR-30-02`: Splits dotted `use` paths at the resolved `ModuleId` boundary into `/` module specs + `.` symbol trees (`E0254`).
    ur_30_02_dual_axis_slash_module_paths = 34,
    /// `UR-30-03`: Rewrites `{self, …}` to `[as <alias>] & .{…}` and flattens multi-module nested `use` trees (`E0253`).
    ur_30_03_use_self_alias_and_flat_trees = 35,
    /// `UR-30-04`: Expands retired `use path.*;` wildcard globs into explicit sorted `.{SymA, SymB}` lists (`E0251`).
    ur_30_04_expand_glob_imports = 36,
    /// `UR-30-05`: Rewrites intra-package barrel imports to defining `.cx` modules and normalizes `./`, `../`, `pkg/` locality (`W0217`).
    ur_30_05_canonical_import_locality_and_barrels = 37,
    /// `UR-31-02`: Rewrites retired `#soa` container/slice prefixes to canonical `@soa` (`E0257`).
    ur_31_02_hash_soa_to_at_soa = 38,
    /// `UR-32-00`: Rewrites colon control labels (`lbl:` / `:lbl`) to symmetric `^lbl` and unwraps single-tail labeled blocks (`E0260`).
    ur_32_00_symmetric_caret_control_labels = 39,
    /// `UR-32-01`: Rewrites `id @ subpat` to `id := subpat` and `[…, id @ .., …]` to `[…, ..id, …]` (`E0261`).
    ur_32_01_subpattern_walrus_and_slice_rest = 40,
    /// `UR-32-02`: Rewrites `match` arm guards `$pat if $cond =>` to `$pat where $cond =>` (`E0262`).
    ur_32_02_match_arm_where_guards = 41,
    /// `UR-32-03`: Rewrites retired `let $pat = $e else { $div };` guards to `orelse`, `catch`, `is not`, or inline `if is` (`E0263`).
    ur_32_03_retire_let_else_guards = 42,
    /// `UR-32-04`: Unwraps 1-statement `defer`/`errdefer` blocks, strips `with` struct-lit parens, and fixes `for own x` (`E0459`).
    ur_32_04_braceless_defer_with_and_for_own = 43,
    /// `UR-32-05`: Unrolls retired `$lhs |> $callee($args…)` pipelines into direct `$callee($lhs, $args…)` calls (`E0264`).
    ur_32_05_unroll_pipeline_operator = 44,
    /// `UR-26-00`: Rewrites `fn`/`trait`/`impl` `= $expr;` bodies to `=> $expr;` (or `{ $expr; }` when returning `unit`) (`E0241`).
    ur_26_00_fat_arrow_fn_bodies = 45,
    /// `UR-26-01`: Merges adjacent AST-identical single-target `impl` blocks into closed multi-target `impl T1 | T2`.
    ur_26_01_merge_multi_target_impls = 46,
    /// `UR-26-02`: Rewrites `$place = $place (+%|-%|*%|+\||-\||*\|) $rhs;` into atomic `+%=`, `-%=`, `*%=`, `+\|=`, `-\|=`, `*\|=` (`W0210`).
    ur_26_02_compound_overflow_assignments = 47,
    /// `UR-26-03`: Rewrites `@cfg(not ($k == $v))` to `@cfg($k != $v)` and collapses non-`@linear` `_` struct pattern fields to `..` (`W0202`).
    ur_26_03_cfg_inequality_and_linear_rest = 48,

    /// Returns the dense zero-based catalog index (`0..48`) of `self`.
    pub inline fn asInt(self: UpgradeRuleId) u8 {
        return @backingInt(self);
    }

    /// Returns the 64-bit rule selection bitmask (`1 << @backingInt(self)`) for `self`.
    pub inline fn bitMask(self: UpgradeRuleId) u64 {
        return @as(u64, 1) << @intCast(@backingInt(self));
    }

    /// Converts a dense zero-based index into an `UpgradeRuleId`, returning `null` if out of bounds.
    pub inline fn fromInt(raw_index: u8) ?UpgradeRuleId {
        if (raw_index >= UPGRADE_RULE_COUNT) return null;
        return @fromBackingInt(@intCast(raw_index));
    }

    /// Returns the static `UpgradeRuleDescriptor` metadata record for `self` in $O(1)$ time.
    pub inline fn asDescriptor(self: UpgradeRuleId) UpgradeRuleDescriptor {
        return UPGRADE_RULE_CATALOG[@backingInt(self)];
    }

    /// Returns the canonical `"UR-XX-YY"` rule code string for `self` in $O(1)$ time.
    pub inline fn asRuleCode(self: UpgradeRuleId) []const u8 {
        return self.asDescriptor().rule_code;
    }
};

/// Static metadata record describing a single `corex upgrade` transformation rule.
pub const UpgradeRuleDescriptor = struct {
    /// Strongly typed contiguous `UpgradeRuleId` tag.
    id: UpgradeRuleId,
    /// Canonical external rule code (e.g., `"UR-21-00"`, `"UR-30-01"`, `"UR-32-05"`).
    rule_code: []const u8,
    /// Specification wave (`UpgradeWave`) that defined this migration rule.
    wave: UpgradeWave,
    /// Execution engine tier (`Tier 0`, `Tier 1`, `Tier 2`, or `Tier 3`).
    tier: UpgradeEngineTier,
    /// Intra-pass transactional precedence (`100` highest down to `50` semantic modernizers).
    priority: u8,
    /// `TransactionalPatcher` conflict-resolution category.
    edit_priority: EditPriority,
    /// Confidence classification (`machine_applicable` for deterministic syntax/type migrations).
    applicability: FixApplicability,
    /// True if retiring rejected legacy syntax; false if modernizing valid but verbose idioms.
    is_mandatory_syntax: bool,
    /// Primary compiler error code emitted when un-upgraded code is fed directly to `corex check`.
    related_diagnostic: ?DiagnosticCode,
    /// Concise single-line summary rendered in `corex upgrade --list` and diagnostic hints.
    summary: []const u8,
};

// --------------------------------------- CONSTS ----------------------------------------

// ------------------------ Rule Catalog ------------------------

/// Total number of canonical `corex upgrade` rules across `DR-21`–`DR-24`, `DR-26`, and `DR-29`–`DR-32` (`49`).
pub const UPGRADE_RULE_COUNT: usize = 49;

/// 64-bit bitmask with all `49` canonical `UpgradeRuleId` bits enabled (`0..48`).
pub const ALL_UPGRADE_RULES_MASK: u64 = (@as(u64, 1) << @intCast(UPGRADE_RULE_COUNT)) - 1;

/// Maximum multi-pass fixed-point synergy iterations executed by `corex upgrade` (`DR-21` §3.3).
pub const MAX_SYNERGY_PASSES: u8 = 4;

/// Canonical dense metadata table indexed directly by `@intFromEnum(UpgradeRuleId)`.
pub const UPGRADE_RULE_CATALOG: [UPGRADE_RULE_COUNT]UpgradeRuleDescriptor = .{
    // `DR-21` §3.3 (`UR-21-00`–`UR-21-07`):
    .{
        .id = .ur_21_00_path_coloncolon_and_std_root,
        .rule_code = "UR-21-00",
        .wave = .dr21_phase75,
        .tier = .tier1_token_shim,
        .priority = 100,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0112_retired_path_separator,
        .summary = "Rewrite retired '::' path separators to '.' and root 'std' module paths to 'cx' before CST parsing.",
    },
    .{
        .id = .ur_21_01_if_let_to_is_condition,
        .rule_code = "UR-21-01",
        .wave = .dr21_phase75,
        .tier = .tier2_cst_pattern,
        .priority = 100,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0216_retired_if_while_let,
        .summary = "Rewrite 'if let $pat = $scrut $then' to 'if $scrut is $pat $then' (parenthesizing trailing struct patterns).",
    },
    .{
        .id = .ur_21_02_while_let_to_is_condition,
        .rule_code = "UR-21-02",
        .wave = .dr21_phase75,
        .tier = .tier2_cst_pattern,
        .priority = 100,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0216_retired_if_while_let,
        .summary = "Rewrite 'while let $pat = $scrut $body' to 'while $scrut is $pat $body'.",
    },
    .{
        .id = .ur_21_03_let_some_else_to_orelse,
        .rule_code = "UR-21-03",
        .wave = .dr21_phase75,
        .tier = .tier2_cst_pattern,
        .priority = 100,
        .edit_priority = .lint_idiom,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = false,
        .related_diagnostic = null,
        .summary = "Condense single-statement diverging 'let .Some($id) = $expr else { $div; };' guards to 'orelse $div;'.",
    },
    .{
        .id = .ur_21_04_type_level_generic_args,
        .rule_code = "UR-21-04",
        .wave = .dr21_phase75,
        .tier = .tier3_semantic_modernizer,
        .priority = 50,
        .edit_priority = .type_migration,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = null,
        .summary = "Lift nominal type generic arguments from 'Type.assoc_fn[Args](…)' to 'Type[Args].assoc_fn(…)'.",
    },
    .{
        .id = .ur_21_05_option_unwrap_to_orelse,
        .rule_code = "UR-21-05",
        .wave = .dr21_phase75,
        .tier = .tier3_semantic_modernizer,
        .priority = 50,
        .edit_priority = .lint_idiom,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = false,
        .related_diagnostic = null,
        .summary = "Modernize '$opt.unwrap_or($def)' to '$opt orelse $def' and '$opt.unwrap()' to '$opt orelse unreachable'.",
    },
    .{
        .id = .ur_21_06_with_arena_to_with_context,
        .rule_code = "UR-21-06",
        .wave = .dr21_phase75,
        .tier = .tier3_semantic_modernizer,
        .priority = 50,
        .edit_priority = .lint_idiom,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = false,
        .related_diagnostic = null,
        .summary = "Rewrite 'cx.mem.with_arena(&mut $arena, || $blk)' to 'with context.allocator = &mut $arena $blk'.",
    },
    .{
        .id = .ur_21_07_end_relative_dollar_slices,
        .rule_code = "UR-21-07",
        .wave = .dr21_phase75,
        .tier = .tier3_semantic_modernizer,
        .priority = 50,
        .edit_priority = .lint_idiom,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = false,
        .related_diagnostic = .e0416_invalid_dollar_length_expr,
        .summary = "Modernize pure slice tail bounds '$s[$lo .. $s.len() - $k]' to end-relative '$s[$lo..$-$k]'.",
    },

    // `DR-22` §3.4 (`UR-22-00`–`UR-22-06`):
    .{
        .id = .ur_22_00_lexical_token_canonicalization,
        .rule_code = "UR-22-00",
        .wave = .dr22_phase76,
        .tier = .tier1_token_shim,
        .priority = 100,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0113_retired_logical_and,
        .summary = "Rewrite '&&' to 'and', '@noalloc' to '@no_alloc', 'Numeric' to 'Number', and '\\{'/'\\}' to '{{'/'}}' before CST parsing.",
    },
    .{
        .id = .ur_22_01_logical_or_and_var_bindings,
        .rule_code = "UR-22-01",
        .wave = .dr22_phase76,
        .tier = .tier2_cst_pattern,
        .priority = 100,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0219_retired_logical_or,
        .summary = "Rewrite infix '||' to 'or' (preserving closure '||') and 'let mut'/'var mut'/pattern 'mut $id' to 'var'.",
    },
    .{
        .id = .ur_22_02_parameter_and_ownership_modes,
        .rule_code = "UR-22-02",
        .wave = .dr22_phase76,
        .tier = .tier2_cst_pattern,
        .priority = 100,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0221_retired_mutability_or_param_mode,
        .summary = "Rewrite 'ref', 'ref mut', 'inout', 'sink', 'set', 'own $id: $ty', and 'mut self' to '&', '&mut', '&out', and '$id: own $ty'.",
    },
    .{
        .id = .ur_22_03_postfix_option_and_infix_result,
        .rule_code = "UR-22-03",
        .wave = .dr22_phase76,
        .tier = .tier2_cst_pattern,
        .priority = 95,
        .edit_priority = .type_migration,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = false,
        .related_diagnostic = .e0222_chained_result_type,
        .summary = "Rewrite 'Result[$ok, $err]' to '$ok!$err' and 'Option[$t]' to '$t?' with precedence-preserving parentheses.",
    },
    .{
        .id = .ur_22_04_attributes_enums_and_bitfields,
        .rule_code = "UR-22-04",
        .wave = .dr22_phase76,
        .tier = .tier2_cst_pattern,
        .priority = 90,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0223_retired_attribute_eq,
        .summary = "Rewrite '@$attr($k = $v)' to '@$attr($k: $v)', 'bit_field $N: $U', 'enum $N: $I', ',' fields, and omit '-> unit'.",
    },
    .{
        .id = .ur_22_05_ffi_pointers_and_prose_tests,
        .rule_code = "UR-22-05",
        .wave = .dr22_phase76,
        .tier = .tier2_cst_pattern,
        .priority = 90,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0226_retired_const_raw_ptr,
        .summary = "Rewrite '*const $ty' to '*$ty', 'c_void' targets to 'opaque', " ++
            "'extern \"c\"' to 'extern \"C\"', and '@test fn' to 'test \"…\"'.",
    },
    .{
        .id = .ur_22_06_semantic_unary_deref_and_slice_methods,
        .rule_code = "UR-22-06",
        .wave = .dr22_phase76,
        .tier = .tier3_semantic_modernizer,
        .priority = 50,
        .edit_priority = .type_migration,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0227_retired_prefix_deref,
        .summary = "Rewrite '!$e' to 'not $e' or '~$e' by TypeId, prefix '*$p' to '$p.*', and '.len'/'.ptr' to '.len()'/'.as_ptr()'.",
    },

    // `DR-23` §3.1 (`UR-23-00`–`UR-23-06`):
    .{
        .id = .ur_23_00_block_doc_comments_to_line_docs,
        .rule_code = "UR-23-00",
        .wave = .dr23_phase106,
        .tier = .tier1_token_shim,
        .priority = 100,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0118_block_doc_comment_forbidden,
        .summary = "Rewrite '/** … */' and '/*! … */' block doc comments to '/|' or '/#' line doc comments.",
    },
    .{
        .id = .ur_23_01_doc_comment_placement_and_attachment,
        .rule_code = "UR-23-01",
        .wave = .dr23_phase106,
        .tier = .tier2_cst_pattern,
        .priority = 98,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0229_misplaced_module_doc_comment,
        .summary = "Hoist inline 'mod' '/#' docs to outer '/|', downgrade mid-file '/#', and strip blank lines after '/|'.",
    },
    .{
        .id = .ur_23_02_elif_to_else_if,
        .rule_code = "UR-23-02",
        .wave = .dr23_phase106,
        .tier = .tier1_token_shim,
        .priority = 96,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0233_invalid_elif_keyword,
        .summary = "Rewrite foreign 'elif', 'elsif', and 'elseif' branch keywords to 'else if'.",
    },
    .{
        .id = .ur_23_03_impl_visibility_and_inline_type_methods,
        .rule_code = "UR-23-03",
        .wave = .dr23_phase106,
        .tier = .tier2_cst_pattern,
        .priority = 92,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0231_visibility_on_impl_block,
        .summary = "Strip visibility modifiers on 'impl' blocks and extract inline methods from type bodies into adjacent 'impl' blocks.",
    },
    .{
        .id = .ur_23_04_canonical_wildcard_discard_stmt,
        .rule_code = "UR-23-04",
        .wave = .dr23_phase106,
        .tier = .tier3_semantic_modernizer,
        .priority = 90,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0234_non_binding_wildcard_let_var,
        .summary = "Rewrite 'let _ = $e;', 'var _ = $e;', and '(_, _) = $e;' to '_ = $e;' and refine 'unit', 'T!E', and 'AutoDrop' discards.",
    },
    .{
        .id = .ur_23_05_foreign_scalar_type_names,
        .rule_code = "UR-23-05",
        .wave = .dr23_phase106,
        .tier = .tier3_semantic_modernizer,
        .priority = 50,
        .edit_priority = .type_migration,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0403_unresolved_symbol,
        .summary = "Rewrite unambiguous foreign scalar type names ('U32', 'UInt32', 'Bool', 'Void', …) to lowercase CoreX primitives.",
    },
    .{
        .id = .ur_23_06_missing_colon_before_type,
        .rule_code = "UR-23-06",
        .wave = .dr23_phase106,
        .tier = .tier2_cst_pattern,
        .priority = 85,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0236_missing_colon_before_type,
        .summary = "Insert missing ':' between identifiers and type annotations in parameters, fields, closures, and local bindings.",
    },

    // `DR-24` §4.2 (`UR-24-00`–`UR-24-06`):
    .{
        .id = .ur_24_00_doc_prefixes_block_comments_and_tabs,
        .rule_code = "UR-24-00",
        .wave = .dr24_phase111b,
        .tier = .tier1_token_shim,
        .priority = 100,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0118_block_doc_comment_forbidden,
        .summary = "Rewrite '//!' to '/#', '///' to '/|', '/* … */' to '// …' (hoisting mid-line), and stray '\\t' tabs.",
    },
    .{
        .id = .ur_24_01_f_strings_and_multiline_dedent,
        .rule_code = "UR-24-01",
        .wave = .dr24_phase111b,
        .tier = .tier1_token_shim,
        .priority = 100,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0115_multiline_string_opening,
        .summary = "Rewrite legacy '\"\"\"…\"\"\"' fences to '\"<newline> … \"' and add 'f'/'f#' prefixes on interpolated strings.",
    },
    .{
        .id = .ur_24_02_plain_string_brace_unescape,
        .rule_code = "UR-24-02",
        .wave = .dr24_phase111b,
        .tier = .tier1_token_shim,
        .priority = 98,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0114_invalid_brace_escape,
        .summary = "Unescape '{{'/'}}' and '\\{'/'\\}' in 0-hole plain strings to literal '{'/'}'.",
    },
    .{
        .id = .ur_24_03_consolidated_repr_and_link_attrs,
        .rule_code = "UR-24-03",
        .wave = .dr24_phase111b,
        .tier = .tier2_cst_pattern,
        .priority = 95,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0239_retired_layout_or_link_attribute,
        .summary = "Coalesce '@repr_c', '@align', '@packed', '@cache_aligned', '@zero_pad' into '@repr(…)' " ++
            "and '@link_name'/'@link_section' into '@link(…)'.",
    },
    .{
        .id = .ur_24_04_unwrap_grouped_attribute_lists,
        .rule_code = "UR-24-04",
        .wave = .dr24_phase111b,
        .tier = .tier2_cst_pattern,
        .priority = 92,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0239_retired_layout_or_link_attribute,
        .summary = "Unwrap foreign '@[$a, $b]' and '@($a, $b)' attribute lists into '@$a @$b'.",
    },
    .{
        .id = .ur_24_05_strip_redundant_private_contracts,
        .rule_code = "UR-24-05",
        .wave = .dr24_phase111b,
        .tier = .tier3_semantic_modernizer,
        .priority = 60,
        .edit_priority = .lint_idiom,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = false,
        .related_diagnostic = .w0333_redundant_private_contract,
        .summary = "Strip redundant '@inline', '@no_alloc', '@no_panic', and '@no_block' on non-'pub', generic, and '=> expr;' functions.",
    },
    .{
        .id = .ur_24_06_inline_fat_arrow_if_expr,
        .rule_code = "UR-24-06",
        .wave = .dr24_phase111b,
        .tier = .tier3_semantic_modernizer,
        .priority = 55,
        .edit_priority = .lint_idiom,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = false,
        .related_diagnostic = .w0202_non_idiomatic_construct,
        .summary = "Rewrite 1..=4-condition pure single-line value 'if $c { $a } else { $b }' expressions to 'if $c => $a else $b'.",
    },

    // `DR-29` §3.1 (`UR-29-00`–`UR-29-02`):
    .{
        .id = .ur_29_00_colon_return_types,
        .rule_code = "UR-29-00",
        .wave = .dr29_phase114a,
        .tier = .tier2_cst_pattern,
        .priority = 99,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0244_retired_arrow_return_type,
        .summary = "Rewrite retired '-> ReturnType' clauses on functions, methods, and callable types to ': ReturnType'.",
    },
    .{
        .id = .ur_29_01_typed_closure_fat_arrow,
        .rule_code = "UR-29-01",
        .wave = .dr29_phase114a,
        .tier = .tier2_cst_pattern,
        .priority = 97,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0245_malformed_closure_body_delimiter,
        .summary = "Rewrite return-typed closures '|$p| -> $R { $e }' to '|$p|: $R => $e' or '|$p|: $R { $stmts }'.",
    },
    .{
        .id = .ur_29_02_return_docstring_fat_arrow,
        .rule_code = "UR-29-02",
        .wave = .dr29_phase114a,
        .tier = .tier1_token_shim,
        .priority = 96,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = false,
        .related_diagnostic = null,
        .summary = "Rewrite legacy '/| ->' return docstring sigils and embedded CoreX code fences to '/| =>'.",
    },

    // `DR-30` §4.2 (`UR-30-00`–`UR-30-05`):
    .{
        .id = .ur_30_00_relocate_mod_and_root_files,
        .rule_code = "UR-30-00",
        .wave = .dr30_phase114a,
        .tier = .tier0_workspace_layout,
        .priority = 100,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0023_invalid_or_missing_module_file,
        .summary = "Relocate 'root.cx'/'src/mod.cx' to 'lib.cx' and nested '**/mod.cx' to '<dir>.cx', propagating '@cfg(…);' headers.",
    },
    .{
        .id = .ur_30_01_remove_mod_declarations,
        .rule_code = "UR-30-01",
        .wave = .dr30_phase114a,
        .tier = .tier2_cst_pattern,
        .priority = 99,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0250_retired_mod_declaration,
        .summary = "Remove retired 'mod <name>;' declarations and unwrap inline 'mod <name> { … }' helper blocks.",
    },
    .{
        .id = .ur_30_02_dual_axis_slash_module_paths,
        .rule_code = "UR-30-02",
        .wave = .dr30_phase114a,
        .tier = .tier3_semantic_modernizer,
        .priority = 98,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0254_retired_dot_or_super_module_path,
        .summary = "Split dotted 'use' paths at the resolved ModuleId boundary into '/' module specifiers and '.' symbol trees.",
    },
    .{
        .id = .ur_30_03_use_self_alias_and_flat_trees,
        .rule_code = "UR-30-03",
        .wave = .dr30_phase114a,
        .tier = .tier2_cst_pattern,
        .priority = 97,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0253_retired_use_tree_self_item,
        .summary = "Rewrite '{self, A, B}' to '[as <alias>] & .{A, B}' and flatten multi-module nested 'use' trees into 1-module imports.",
    },
    .{
        .id = .ur_30_04_expand_glob_imports,
        .rule_code = "UR-30-04",
        .wave = .dr30_phase114a,
        .tier = .tier3_semantic_modernizer,
        .priority = 96,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0251_glob_import_forbidden,
        .summary = "Expand retired 'use path.*;' wildcard globs into explicit sorted '.{SymA, SymB}' symbol lists.",
    },
    .{
        .id = .ur_30_05_canonical_import_locality_and_barrels,
        .rule_code = "UR-30-05",
        .wave = .dr30_phase114a,
        .tier = .tier3_semantic_modernizer,
        .priority = 95,
        .edit_priority = .lint_idiom,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = false,
        .related_diagnostic = .w0217_intra_package_barrel_import,
        .summary = "Bypass intra-package barrel re-exports in favor of defining '.cx' modules and normalize './', '../', 'pkg/' locality.",
    },

    // `DR-31` §4.2 (`UR-31-02`):
    .{
        .id = .ur_31_02_hash_soa_to_at_soa,
        .rule_code = "UR-31-02",
        .wave = .dr31_phase114a,
        .tier = .tier2_cst_pattern,
        .priority = 95,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0257_retired_soa_syntax,
        .summary = "Rewrite '#soa Vec[$T]', '#soa [$T; $N]', and '&[mut] #soa [$T]' to canonical '@soa' layout modifiers.",
    },

    // `DR-32` §3.4 (`UR-32-00`–`UR-32-05`):
    .{
        .id = .ur_32_00_symmetric_caret_control_labels,
        .rule_code = "UR-32-00",
        .wave = .dr32_phase114a,
        .tier = .tier2_cst_pattern,
        .priority = 95,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0260_invalid_or_retired_control_label,
        .summary = "Rewrite '$lbl: loop' and 'break :$lbl' to symmetric '^$lbl' and unwrap single-tail labeled blocks.",
    },
    .{
        .id = .ur_32_01_subpattern_walrus_and_slice_rest,
        .rule_code = "UR-32-01",
        .wave = .dr32_phase114a,
        .tier = .tier2_cst_pattern,
        .priority = 94,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0261_retired_at_pattern_binding,
        .summary = "Rewrite slice '$id @ ..' captures to '..$id' and all '$id @ $subpat' bindings to '$id := $subpat'.",
    },
    .{
        .id = .ur_32_02_match_arm_where_guards,
        .rule_code = "UR-32-02",
        .wave = .dr32_phase114a,
        .tier = .tier2_cst_pattern,
        .priority = 93,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0262_retired_if_match_guard,
        .summary = "Rewrite 'match' arm guards '$pat if $cond =>' to '$pat where $cond =>', parenthesizing multiline '|' patterns.",
    },
    .{
        .id = .ur_32_03_retire_let_else_guards,
        .rule_code = "UR-32-03",
        .wave = .dr32_phase114a,
        .tier = .tier3_semantic_modernizer,
        .priority = 91,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0263_retired_let_else_stmt,
        .summary = "Rewrite retired 'let $pat = $e else { $div };' statements to 'orelse', 'catch', 'if is not', or 'if is =>'.",
    },
    .{
        .id = .ur_32_04_braceless_defer_with_and_for_own,
        .rule_code = "UR-32-04",
        .wave = .dr32_phase114a,
        .tier = .tier2_cst_pattern,
        .priority = 90,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0459_invalid_error_capture_or_for_own,
        .summary = "Unwrap 1-statement 'defer'/'errdefer' blocks, strip 'with' struct-literal parens, and rewrite 'for own $x in $c'.",
    },
    .{
        .id = .ur_32_05_unroll_pipeline_operator,
        .rule_code = "UR-32-05",
        .wave = .dr32_phase114a,
        .tier = .tier2_cst_pattern,
        .priority = 96,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0264_retired_pipeline_operator,
        .summary = "Unroll chained '$lhs |> $callee($args…)' pipeline expressions left-to-right into '$callee($lhs, $args…)'.",
    },

    // `DR-26` §4.2 (`UR-26-00`–`UR-26-03`):
    .{
        .id = .ur_26_00_fat_arrow_fn_bodies,
        .rule_code = "UR-26-00",
        .wave = .dr26_phase114a,
        .tier = .tier2_cst_pattern,
        .priority = 98,
        .edit_priority = .syntax_canonicalization,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = true,
        .related_diagnostic = .e0241_retired_eq_fn_body,
        .summary = "Rewrite single-expression '= $expr;' function and method bodies to '=> $expr;' (or '{ $expr; }' when returning 'unit').",
    },
    .{
        .id = .ur_26_01_merge_multi_target_impls,
        .rule_code = "UR-26-01",
        .wave = .dr26_phase114a,
        .tier = .tier3_semantic_modernizer,
        .priority = 62,
        .edit_priority = .lint_idiom,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = false,
        .related_diagnostic = null,
        .summary = "Merge adjacent AST-identical single-target 'impl' blocks into closed multi-target 'impl [Trait for] T1 | T2 | …'.",
    },
    .{
        .id = .ur_26_02_compound_overflow_assignments,
        .rule_code = "UR-26-02",
        .wave = .dr26_phase114a,
        .tier = .tier3_semantic_modernizer,
        .priority = 60,
        .edit_priority = .lint_idiom,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = false,
        .related_diagnostic = .w0210_manual_assign_or_swap,
        .summary = "Rewrite pure '$p = $p (+%|-%|*%|+||-||*|) $rhs;' statements into atomic '+%=', '-%=', '*%=', '+|=', '-|=', '*|='.",
    },
    .{
        .id = .ur_26_03_cfg_inequality_and_linear_rest,
        .rule_code = "UR-26-03",
        .wave = .dr26_phase114a,
        .tier = .tier2_cst_pattern,
        .priority = 92,
        .edit_priority = .lint_idiom,
        .applicability = .machine_applicable,
        .is_mandatory_syntax = false,
        .related_diagnostic = .w0202_non_idiomatic_construct,
        .summary = "Rewrite '@cfg(not ($k == $v))' to '@cfg($k != $v)' and collapse non-'@linear' '_' struct pattern fields to '..'.",
    },
};

/// Static $O(1)$ lookup table mapping canonical `"UR-XX-YY"` strings to `UpgradeRuleId`.
const RULE_CODE_MAP = std.StaticStringMap(UpgradeRuleId).initComptime(.{
    .{ "UR-21-00", .ur_21_00_path_coloncolon_and_std_root },
    .{ "UR-21-01", .ur_21_01_if_let_to_is_condition },
    .{ "UR-21-02", .ur_21_02_while_let_to_is_condition },
    .{ "UR-21-03", .ur_21_03_let_some_else_to_orelse },
    .{ "UR-21-04", .ur_21_04_type_level_generic_args },
    .{ "UR-21-05", .ur_21_05_option_unwrap_to_orelse },
    .{ "UR-21-06", .ur_21_06_with_arena_to_with_context },
    .{ "UR-21-07", .ur_21_07_end_relative_dollar_slices },
    .{ "UR-22-00", .ur_22_00_lexical_token_canonicalization },
    .{ "UR-22-01", .ur_22_01_logical_or_and_var_bindings },
    .{ "UR-22-02", .ur_22_02_parameter_and_ownership_modes },
    .{ "UR-22-03", .ur_22_03_postfix_option_and_infix_result },
    .{ "UR-22-04", .ur_22_04_attributes_enums_and_bitfields },
    .{ "UR-22-05", .ur_22_05_ffi_pointers_and_prose_tests },
    .{ "UR-22-06", .ur_22_06_semantic_unary_deref_and_slice_methods },
    .{ "UR-23-00", .ur_23_00_block_doc_comments_to_line_docs },
    .{ "UR-23-01", .ur_23_01_doc_comment_placement_and_attachment },
    .{ "UR-23-02", .ur_23_02_elif_to_else_if },
    .{ "UR-23-03", .ur_23_03_impl_visibility_and_inline_type_methods },
    .{ "UR-23-04", .ur_23_04_canonical_wildcard_discard_stmt },
    .{ "UR-23-05", .ur_23_05_foreign_scalar_type_names },
    .{ "UR-23-06", .ur_23_06_missing_colon_before_type },
    .{ "UR-24-00", .ur_24_00_doc_prefixes_block_comments_and_tabs },
    .{ "UR-24-01", .ur_24_01_f_strings_and_multiline_dedent },
    .{ "UR-24-02", .ur_24_02_plain_string_brace_unescape },
    .{ "UR-24-03", .ur_24_03_consolidated_repr_and_link_attrs },
    .{ "UR-24-04", .ur_24_04_unwrap_grouped_attribute_lists },
    .{ "UR-24-05", .ur_24_05_strip_redundant_private_contracts },
    .{ "UR-24-06", .ur_24_06_inline_fat_arrow_if_expr },
    .{ "UR-29-00", .ur_29_00_colon_return_types },
    .{ "UR-29-01", .ur_29_01_typed_closure_fat_arrow },
    .{ "UR-29-02", .ur_29_02_return_docstring_fat_arrow },
    .{ "UR-30-00", .ur_30_00_relocate_mod_and_root_files },
    .{ "UR-30-01", .ur_30_01_remove_mod_declarations },
    .{ "UR-30-02", .ur_30_02_dual_axis_slash_module_paths },
    .{ "UR-30-03", .ur_30_03_use_self_alias_and_flat_trees },
    .{ "UR-30-04", .ur_30_04_expand_glob_imports },
    .{ "UR-30-05", .ur_30_05_canonical_import_locality_and_barrels },
    .{ "UR-31-02", .ur_31_02_hash_soa_to_at_soa },
    .{ "UR-32-00", .ur_32_00_symmetric_caret_control_labels },
    .{ "UR-32-01", .ur_32_01_subpattern_walrus_and_slice_rest },
    .{ "UR-32-02", .ur_32_02_match_arm_where_guards },
    .{ "UR-32-03", .ur_32_03_retire_let_else_guards },
    .{ "UR-32-04", .ur_32_04_braceless_defer_with_and_for_own },
    .{ "UR-32-05", .ur_32_05_unroll_pipeline_operator },
    .{ "UR-26-00", .ur_26_00_fat_arrow_fn_bodies },
    .{ "UR-26-01", .ur_26_01_merge_multi_target_impls },
    .{ "UR-26-02", .ur_26_02_compound_overflow_assignments },
    .{ "UR-26-03", .ur_26_03_cfg_inequality_and_linear_rest },
});

// -------------------------------------- INTERNALS --------------------------------------

// -------------------- Catalog Verification --------------------

/// Compile-time drift guard verifying 1:1 index parity between `UpgradeRuleId`, `UPGRADE_RULE_CATALOG`, and `RULE_CODE_MAP`.
fn verifyCatalogInvariantsComptime() void {
    @setEvalBranchQuota(16_384);
    std.debug.assert(std.enums.values(UpgradeRuleId).len == UPGRADE_RULE_COUNT);
    std.debug.assert(UPGRADE_RULE_CATALOG.len == UPGRADE_RULE_COUNT);
    std.debug.assert(@popCount(ALL_UPGRADE_RULES_MASK) == UPGRADE_RULE_COUNT);

    var combined_mask: u64 = 0;
    for (UPGRADE_RULE_CATALOG, 0..) |entry, i| {
        std.debug.assert(@backingInt(entry.id) == i);
        std.debug.assert(entry.rule_code.len == 8);
        std.debug.assert(entry.summary.len > 0);
        std.debug.assert(entry.priority >= 50 and entry.priority <= 100);
        std.debug.assert(RULE_CODE_MAP.get(entry.rule_code).? == entry.id);
        combined_mask |= entry.id.bitMask();
    }
    std.debug.assert(combined_mask == ALL_UPGRADE_RULES_MASK);
}

comptime {
    verifyCatalogInvariantsComptime();
}

// ------------------------------------- PUBLIC API --------------------------------------

// ----------------------- Lookup Helpers -----------------------

/// Resolves a canonical `"UR-XX-YY"` rule code string to its `UpgradeRuleId` in $O(1)$ time.
pub inline fn lookupUpgradeRule(rule_code: []const u8) ?UpgradeRuleId {
    return RULE_CODE_MAP.get(rule_code);
}

/// Resolves a canonical `"UR-XX-YY"` rule code string directly to its `UpgradeRuleDescriptor` in $O(1)$ time.
pub inline fn resolveUpgradeRuleDescriptor(rule_code: []const u8) ?UpgradeRuleDescriptor {
    return (RULE_CODE_MAP.get(rule_code) orelse return null).asDescriptor();
}

// ------------------------- Unit Tests -------------------------

test "test_upgrade_rule_catalog_dr21_through_dr32_parity_and_o1_lookup" {
    try std.testing.expectEqual(@as(usize, 49), UPGRADE_RULE_CATALOG.len);
    try std.testing.expectEqual(@as(u8, 4), MAX_SYNERGY_PASSES);
    try std.testing.expectEqual(@as(u64, (@as(u64, 1) << 49) - 1), ALL_UPGRADE_RULES_MASK);

    var dr21_count: usize = 0;
    var dr22_count: usize = 0;
    var dr23_count: usize = 0;
    var dr24_count: usize = 0;
    var dr26_count: usize = 0;
    var dr29_count: usize = 0;
    var dr30_count: usize = 0;
    var dr31_count: usize = 0;
    var dr32_count: usize = 0;
    var tier0_count: usize = 0;
    var tier1_count: usize = 0;
    var tier2_count: usize = 0;
    var tier3_count: usize = 0;
    var mask_union: u64 = 0;

    for (UPGRADE_RULE_CATALOG, 0..) |descriptor, i| {
        const roundtrip_id = UpgradeRuleId.fromInt(@intCast(i)).?;
        try std.testing.expectEqual(descriptor.id, roundtrip_id);
        try std.testing.expectEqual(descriptor.id, lookupUpgradeRule(descriptor.rule_code).?);
        try std.testing.expectEqualStrings(descriptor.rule_code, descriptor.id.asRuleCode());
        try std.testing.expectEqual(
            descriptor.id,
            resolveUpgradeRuleDescriptor(descriptor.rule_code).?.id,
        );
        mask_union |= descriptor.id.bitMask();

        switch (descriptor.wave) {
            .dr21_phase75 => {
                dr21_count += 1;
                try std.testing.expectEqualStrings("DR-21", descriptor.wave.asSpecCode());
            },
            .dr22_phase76 => {
                dr22_count += 1;
                try std.testing.expectEqualStrings("DR-22", descriptor.wave.asSpecCode());
            },
            .dr23_phase106 => {
                dr23_count += 1;
                try std.testing.expectEqualStrings("DR-23", descriptor.wave.asSpecCode());
            },
            .dr24_phase111b => {
                dr24_count += 1;
                try std.testing.expectEqualStrings("DR-24", descriptor.wave.asSpecCode());
            },
            .dr26_phase114a => {
                dr26_count += 1;
                try std.testing.expectEqualStrings("DR-26", descriptor.wave.asSpecCode());
            },
            .dr29_phase114a => {
                dr29_count += 1;
                try std.testing.expectEqualStrings("DR-29", descriptor.wave.asSpecCode());
            },
            .dr30_phase114a => {
                dr30_count += 1;
                try std.testing.expectEqualStrings("DR-30", descriptor.wave.asSpecCode());
            },
            .dr31_phase114a => {
                dr31_count += 1;
                try std.testing.expectEqualStrings("DR-31", descriptor.wave.asSpecCode());
            },
            .dr32_phase114a => {
                dr32_count += 1;
                try std.testing.expectEqualStrings("DR-32", descriptor.wave.asSpecCode());
            },
        }
        switch (descriptor.tier) {
            .tier0_workspace_layout => {
                tier0_count += 1;
                try std.testing.expect(!descriptor.tier.isSemantic());
                try std.testing.expectEqual(@as(u8, 0), descriptor.tier.asNumber());
                try std.testing.expectEqualStrings("Tier 0 Workspace Layout", descriptor.tier.asLabel());
            },
            .tier1_token_shim => {
                tier1_count += 1;
                try std.testing.expect(!descriptor.tier.isSemantic());
                try std.testing.expectEqual(@as(u8, 1), descriptor.tier.asNumber());
            },
            .tier2_cst_pattern => {
                tier2_count += 1;
                try std.testing.expect(!descriptor.tier.isSemantic());
                try std.testing.expectEqual(@as(u8, 2), descriptor.tier.asNumber());
            },
            .tier3_semantic_modernizer => {
                tier3_count += 1;
                try std.testing.expect(descriptor.tier.isSemantic());
                try std.testing.expectEqual(@as(u8, 3), descriptor.tier.asNumber());
            },
        }
    }

    try std.testing.expectEqual(ALL_UPGRADE_RULES_MASK, mask_union);
    try std.testing.expectEqual(@as(usize, 8), dr21_count);
    try std.testing.expectEqual(@as(usize, 7), dr22_count);
    try std.testing.expectEqual(@as(usize, 7), dr23_count);
    try std.testing.expectEqual(@as(usize, 7), dr24_count);
    try std.testing.expectEqual(@as(usize, 4), dr26_count);
    try std.testing.expectEqual(@as(usize, 3), dr29_count);
    try std.testing.expectEqual(@as(usize, 6), dr30_count);
    try std.testing.expectEqual(@as(usize, 1), dr31_count);
    try std.testing.expectEqual(@as(usize, 6), dr32_count);
    try std.testing.expectEqual(@as(usize, 1), tier0_count);
    try std.testing.expectEqual(@as(usize, 8), tier1_count);
    try std.testing.expectEqual(@as(usize, 25), tier2_count);
    try std.testing.expectEqual(@as(usize, 15), tier3_count);

    try std.testing.expectEqual(@as(?UpgradeRuleId, null), UpgradeRuleId.fromInt(49));
    try std.testing.expectEqual(@as(?UpgradeRuleId, null), lookupUpgradeRule("UR-99-99"));
    try std.testing.expectEqual(@as(?UpgradeRuleDescriptor, null), resolveUpgradeRuleDescriptor(""));

    // Spot-check key `DR-22`–`DR-32` and `DR-26` diagnostic associations and priorities:
    const ur2200 = lookupUpgradeRule("UR-22-00").?.asDescriptor();
    try std.testing.expectEqual(DiagnosticCode.e0113_retired_logical_and, ur2200.related_diagnostic.?);
    try std.testing.expectEqual(@as(u8, 100), ur2200.priority);

    const ur2400 = lookupUpgradeRule("UR-24-00").?.asDescriptor();
    try std.testing.expectEqual(DiagnosticCode.e0118_block_doc_comment_forbidden, ur2400.related_diagnostic.?);
    try std.testing.expectEqual(@as(u8, 100), ur2400.priority);

    const ur2403 = lookupUpgradeRule("UR-24-03").?.asDescriptor();
    try std.testing.expectEqual(DiagnosticCode.e0239_retired_layout_or_link_attribute, ur2403.related_diagnostic.?);
    try std.testing.expectEqual(@as(u8, 95), ur2403.priority);

    const ur2405 = lookupUpgradeRule("UR-24-05").?.asDescriptor();
    try std.testing.expectEqual(DiagnosticCode.w0333_redundant_private_contract, ur2405.related_diagnostic.?);
    try std.testing.expectEqual(@as(u8, 60), ur2405.priority);

    const ur2406 = lookupUpgradeRule("UR-24-06").?.asDescriptor();
    try std.testing.expectEqual(DiagnosticCode.w0202_non_idiomatic_construct, ur2406.related_diagnostic.?);
    try std.testing.expectEqual(@as(u8, 55), ur2406.priority);

    const ur2902 = lookupUpgradeRule("UR-29-02").?.asDescriptor();
    try std.testing.expect(ur2902.related_diagnostic == null);
    try std.testing.expectEqual(@as(u8, 96), ur2902.priority);

    const ur3000 = lookupUpgradeRule("UR-30-00").?.asDescriptor();
    try std.testing.expectEqual(UpgradeEngineTier.tier0_workspace_layout, ur3000.tier);
    try std.testing.expectEqual(DiagnosticCode.e0023_invalid_or_missing_module_file, ur3000.related_diagnostic.?);

    const ur2600 = lookupUpgradeRule("UR-26-00").?.asDescriptor();
    try std.testing.expectEqual(DiagnosticCode.e0241_retired_eq_fn_body, ur2600.related_diagnostic.?);
    try std.testing.expectEqual(@as(u8, 98), ur2600.priority);
}
