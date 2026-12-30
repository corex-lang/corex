//! CoreX Stage 0 Fast Inner-Loop Verification Runner (`tests/test_runner_fast.zig`)
//!
//! Aggregates all deterministic unit tests (`tests/unit/`), negative lint/safety tests
//! (`tests/compile_fail/`), golden snapshot tests (`tests/snapshots/`), and repository drift
//! guards (`tests/drift/`) while deferring the 19 multi-million-iteration PRNG fuzz suites
//! (`tests/fuzz/`) to the end-of-phase `zig build test` gate.
//!
//! Invoked via `zig build test-fast` in `ReleaseSafe` mode (preserving 100% of runtime bounds
//! and overflow traps at 15x–20x the execution speed of `-O0` Debug builds).

const std = @import("std");

// ------------------------------------- PUBLIC API --------------------------------------

/// Unit tests for `mem_foundation.zig` (typed 32-bit handles, `Span`, `BumpArena`, `StringInterner`).
pub const mem_foundation_test = @import("unit/mem_foundation_test.zig");
/// Unit tests for `vfs_sourcemap.zig` (`PackageId`, `.cxtree` headers, `LineIndex`, `VfsSourceMap`).
pub const vfs_sourcemap_test = @import("unit/vfs_sourcemap_test.zig");
/// Unit tests for `syntax_arenas.zig` (`TokenBuffer`, `LosslessCstArena`, `AstArena`).
pub const syntax_arenas_test = @import("unit/syntax_arenas_test.zig");
/// Unit tests for `lexer.zig` (123 `TokenKind`s, 9 `TriviaKind`s, casing, literals, lossless CST).
pub const lexer_test = @import("unit/lexer_test.zig");
/// Unit tests for `parser.zig` (lossless CST/AST, 14 Pratt tiers, showcases, recovery, incremental).
pub const parser_test = @import("unit/parser_test.zig");
/// Unit tests for `query_db.zig` (`CompilerDb`, 14-stage pipeline, Early Cutoff, Durability, `ItemTree`).
pub const query_db_test = @import("unit/query_db_test.zig");
/// Unit tests for `fmt_engine.zig` (`DocInst`, `DocArena`, `DocRenderer`, `corex fmt`, `--fix`).
pub const fmt_engine_test = @import("unit/fmt_engine_test.zig");
/// Unit tests for `symbol_resolver.zig` (`ScopeArena`, `SymbolTable`, `use`, `E0403`, `E0408`, `E0409`, `W0402`).
pub const symbol_resolver_test = @import("unit/symbol_resolver_test.zig");
/// Unit tests for `type_system.zig` (`InternPool`, `TypeGroupMask`, `E0400`–`E0415`, `W0401`, `E0502`).
pub const type_system_test = @import("unit/type_system_test.zig");
/// Unit tests for `hir.zig` (18B SoA `HirNode`, `BitSpec`, all 12 `AST -> HIR` desugarings, `renderHir`).
pub const hir_test = @import("unit/hir_test.zig");
/// Unit tests for `mir.zig` (Block-Arg SSA `MirSsaBuilder`, `switch_int`, `defer`, `subscript`, `V1`–`V6`).
pub const mir_test = @import("unit/mir_test.zig");
/// Unit tests for `mir_sast.zig` (3-tier ownership, NLL, `ElaborateDrops`, `FnRegionSummary`, Pentagon BCE, `E03xx`/`W03xx`).
pub const mir_sast_test = @import("unit/mir_sast_test.zig");
/// Unit tests for `mir_vm.zig` (`SymbolicPtr`, `VmValueRepr`, `E0501`–`E0510`, 9 reflection intrinsics, `.rodata`).
pub const mir_vm_test = @import("unit/mir_vm_test.zig");
/// Unit tests for `mir_opt.zig` (`LayoutShapeKey`, `--dev` `D1`–`D5`, `--release` `R1`–`R6`, `W0501`, `ICF`).
pub const mir_opt_test = @import("unit/mir_opt_test.zig");
/// Unit tests for `codegen_abi.zig` (`TargetSpec`, `TypeLayoutResolver`, `AbiClassifier`, Phase 7 intrinsics, `E0006`–`E0008`).
pub const codegen_abi_test = @import("unit/codegen_abi_test.zig");
/// Unit tests for `codegen_dev_seam.zig` (`< 200` LOC seam, `.cx_dev_meta`, `FieldHash64`, `D-10A` cache invalidation).
pub const codegen_dev_seam_test = @import("unit/codegen_dev_seam_test.zig");
/// Unit tests for `codegen_c.zig` (Tier A ISO C99 emitter, `zero_pad: true`, `@soa`, `--dev` GOT, native execution).
pub const codegen_c_test = @import("unit/codegen_c_test.zig");
/// Unit tests for `codegen_llvm.zig` (Tier B LLVM 20–23 IR emitter, `swifterror`, MVS, Pentagon, `--fuzz`).
pub const codegen_llvm_test = @import("unit/codegen_llvm_test.zig");
/// Unit & 4-tier differential tests for Stage-1 minimal `core` (`core/**/*.cx`).
pub const core_stdlib_test = @import("unit/core_stdlib_test.zig");
/// Unit & CLI end-to-end tests for `diff_oracle.zig` and Phase 7 subcommands (`build`, `run`, `test --diff-backends`).
pub const diff_oracle_test = @import("unit/diff_oracle_test.zig");
/// Comprehensive Phase 8 11-target cross-compilation, C11/C23 FFI, `async`/`await`, & SAST safety suite.
pub const phase8_test = @import("unit/phase8_test.zig");
/// Comprehensive Phase 9 package manager, global CAS cache, MVS/PubGrub, `.cxi`, & supply-chain sandbox suite.
pub const phase9_pkg_test = @import("unit/phase9_pkg_test.zig");
/// Comprehensive Phase 10 built-in LSP 3.17 server (`corex lsp`) end-to-end verification suite.
pub const phase10_lsp_test = @import("unit/phase10_lsp_test.zig");
/// Comprehensive Phase 10 `corex check` (`--fix`, `--deny-warnings`, `--caps`, `--explain-caps`) & `corex upgrade` suite.
pub const phase10_check_upgrade_test = @import("unit/phase10_check_upgrade_test.zig");
/// Comprehensive Phase 11.1 (`STD-01` Mandatory Step 1) compiler seam, intrinsics, SAST, & 4-tier parity suite.
pub const phase11_std01_step1_test = @import("unit/phase11_std01_step1_test.zig");
/// Comprehensive Phase 11.1 (`STD-01` Step 2) `stdlib/cx/` foundation, fat-slice ABI, & 4-tier parity suite.
pub const phase11_std01_step2_test = @import("unit/phase11_std01_step2_test.zig");
/// Comprehensive Phase 11.1 (`STD-01` §3.3) 5-gate architectural prover & Stage-4 red-team regression suite.
pub const phase11_std01_gates_test = @import("unit/phase11_std01_gates_test.zig");
/// Comprehensive Phase 11.1c (`RDG-25` Step 3A) Lexer, Parser/CST, and `SymbolTable` single-pass lint rules suite.
pub const phase11_step3a_lints_test = @import("unit/phase11_step3a_lints_test.zig");
/// Comprehensive Phase 11.1c (`RDG-25` Step 3B) `TypeChecker`, Idiom Audit, and `MIR` single-pass lint rules suite.
pub const phase11_step3b_lints_test = @import("unit/phase11_step3b_lints_test.zig");
/// Exhaustive Phase 11.1c (`DR-25` §4.4) 64-rule matrix, `<= 2`-pass `--fix`, `CRLF`, `CompiledGlob64`, & `W0413` suite.
pub const dr25_all_44_rules_test = @import("compile_fail/lint/dr25_all_44_rules_test.zig");
/// Stage 3 Red-Team (`[BUG-01]`–`[BUG-12]`), `E0302` shared-ref move soundness, & CLI/LSP polish regression suite.
pub const phase11_dr25_redteam_regressions_test = @import("unit/phase11_dr25_redteam_regressions_test.zig");
/// Comprehensive Phase 11.2a (`STD-02` Mandatory Step 1) compiler seams, `core.sys` & `MirVm` shims suite.
pub const phase11_std02_step1_test = @import("unit/phase11_std02_step1_test.zig");
/// Comprehensive Phase 11.2a (`STD-02` §2 & §3.3) 7-gate verification, `SimReactor` & negative safety suite.
pub const phase11_std02_gates_test = @import("unit/phase11_std02_gates_test.zig");
/// Comprehensive Phase 11.2b (`STD-03` Mandatory Step 1) compiler seams, SIMD, async, & `MirVm` shims suite.
pub const phase11_std03_step1_test = @import("unit/phase11_std03_step1_test.zig");
/// Comprehensive Phase 11.2b (`STD-03` §4) 4-tier KATs, `SimReactor`, loopback TLS/HTTP, & negative safety suite.
pub const phase11_std03_gates_test = @import("unit/phase11_std03_gates_test.zig");
/// Comprehensive Phase 11.3 (`STD-04` Mandatory Step 1A) reflection, `@derive`, `@black_box`, `@no_fuzz_instrument`, & `1024-byte` TLS suite.
pub const phase11_std04_step1_test = @import("unit/phase11_std04_step1_test.zig");
/// Comprehensive Phase 11.3 (`STD-04` Mandatory Step 1B) OS TTY/Winsize, `get_var_buf`, `AllocTelemetryTls`, & CLI runner suite.
pub const phase11_std04_step1b_test = @import("unit/phase11_std04_step1b_test.zig");
/// Comprehensive Phase 11.3 (`STD-04` §5) 6-gate CLI, Serde, `--sim`/`--fuzz`, `bench` MAD, footprint, & regression suite.
pub const phase11_std04_gates_test = @import("unit/phase11_std04_gates_test.zig");
/// Comprehensive Phase 11.3 (`STD-04`) `corex lsp` hover, completion, diagnostics, symbols, CodeLens, & `didChange` suite.
pub const phase11_std04_lsp_test = @import("unit/phase11_std04_lsp_test.zig");
/// Comprehensive Phase 11.4a (`DR-26`, `DR-29`–`DR-32`) grammar, `1 File == 1 Module` VFS, & 20-rule `corex upgrade` suite.
pub const phase114a_grammar_vfs_upgrade_test = @import("unit/phase114a_grammar_vfs_upgrade_test.zig");
/// Exhaustive Phase 11.4b (`DR-26`, `DR-31`) negative `compile_fail` (`E0255`–`E0259`, `E0444`–`E0455`, `E0523`) suite.
pub const phase114b_compile_fail_test = @import("compile_fail/phase114b_compile_fail_test.zig");
/// Comprehensive Phase 11.4c (`DR-27`, `DR-29` `ADR-29C`, `DR-33`) `DocAst`, 10-rule docstring lint, & `DR-33` `use` suite.
pub const phase114c_doc_ast_check_use_test = @import("unit/phase114c_doc_ast_check_use_test.zig");
/// Comprehensive Phase 11.4d (`DR-28` `ADR-28A`–`ADR-28D`) NDJSON/SARIF, `--explain`, `.cxd`, `corex doc`, & `corex init` suite.
pub const phase114d_cli_doc_ndjson_test = @import("unit/phase114d_cli_doc_ndjson_test.zig");
/// Comprehensive Phase 11.4e (`STD-08`, `SW-034`, `SW-005`) `color`, `ansi`, `cli` v2, LSP swatches, `plural`, & `time` suite.
pub const phase114e_std08_test = @import("unit/phase114e_std08_test.zig");
/// Comprehensive Phase 11.4f (`STD-09`) `Path`/`PathBuf`, `/` seam, Russ Cox glob/walk/`TempDir`, & `PURE` batteries suite.
pub const phase114f_std09_test = @import("unit/phase114f_std09_test.zig");
/// Comprehensive Phase 11.4g scoped `with`, `for … in own[?]`, wishlist (`SW-028`–`SW-050`), & 4-tier regression suite.
pub const phase114g_lang_stdlib_test = @import("unit/phase114g_lang_stdlib_test.zig");
/// Comprehensive Phase 11.4g `corex lsp` custom operator tokens, `@attr(key:)` IntelliSense, `W0401` fading, & `didChange` suite.
pub const phase114g_lsp_ide_test = @import("unit/phase114g_lsp_ide_test.zig");
/// Comprehensive Phase 11.4h (`DR-34` `ADR-34A` & `ADR-34B`) `key=val`/`key=`, `[T; _]`, 4-tier, LSP, & 11 Red-Team regressions suite.
pub const phase114h_dr34_test = @import("unit/phase114h_dr34_test.zig");
/// Unit tests for `diag/diagnostic.zig` and `diag/renderer.zig` (`DiagnosticSink`, `TransactionalPatcher`).
pub const diagnostic_test = @import("unit/diagnostic_test.zig");
/// Unit tests for `cli/style.zig`, `cli/box_draw.zig`, and `cli/router.zig`.
pub const cli_router_test = @import("unit/cli_router_test.zig");
/// Unit tests for `bench/harness.zig` (`computeStats`, `runCase`, `renderResultsTable`).
pub const bench_harness_test = @import("unit/bench_harness_test.zig");
/// Golden `.snap` snapshot tests for CLI help, token streams, diagnostics, `fmt`, `query_db`, and `MIR`/`SAST`.
pub const snapshot_test = @import("snapshots/snapshot_test.zig");
/// Repository-wide drift guards (zero colored emojis, CLI parity, diagnostic catalog, `<= 150` col format).
pub const drift_guard_test = @import("drift/drift_guard_test.zig");

test "test_runner_references_all_fast_verification_suites" {
    std.testing.refAllDecls(@This());
    _ = mem_foundation_test;
    _ = vfs_sourcemap_test;
    _ = syntax_arenas_test;
    _ = lexer_test;
    _ = parser_test;
    _ = query_db_test;
    _ = fmt_engine_test;
    _ = symbol_resolver_test;
    _ = type_system_test;
    _ = hir_test;
    _ = mir_test;
    _ = mir_sast_test;
    _ = mir_vm_test;
    _ = mir_opt_test;
    _ = codegen_abi_test;
    _ = codegen_dev_seam_test;
    _ = codegen_c_test;
    _ = codegen_llvm_test;
    _ = core_stdlib_test;
    _ = diff_oracle_test;
    _ = phase8_test;
    _ = phase9_pkg_test;
    _ = phase10_lsp_test;
    _ = phase10_check_upgrade_test;
    _ = phase11_std01_step1_test;
    _ = phase11_std01_step2_test;
    _ = phase11_std01_gates_test;
    _ = phase11_step3a_lints_test;
    _ = phase11_step3b_lints_test;
    _ = dr25_all_44_rules_test;
    _ = phase11_dr25_redteam_regressions_test;
    _ = phase11_std02_step1_test;
    _ = phase11_std02_gates_test;
    _ = phase11_std03_step1_test;
    _ = phase11_std03_gates_test;
    _ = phase11_std04_step1_test;
    _ = phase11_std04_step1b_test;
    _ = phase11_std04_gates_test;
    _ = phase11_std04_lsp_test;
    _ = phase114a_grammar_vfs_upgrade_test;
    _ = phase114b_compile_fail_test;
    _ = phase114c_doc_ast_check_use_test;
    _ = phase114d_cli_doc_ndjson_test;
    _ = phase114e_std08_test;
    _ = phase114f_std09_test;
    _ = phase114g_lang_stdlib_test;
    _ = phase114g_lsp_ide_test;
    _ = phase114h_dr34_test;
    _ = diagnostic_test;
    _ = cli_router_test;
    _ = bench_harness_test;
    _ = snapshot_test;
    _ = drift_guard_test;
}
