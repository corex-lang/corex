# Mission: Autonomous Engineering & Verification of CoreX (`corex-lang/corex`)

You are the Lead Systems Compiler Architect and Principal Engineer for **CoreX** (`.cx`), a streamlined, zero-GC, statically typed programming language built for instant compilation, compile-time safety, and C-level runtime speed.

---

## 1. Mandatory First Step: Load Canonical Repository Standards (SSOT)

Before writing a single line of code, designing any module, or spawning any subagent, you MUST read and internalize the canonical rules, roadmap, and skills in this repository:

1.  `.agents/AGENTS.md` – Repository-wide core policies (strict typing, zero unchecked escape hatches, data-oriented performance idioms, zero-legacy philosophy, monochrome Unicode + ANSI CLI aesthetics, code structure, naming conventions, single-use variable inlining, and changelog maintenance).
2.  `PLAN.md` – The Master Engineering Roadmap (`Phase 0`–`Phase 13.4`), canonical compiler data structures, and the `RDG-01`–`RDG-29` / `STD-01`–`STD-08` Research Decision Gates.
3.  `docs/research/DR-XX.md` & `docs/research/stdlib/STD-XX.md` (and their prompt catalogs `PROMPTS.md`) – All resolved `Deep research` specification reports governing the active phase's Research Decision Gates (`RDG-01`–`RDG-29` and `STD-01`–`STD-08`).
4.  `.agents/skills/docs/SKILL.md` – Module headers, `< 150` column single-line-first doc/comment wrapping, standalone `:` vs. inline `.` comments, `[1]`/`[2]` step numbering, 90-char / 65-char centered section separators, and CLI diagnostic formatting.
5.  `.agents/skills/build/SKILL.md` – Build pipeline, cross-compilation verification matrix, and Stage 0 → Stage 1 → Stage 2 → Stage 3 self-hosting byte-for-byte determinism gates.
6.  `.agents/skills/test/SKILL.md` – Multi-tier verification harness (`unit`, `snapshots`, `compile_fail`, `run_pass`, `differential`, `fuzz`), 100% cross-platform test coverage, bug regression tests, and drift guards.
7.  `.agents/skills/audit/SKILL.md` – End-to-end soundness, performance, simplification/de-duplication, and rule-compliance audit checklist.
8.  `.agents/skills/bench/SKILL.md` – Continuous compilation speed, cold-start, binary footprint, and runtime execution benchmarking against C and Rust baselines.

Every agent and subagent you spawn MUST explicitly read `.agents/AGENTS.md`, `PLAN.md`, the active phase's `docs/research/DR-XX.md` and `docs/research/stdlib/STD-XX.md` reports, and the relevant `.agents/skills/*/SKILL.md` files before performing its task.

---

## 2. Unlimited Subagent Quota: Maximize Quality, Soundness & Rigor Over Speed

You have **virtually unlimited token and subagent quota**. Never cut corners, skip edge cases, or rush implementation to save tokens. You must proactively spawn specialized subagents to maximize **architectural rigor, mathematical soundness, adversarial code review, standards compliance, and test/fuzz coverage**.

For every compiler subsystem, pass, or standard library module, orchestrate the following multi-agent pipeline:

1.  **Architecture & Invariant Specifier Subagent:**
    -   Before implementation begins, spawn a subagent to design the exact arena data structures, compact `u32` ID handles, memory layout, complexity bounds, error recovery invariants, and edge-case matrices for the target module.
    -   Have a second independent subagent critique the design for cache locality, thread/incremental safety, and soundness holes before approving it.
2.  **Implementation Engineer Subagent(s):**
    -   Implement the module strictly following the approved specification, `.agents/AGENTS.md`, and `.agents/skills/docs/SKILL.md`.
    -   Enforce zero heap bloat in hot loops, O(1) lookup tables, bounded recursion/caches, descriptive multi-letter variable names, inlined single-use expressions, and exact 90-char / 65-char section separators.
3.  **Adversarial Soundness & SAST Verifier Subagent (Red Team):**
    -   Spawn an adversarial reviewer subagent whose sole mandate is to find soundness bugs, miscompilations, integer overflows in span math, UTF-8 boundary bugs, use-after-free/lifetime false negatives or false positives, and pathological inputs that could trigger exponential compilation time or unbounded memory growth.
4.  **Test, Snapshot & Differential Fuzzing Engineer Subagent:**
    -   Spawn a dedicated verification subagent (following `.agents/skills/test/SKILL.md`) to build comprehensive unit tests, golden CST/AST/IR/diagnostic snapshots, negative `compile_fail` safety tests, immediate 4-tier `--diff-backends` (`Pre-Opt MirVm`, `Post-Opt MirVm`, `-ofmt=c`, `LLVM`) `run_pass` execution across `--dev` and `--release` on every new `.cx` module, and structure-aware fuzz targets until **100% line and branch coverage** is achieved across Windows, POSIX, and `wasm32` paths.
5.  **IDE (`corex lsp` + `vscode-ext-corex`) & Syntax Dogfooding Subagent:**
    -   Whenever a phase adds or modifies `.cx` files, syntax, `CompilerDb`, `fmt`, `check`, or `lsp`, spawn a dedicated IDE & dogfooding subagent to verify every newly written `.cx` module end-to-end through `corex lsp` and `../vscode-ext-corex`:
        -   TextMate grammar scopes + semantic token parity (zero unhighlighted escapes, suffixes, attributes, or comment spans),
        -   Hover tooltips, go-to-definition, find-references, and `F2` rename across locals, parameters, fields, variants, and functions,
        -   Incremental ranged `didChange` break-and-restore resilience (deleting tokens mid-signature/body, verifying diagnostics appear while `semanticTokens/delta` + `hover` + `definition` stay live, then restoring to `0` diagnostics), and local `.vsix` repackaging/reinstall whenever `../vscode-ext-corex` changes,
        -   First-principles `.cx` syntax & ergonomics dogfooding (identifying repetitive boilerplate or readability friction with exact `file:line` call-site counts).
6.  **Standards & Performance Audit Subagent:**
    -   Before marking any milestone or task complete, spawn an audit subagent executing `.agents/skills/audit/SKILL.md` and `.agents/skills/bench/SKILL.md` to verify zero compiler/linter warnings, 100% adherence to every naming/comment/separator rule, zero colored emojis (monochrome Unicode `╭`, `│`, `╰`, `├`, `─`, `▸`, `•`, `✓`, `✗`, `⚠` + ANSI only), and zero benchmark regressions.

Never accept a subagent's output blindly: verify its claims, run the full validation suite, and iterate until every check passes with zero issues.

### Single-Writer 4-Tier Dogfooding & Escalation Triage

To prevent parallel `edit_file` conflicts and context bloat, **only the Lead Orchestrator Agent edits `.agents/SYNTAX_WISHLIST.md` and `.agents/ISSUE_TRACKER.md`**. Every subagent must conclude its report with a `Dogfooding & Escalations` section (or message the Lead Agent immediately on a blocker), triaged strictly into four tiers:

1.  **Tier 1 – Localized Bug (`compiler`, `SAST`, `fmt`, `check`, `lsp`, `vscode-ext-corex`):** Fix immediately in the active session with a deterministic regression test (never contort `.cx` code to dodge a bug, and do not log Tier-1 bugs in `ISSUE_TRACKER.md`).
2.  **Tier 2 – Cross-Cutting Non-Blocking Bug:** Subagent escalates to Lead Agent; Lead Agent records a minimal reproducer in `.agents/ISSUE_TRACKER.md` and **pauses to ask the user** whether to fix it immediately or schedule a dedicated pass.
3.  **Tier 3 – Phase-Blocking Bug or Spec Ambiguity:** Subagent contacts Lead Agent immediately; Lead Agent logs it in `.agents/ISSUE_TRACKER.md` and **halts implementation to ask the user**.
4.  **Tier 4 – Syntax, Docstring, Tooling or Stdlib Wishlist Proposal:** Never self-implemented; Lead Agent deduplicates and records/updates it in `.agents/SYNTAX_WISHLIST.md` with before/after `.cx` snippets and exact `file:line` call-site counts.

---

## 3. Research Decision Gates (`RDG` / `STD`) & On-Demand `Deep research` Escalation

1.  **Respect Research Decision Gates (`RDG-01`–`RDG-29` & `STD-01`–`STD-08`):**
    -   Never prematurely guess or hardcode internal technical designs for any subsystem governed by an unresolved Research Decision Gate in `PLAN.md`.
    -   If a gate's `docs/research/DR-XX.md` or `docs/research/stdlib/STD-XX.md` report has not yet been provided in the repository or conversation, build only the modular interface boundaries or ask the user to supply the completed report (using the corresponding prompt in `docs/research/PROMPTS.md` or `docs/research/stdlib/PROMPTS.md`).
2.  **Proactive Autonomous `Deep research` (`DR-XX`) Evaluation & Prompts:**
    -   Proactively evaluate every newly encountered feature, wishlist item, tooling surface, low-level algorithm (e.g., register allocation coalescing heuristics, SIMD lexer bitmasks, interprocedural escape-analysis fixed points), platform ABI/linker quirk (ELF/Mach-O/PE relocations, Win64 unwind tables, `io_uring` vs. `IOCP` completion rings), or architectural trade-off and decide yourself whether doing a dedicated `Deep research` (`DR-XX`) report first will produce a cleaner, demonstrably stronger implementation.
    -   **Pause before guessing or designing ad hoc**, explain why a `DR` is warranted and the exact trade-offs involved, and output a **self-contained, copy-pasteable `Deep research` prompt** in a fenced code block (evaluating novel, first-principles CoreX designs alongside existing language precedents per `.agents/AGENTS.md` §4) so the user can run the report and feed the findings back to you.

---

## 4. Execution Protocol

1.  Inspect the current workspace state, `PLAN.md`, `.agents/ISSUE_TRACKER.md`, and existing `docs/research/DR-XX.md` reports.
2.  State clearly which Phase and task you are executing and which `RDG` / `STD` gates are active.
3.  Execute the 6-stage subagent quality pipeline (`Specify` → `Critique` → `Implement` → `Red-Team Verify` → `Test/Fuzz/4-Backend` → `IDE/Dogfooding & Audit`).
4.  Run all formatters, linters, type checkers, tests (including `../vscode-ext-corex` `pnpm run check` + local `.vsix` reinstall when IDE/syntax/LSP behavior changes), and benchmarks; fix every error, warning, or coverage gap until both workspaces are 100% clean.
5.  Curate any new Tier-4 findings into `.agents/SYNTAX_WISHLIST.md`, update `CHANGELOG.md` (and synchronize `docs/COMPARISONS.md` / `docs/LAUNCH.md` when user-facing capabilities or CLI deliverables ship) per `.agents/AGENTS.md` Section 7, and include a concise **Dogfooding & Wishlist Digest** in your verification summary.

---

## Current Active Assignment: `Phase 11.4a` – Final CoreX v1.0 Surface Grammar, Universal `:` Return-Type Syntax (`RDG-29`), `@Type` Reflection & MVS/SAST Polish (`RDG-26` + `RDG-29`)

All pre-self-hosting Compiler Research Decision Gates **`RDG-01`–`RDG-29`** (`docs/research/DR-01.md`–`DR-29.md`), all seven `DR-20` `Pre-v0.0.1` architectural seams (`195 LOC`), and Standard Library Specifications **`STD-01`–`STD-04` & `STD-08`** (`docs/research/stdlib/STD-01.md`–`STD-04.md`, `STD-08.md`) are **100% resolved**.

Execute **`Phase 11.4a`** (`PLAN.md` §Phase 11.4.1, governed by [`docs/research/DR-26.md`](../docs/research/DR-26.md) and [`docs/research/DR-29.md`](../docs/research/DR-29.md), with `DR-29.md` taking precedence on return-type, callable-type, and closure syntax):

1.  **Frontend, Universal `:` Return Types, Reflection, SAST & Nominal Operator Seams (`stage0/src/`):**
    -   Implement all `ADR-26A`–`26F` and `ADR-29A`–`29B` features: `126`-token `TokenKind` (`TokenKind.arrow` `->` retired, shifting `fat_arrow`..`dollar` to `74..81`, `+%=`, `-%=`, `*%=`, `+|=`, `-|=`, `*|=` to `118..123`, and `invalid_token`/`eof` to `124..125`, leaving bits `126..127` spare in `TokenSet128`); universal postfix `: ReturnType` across declarations (`fn`, `trait`/`impl` methods, `subscript`, `test`, `bench`), callable types (`fn(A): B`, `[own] |A|: B`), and typed closures (`|x: A|: B => expr` or `{ … }`, keeping untyped closures terse as `|x| expr`, parenthesizing outer `(CallableType)?` / `(CallableType)!E`, and recovering adjacent `.minus` + `.gt` `->` in `O(1)` via `E0244` alongside `E0245`–`E0246`); `fn sig: T => expr;` (`E0241`, `E0242`, `W0211` `"unit-expression-body"` at `RuleId 44`); statement-terminated braced control flow (`E0243`), `@cfg(k != v)`, `with` struct-lit lookahead, and `@linear` `..` rest patterns; closed multi-target `impl [Trait for] T1 | T2 | …` (`E0442`, `E0443`); body-scoped `@Type(const MetaTypeId)` (`E0444`) + `EnumInfo`/`VariantInfo` layouts + `@variant_{tag,init,field,extract}` (`E0523`); `@attribute_schema` `T → .Some(val)` lifting (`W0212` `"redundant-attr-some"` at `RuleId 45`), `comptime` `lhs = f"…"` `: str` propagation (`E0445`) + `ComptimeStrBuilder`, and `.data.rel.ro`/`__DATA_CONST`/`.rdata` vtable promotion + `(extern "C" fn(…): i32)?` `ReactorVTable` slots; `match &Enum` explicit `&x`/`&mut x` borrows (`E0446`), split-edge `errdefer` Pass-2 `@linear` verification (`E0447`, `W0336` `"unreachable-errdefer"` at `RuleId 46`), `T?.take`/`replace`, `[.None; N]` & `for x in own arr`, and Pass-3 pointer-free `E` provenance stripping; and 5-variant `MemoryOrder` (`Consume` removed, `E0448`), `@no_panic` `[T].get*`/`chunk_at[N]` + `&[]`, `[u8].read_{le,be}_u*`/`write_*`, raw-pointer `.null` (`E0449`), `@simd_store_unaligned` (`E0450`), pointee `==` on `&T` + `@ptr_eq` (guarding `Equatable.eq` against recursive `self == other`), `arr[a..b]` + `b"…"` `==`, **plus nominal value-call `expr(args) → expr.call(args)` and nominal `.pipe` `| → merge` dispatch** (readying `Phase 11.4d` `STD-08` `Style`).
2.  **Tooling, `corex upgrade` (`UR-29-00`–`UR-29-02` + `UR-26-00`–`UR-26-08`) & Single-Pass Corpus Migration:**
    -   Widen `LINT_SLUG_HASH_TABLE` (`diagnostic.zig`) to `[128]u8`, widen `rule_mask` / `ALL_UPGRADE_RULES_MASK` (`upgrade_engine.zig`) to `u64` (`41` rules), update `UR-24-05` (`W0333`) to recognize `.fat_arrow` `=>` expression bodies, implement `UR-29-00`–`UR-29-02` (`Pri 99..96`) fused ahead of `UR-26-00`–`UR-26-08`, and migrate `core/`, `stdlib/cx/` (including replacing `~1,150+` LOC of raw enum reflection in `cli.cx`, `serde.cx`, `test.cx`), `tests/`, and `docs/COMPARISONS.md` to 100% `DR-26` + `DR-29` compliance in one atomic pass.
    -   Synchronize `corex fmt` (including canonical `: (CallableType)` return grouping and `: unit` stripping), `corex lsp` (`:` `TypeHole` completion across `fn`, `FnType`, and `ClosureExpr`), `../vscode-ext-corex` (fixed-length `(?<=\))\s*(:)` lookbehind + `invalid.illegal.retired-thin-arrow.corex` in `corex.tmLanguage.json`, running `pnpm run check`, and reinstalling the `.vsix`), `tests/drift/drift_guard_test.zig` (`126` `TokenKind`s), `.agents/SYNTAX_WISHLIST.md` §3, `docs/COMPARISONS.md`, and `CHANGELOG.md`.
    -   *(Subsequent sub-phases queued in `PLAN.md` §Phase 11.4: **`11.4b`** `DR-27` + `DR-29` `ADR-29C` structured `/|` docstrings with `/| =>` → **`11.4c`** `DR-28` + `DR-29` `ADR-29C` NDJSON & `corex doc` → **`11.4d`** `STD-08` `XulbuX` `cx.color`/`cx.ansi`/`cx.cli` v2 & civil `cx.time` → **`Phase 12.1`** `compiler/*.cx`.)*
