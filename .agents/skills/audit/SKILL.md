---
name: audit
description: Performs an end-to-end quality, soundness, performance, simplification, de-duplication, and rule-compliance audit across the CoreX codebase.
---

# Audit

Use this skill to execute systematic soundness, performance, standards-compliance, and holistic simplification/de-duplication audits across the `corex` repository, apply verified fixes, and validate the build, test, and benchmark suites.

---

## 1. Two Audit Modes

Select the mode matching the active milestone:

1.  **Mode A – Per-Phase Verification & Compliance Gate (Default After Individual Phases):**
    -   Audits all files added or modified in the phase just completed for soundness holes, resource/cache bounds, data-oriented performance, and 100% adherence to `AGENTS.md` and the `docs`, `test`, `build`, and `bench` skills.
    -   **Zero Unnecessary Churn (Mode A Only):** If an untouched module already adheres strictly to `AGENTS.md` standards and optimal data-oriented idioms, do not rewrite it gratuitously during an incremental phase gate.
2.  **Mode B – Pre-Release Per-File `Carbon High` & End-to-End Release Audit (`Phase 12.8` / Major Releases):**
    -   **Layer A – Self-Dispatching Per-File Deep Audit Queue (`1` File per Session, Tracked in `.agents/RELEASE_AUDIT.md`):** Every production file across `core/`, `stdlib/cx/`, `compiler/`, `bootstrap.c`, and `../vscode-ext-corex/src/` is listed in topological dependency order as `- [ ]` rows (with files `> 3,500` LOC pre-split into `[Part 1/2]` and `[Part 2/2]` rows) so the user only needs to prompt `"Do the next audit"` in each new session. The agent automatically claims the first `- [ ]` row, audits it line-by-line (never skimming multiple modules at once), **executes all unambiguously superior bug fixes, optimizations, refactors, and test additions directly** without pausing for rubber-stamp confirmation (asking the user **only** on genuinely ambiguous user-facing syntax, public `cx.*` API, or CLI contract trade-offs), validates via sub-minute targeted checks (`corex fmt --check <file.cx>`, `corex check --internal-core --sast-strict --deny-warnings <file.cx>`, `corex test <file.cx>`, and `corex bench -q <file.cx>`), logs any cross-file deduplication candidates into `.agents/RELEASE_AUDIT.md` §`Cross-Module Unification Queue`, marks the row `- [x]` with a 1-line summary, and flips `.agents/ORCHESTRATION.md` to `Phase 12.8-X1` once the final `- [ ]` row completes.
    -   **Layer B – Cross-Cutting Unification, CLI Matrix & Bootstrap Gates (`Phase 12.8-X1`–`12.8-X3`):** Eliminates cross-module duplication recorded during Layer A, verifies `< 1 MB` toolchain / `< 10 KB` freestanding `wasm32` / `< 150 MB` per-100K-LOC RSS budgets, tests 100% of CLI subcommands × `-x`/`--lower-kebab-case` flags × `--format` modes × exit codes, and runs the full 4-tier `--diff-backends`, `--sim`, `--fuzz`, C/Rust benchmark, and C99 cold-bootstrap `stage2 === stage3` gates.

---

## 2. Preparation & Multi-Subagent Execution

1.  **Load Canonical Rules (SSOT):** Read `AGENTS.md`, `docs`, `test`, `build`, and `bench` skills before starting. Never guess rules from memory.
2.  **Multi-Perspective Verification:** Spawn dedicated subagents to inspect the target slice independently for:
    -   **Architectural & Soundness Flaws:** Type system holes, lifetime/memory verifier false negatives or false positives, ABI mismatches, integer overflow in span/offset math, UTF-8/UTF-16 boundary bugs, and cross-OS path edge cases.
    -   **Performance, Footprint & Allocation Bottlenecks:** Unnecessary heap allocations in hot passes, linear scans instead of $O(1)$ lookup tables/bitsets, eager startup initialization, struct padding bloat, and cold/dead code inflating binary size.
    -   **Simplification & Cross-Module Unification (Mode B):** Duplicated CST/AST/IR walkers, comment/trivia scanners, path/URI helpers, or string/slice routines across sibling modules that should be unified into a single shared helper; verbose hand-rolled logic replaceable by cleaner `stdlib/cx/` primitives; and inconsistent parameter ordering (`/` & `*` zones), error types, or method names across `stdlib/cx/*`.
    -   **Standards & Style Compliance:** Naming rules, single-use variable inlining, condition-scoped bindings, section separators, doc comments, and CLI monochrome glyph enforcement.

---

## 3. Audit Checklist

### A. Soundness, Safety & Bounded Resources

-   Verify all rules in **`AGENTS.md` Sections 1 & 2**.
-   Confirm zero unchecked casts or blanket ignore pragmas exist.
-   Verify that parser recursion, type inference depth, comptime evaluation steps, and LRU caches have explicit hard upper bounds (bounded by both entry count **and** byte size).
-   Verify that every error recovery path in the lexer, parser, and type checker produces a valid tombstone/error node without cascading panics.

### B. Performance, Footprint & Data-Oriented Idioms

-   Confirm AST/IR nodes use arena allocation and compact ID handles (`u32`) rather than pointer-heavy heap allocations, and verify struct field ordering minimizes alignment padding and hot-loop cache misses.
-   Verify all membership checks use hash sets, bitsets, or static lookup tables (`AGENTS.md` Section 2).
-   Eliminate intermediate array/iterator allocations and `+=` string concatenations inside loops.
-   Verify zero backward-compatibility or legacy syntax branches exist (`Zero-Legacy Philosophy`).
-   In **Mode B**, consolidate duplicate helpers across sibling compiler/tooling passes (`fmt`, `check`, `upgrade`, `lsp`, frontend, IR, backends), delete unreachable internal dead code, and verify tree-shaking and stripped binary size stay within budget.

### C. Code Structure, Naming & Expression Hygiene

-   Verify all rules in **`AGENTS.md` Section 6**:
    -   Canonical section order (`TYPES`, `CONSTS`, `INTERNALS`, `PUBLIC API`, `MAIN`) with exact 90-char / 65-char separators (verified in both UTF-8 bytes and Unicode codepoints).
    -   Zero cryptic single-letter variable names (except `i`, `j`, `k`, `n`, `x`, `y`, `z`, `w` per `AGENTS.md` §6).
    -   Idiomatic CoreX naming (`as_…` / `to_…` / `into_…` 3-tier views & conversions, `parse_…` vs. `extract_…`, `is_…`/`has_…` predicate functions with concise boolean struct/attribute keys, noun property getters without `get_` noise, and `resolve_path` / `resolve_or_create_path`).
    -   Zero single-use temporary variables; condition-scoped bindings inlined; `else if` / `match` / `switch` mutual exclusion.

### D. CLI Aesthetics, Documentation & Comments

-   Verify all rules in **`AGENTS.md` Sections 5 & 7** and the **`docs` Skill**:
    -   Zero colored emojis anywhere in code, CLI strings, diagnostics, or docs; only monochrome Unicode symbols (`╭`, `│`, `╰`, `├`, `─`, `▸`, `•`, `✓`, `✗`, `⚠`) with ANSI colors.
    -   Single-line-first `<= 150` column doc comments and comments, standalone comments ending in `:` (with `;` replacing mid-sentence prose colons), inline comments ending in `.`, `[1]` step numbering, and Unicode ellipsis `…`.

---

## 4. Post-Audit Verification

1.  **During Mode B Layer-A Per-File Sessions (Sub-Minute Loop):** Claim the first `- [ ]` row in `.agents/RELEASE_AUDIT.md`, apply all clear bug/soundness/performance/simplification fixes directly (asking the user only if a genuine surface-design ambiguity exists), run targeted `corex fmt --check <file.cx>`, `corex check --internal-core --sast-strict --deny-warnings <file.cx>`, `corex test <file.cx>`, and (when hot paths or layouts change) `corex bench -q <file.cx>`, record any cross-file unification items in `Cross-Module Unification Queue`, mark the row `- [x]` with a 1-line summary + `Progress: X / N audited (next: <path>)`, and advance `.agents/ORCHESTRATION.md` to `Phase 12.8-X1` when `X == N`.
2.  **During Mode A Phase Gates & Mode B Layer-B Checkpoints:** Run the full formatter, linter, SAST, unit, snapshot, `compile_fail`, 4-tier `--diff-backends` (`test` skill), Stage 0/1 → Stage 2 → Stage 3 `stage2 === stage3` SHA-256 reproducibility (`build` skill), and statistical benchmark suites (`bench` skill).

---

## 5. Audit Summary Format

Conclude every audit with a concise report grouped into:

-   **Soundness & Bug Fixes:** Edge cases, memory/lifetime checks, or recovery bugs fixed (with deterministic regression test names).
-   **Simplification, De-Duplication & Footprint Wins (Mode B):** Consolidated helpers, simplified control flow, unified APIs, and LOC / binary-size reductions.
-   **Performance & Allocation Improvements:** Arena/buffer reuse, lookup tables, struct layout, or loop optimizations applied.
-   **Style, Documentation & Rule Compliance:** Naming, inlining, comment formatting, or separator fixes.
-   **Verified Clean Modules:** Modules inspected and confirmed 100% compliant without changes.
