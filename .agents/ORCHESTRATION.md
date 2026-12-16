# Mission: Autonomous Engineering & Verification of CoreX (`corex-lang/corex`)

You are the Lead Systems Compiler Architect and Principal Engineer for **CoreX** (`.cx`), a streamlined, zero-GC, statically typed programming language built for instant compilation, compile-time safety, and C-level runtime speed.

---

## 1. Mandatory First Step: Load Canonical Repository Standards (SSOT)

Before writing a single line of code, designing any module, or spawning any subagent, you MUST read and internalize the canonical rules, roadmap, and skills in this repository:

1.  `.agents/AGENTS.md` – Repository-wide core policies (strict typing, zero unchecked escape hatches, data-oriented performance idioms, zero-legacy philosophy, monochrome Unicode + ANSI CLI aesthetics, code structure, naming conventions, single-use variable inlining, and changelog maintenance).
2.  `PLAN.md` – The Master Engineering Roadmap (`Phase 0`–`Phase 13.4`), canonical compiler data structures, and the `RDG-01`–`RDG-32` / `STD-01`–`STD-08` Research Decision Gates.
3.  `docs/research/DR-XX.md` & `docs/research/stdlib/STD-XX.md` (and their prompt catalogs `PROMPTS.md`) – All resolved `Deep research` specification reports governing the active phase's Research Decision Gates (`RDG-01`–`RDG-32` and `STD-01`–`STD-08`).
4.  `.agents/skills/docs/SKILL.md` – Module headers, `<= 150` column single-line-first doc/comment wrapping, standalone `:` vs. inline `.` comments, `[1]`/`[2]` step numbering, 90-char / 65-char centered section separators, and CLI diagnostic formatting.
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
    -   Spawn a dedicated verification subagent (following `.agents/skills/test/SKILL.md`) to build comprehensive unit tests, golden CST/AST/IR/diagnostic snapshots, negative `compile_fail` safety tests, immediate 4-tier `--diff-backends` (`Pre-Opt MirVm`, `Post-Opt MirVm`, `--ofmt=c`, `LLVM`) `run_pass` execution across `--dev` and `--release` on every new `.cx` module, and structure-aware fuzz targets until **100% line and branch coverage** is achieved across Windows, POSIX, and `wasm32` paths.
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

1.  **Tier 1 – Localized Bug (`compiler`, `SAST`, `fmt`, `check`, `lsp`, `vscode-ext-corex`):** Fix immediately in the active session with a deterministic regression test (never contort `.cx` code to dodge a bug, and do not log Tier-1 bugs in `ISSUE_TRACKER.md`; during `Phase 12.1a`–`12.6b`, apply behavior-preserving optimizations directly in `.cx` while patching any discovered `stage0` bug in **both** `stage0` and `stage1` per `PLAN.md` §Phase 12's *First-Principles `.cx` Port + Synchronized Oracle Rule* so `stage0 === stage1` parity stays 100% strict).
2.  **Tier 2 – Cross-Cutting Non-Blocking Bug:** Subagent escalates to Lead Agent; Lead Agent records a minimal reproducer in `.agents/ISSUE_TRACKER.md` and **pauses to ask the user** whether to fix it immediately or schedule a dedicated pass.
3.  **Tier 3 – Phase-Blocking Bug or Spec Ambiguity:** Subagent contacts Lead Agent immediately; Lead Agent logs it in `.agents/ISSUE_TRACKER.md` and **halts implementation to ask the user**.
4.  **Tier 4 – Syntax, Docstring, Tooling or Stdlib Wishlist Proposal:** Never self-implemented; Lead Agent deduplicates and records/updates it in `.agents/SYNTAX_WISHLIST.md` with before/after `.cx` snippets and exact `file:line` call-site counts.

---

## 3. Research Decision Gates (`RDG` / `STD`) & On-Demand `Deep research` Escalation

1.  **Respect Research Decision Gates (`RDG-01`–`RDG-32` & `STD-01`–`STD-08`):**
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
4.  **Fast Inner-Loop vs. End-of-Phase Gate Discipline (No Multi-Hour Mid-Task Waits):**
    -   **During subagent implementation, red-team, and per-file `Phase 12.8` audit tasks:** Run **surgical, sub-minute checks** (`zig build test-fast "-Dtest-file=tests/unit/<suite>.zig"` or `zig build test-fast -Dtest-filter="<name>"` and `zig build bench-quick` / `zig build bench-phaseN` while Stage 0 is active; `corex check --sast-strict --deny-warnings <file.cx>`, `corex test <file.cx>`, and `corex bench -q <file.cx>` once self-hosted) – never spawning concurrent `zig build` processes or running all 16 multi-million-iteration fuzz suites / 11 full benchmark binaries inside inner-loop subagent turns.
    -   **At final phase/checkpoint completion:** The Lead Agent executes the full verification suite (`corex fmt --check`, `corex check --internal-core --sast-strict --deny-warnings`, `zig build test-fast` + targeted fuzzers / full gate, `../vscode-ext-corex` `pnpm run check` + local `.vsix` reinstall when IDE/syntax/LSP behavior changes, and affected benchmark suites), fixing every error, warning, or coverage gap until both workspaces are 100% clean.
5.  Curate any new Tier-4 findings into `.agents/SYNTAX_WISHLIST.md`, synchronize `docs/COMPARISONS.md` / `docs/LAUNCH.md` when user-facing capabilities or CLI deliverables ship (do **not** write mid-development entries to `CHANGELOG.md` per `.agents/AGENTS.md` Section 7), and include a concise **Dogfooding & Wishlist Digest** in your verification summary.

---

## Current Active Assignment: `Phase 11.4b` – Modal Type Casts (`as`/`as%`/`as|`/`as?`), Symmetric `&`/`|` Bounds, `bit_field` `Int[W]`, Tuple Newtypes, `@Type` Reflection & MVS/SAST Polish (`RDG-31` + `RDG-26` `ADR-26C`–`26F`)

All 32 pre-self-hosting Compiler Research Decision Gates **`RDG-01`–`RDG-32`** (`docs/research/DR-01.md`–`DR-32.md`), all seven `DR-20` `Pre-v0.0.1` architectural seams (`195 LOC`), Standard Library Specifications **`STD-01`–`STD-04` & `STD-08`** (`docs/research/stdlib/STD-01.md`–`STD-04.md`, `STD-08.md`), and **`Phase 11.4a`** (`123`-token `TokenKind` lock, `: ReturnType`, `1 File == 1 Module` VFS & `/`+`.` `use`, `^label`s, `:=` sub-patterns, `Pat where CondExpr =>` guards, `[h, ..&mid, t]`, `for … in own`, and `@soa`) are **100% complete**.

Execute **`Phase 11.4b`** (`PLAN.md` §Phase 11.4.2, governed by [`docs/research/DR-31.md`](../docs/research/DR-31.md) `ADR-31A`–`31D` and [`docs/research/DR-26.md`](../docs/research/DR-26.md) `ADR-26C`–`26F`, keeping `TokenKind` frozen at **`123` variants `0..122`**):

1.  **Modal Type Casts, Symmetric `&`/`|` Generic Bounds, Auto-Width `bit_field` `Int[W]`, Tuple Newtypes & MVS `subscript`/`extern` (`ADR-31A`–`31D`, `stage0/src/`):**
    -   Implement `ADR-31A` (`0` `TokenKind` delta via byte-adjacent `as`+`%`/`|`/`?`): portable lossless widening `x as T` (`E0451` on any truncation, sign loss, mantissa loss, or `64 → 32`-bit `wasm32` `usize` narrowing), modular bit-truncating / same-width sign / lossy float-rounding `x as% T` (rejecting narrow-signed → wider-unsigned `i8 as% u32` `CWE-195` traps via `E0451`), saturating/clamping `x as| T` (including `NaN → 0` float-to-integer saturation), range- and discriminant-checked `x as? T` returning `T?` (including `Integer → enum E: Backing`), `E0255` syntax validation, `W0218` (`redundant-modal-cast` at `RuleId 59`), and provenance-preserving pointer methods (`ptr.cast[U]()`, `ptr.cast_mut()`, `ptr.cast_const()`, `ptr.addr()`, `ptr.with_addr(u)`, `(*[mut] T).from_addr(u)`) plus `@bit_cast[T](x)` (`E0452`).
    -   Implement `ADR-31B`: symmetric `&` (intersection, tighter) and `|` (union, looser) generic constraints (`[K: Equatable & Hash]`, `[Data: str | &[u8]]`), inline bracket associated-type and conditional receiver bounds (`[I: Iterator[Item = T]]`, `[Self: Clone]`, `[Self.Item: Comparable]`), retirement of declaration-header `where` clauses and `Type is Pattern` (`AstTag.refined_type`, `E0256`, keeping `.kw_where` strictly for `DR-32` `match` arm guards), and contextual `dyn` behind explicit indirection (`&dyn Trait`, `&mut dyn Trait`, `OwnPtr[dyn (Read & Write)]`, `*dyn Trait`) as the sole existential (`E0454` on `any` / bare `dyn`).
    -   Implement `ADR-31C` (`@soa` already landed in `11.4a`): type-derived `bit_field` widths (`bool` = `1`, `uN`/`iN` = `N`, nested `bit_field`, exhaustive `enum E: u8[W]` = `W`) with host-typed sub-width specifiers `Int[W]` (`u8[7]`, `i16[6]`, `u64[40]`) and anonymous constant padding `_: W [= Val]` (`E0257` on `| width`, `E0453`, `W0422` at `RuleId 60`), plus `@repr(transparent) pub struct Name(vis T);` `.0` tuple-struct newtypes (retiring `distinct`, `~id`, and `~T` via `E0258`).
    -   Implement `ADR-31D`: MVS `subscript(…): T { & => …, &mut => &mut … }` (plus braced `& { … yield …; }` / `&mut { … yield &mut …; }`) and `extern "C" { [@trusted] pub let a: T; pub var b: T; }` (`var` barring `@trusted` and `&`/`&mut` MVS borrows via `E0259`, `E0455`).
2.  **`@Type` Reflection, Zero-`unsafe` Sum-Type Intrinsics, MVS/SAST Polish & Atomic Corpus Migration (`ADR-26C`–`26F`):**
    -   Implement `ADR-26C`–`26D`: body-scoped `@Type(const id: MetaTypeId)` (`E0444` signature firewall) + layout-complete `EnumInfo`/`VariantInfo` + `@variant_{tag,init,field,extract}` (`E0523`), scoped `T → .Some(val)` optional lifting on `T? = .None` `@attribute_schema` keys (`W0212`), `comptime` `lhs = f"…"` `: str` target propagation (`E0445`) + `cx.meta.ComptimeStrBuilder`, and relocation-safe `.data.rel.ro` / `__DATA_CONST` / `.rdata` vtable promotion + `(extern "C" fn(…): i32)?` `ReactorVTable` slots.
    -   Implement `ADR-26E`–`26F`, explicit braced-`fn` `return` (`SW-033`), & unified left-to-right bounded `:=` scoping (`SW-035`): transparent `match &Enum` outer deref with explicit `&x`/`&mut x` payload borrows (`E0446`), split-edge `errdefer` Pass-2 `@linear` CFG verification (`E0447`, `W0336`), inherent `T?.take`/`replace`, `[.None; N]` & `for x in own fixed_arr`, Pass-3 pointer-free `E` provenance stripping, 5-variant contextual `MemoryOrder` (`Consume` removed, `E0448`), `@no_panic` `[T].get*`/`chunk_at[N]`/`&[] → &[T]`, `[u8].read_{le,be}_u*`/`write_*`, contextual raw-pointer `.null` (`E0449`), `@simd_store_unaligned` (`E0450`), structural pointee `&T` `==` (`@ptr_eq` for identity), `arr[a..b]` + `b"…"` `==`, nominal `expr.call(args)` + `.pipe → merge` seams, mandatory explicit `return expr;` in all braced `{ … }` non-`unit` `fn`/method bodies (`MachineApplicable` `return …;` quick-fix on bare tail expressions, retiring `W0209` Case B while keeping `fn sig: T => expr;` for 1-liners, `W0209` Case A for redundant `return;` in `unit` functions, and tail value blocks in `if`/`else`, `match` arms, and `let x = { … };`), and strict written-order left-to-right bounded `:=` scoping with zero outer-scope leakage across (1) `f"…"` format strings (allowing bare `{[var] x [: T] := expr[:spec]}` at top-level `{…}` holes plus `{(x := expr)}` nested, visible only in subsequent holes of that `f"…"`), (2) standalone positive `and` chains, (3) `match (x := expr) { … }` scrutinee headers across guards/arms, and (4) call, struct, tuple, and array argument/initializer lists (visible only to subsequent right-hand sibling items in written source order, reverse-LIFO `AutoDrop` at construct exit, `@linear` barred via `E0304`, and `W0402` + `corex lsp` `unusedRanges` enforced).
    -   Migrate `core/`, `stdlib/cx/`, and `tests/` directly in-repository (all `as` cast sites, explicit `return expr;` in `{ … }` value functions, and replacing `~1,150+` LOC of raw `@ptr_read`/`@ptr_write` enum reflection across `cli.cx`, `serde.cx`, and `test.cx` – authoring **zero** new pre-`v0.0.1` `UR-*` upgrade rules and **zero** mid-development `CHANGELOG.md` entries per `.agents/AGENTS.md` Sections 2 & 7), update `.agents/SYNTAX_WISHLIST.md` §3, and synchronize `corex fmt`, `corex lsp`, `../vscode-ext-corex`, `tests/drift/drift_guard_test.zig`, and `docs/COMPARISONS.md`.
    -   *(Subsequent sub-phases queued in `PLAN.md` §Phase 11.4: **`11.4c`** `DR-27` structured `/|` docstrings → **`11.4d`** `DR-28` NDJSON & `< 5 ms` `corex doc` → **`11.4e`** `STD-08` `XulbuX` `cx.color`/`cx.ansi`/`cx.cli` v2 & civil `cx.time` → **`Phase 12.1`** `compiler/*.cx`.)*
