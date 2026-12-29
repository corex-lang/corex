# Upfront `Deep Research` Prompts (`DR-01`–`DR-34`)

This catalog contains the 34 self-contained, copy-pasteable compiler `Deep research` prompts and specifications that resolve `RDG-01`–`RDG-34` in [PLAN.md](../../PLAN.md) (`docs/research/DR-XX.md`). For the companion module-level **Standard Library (`cx.*`)** `Deep research` prompts (`STD-01`–`STD-09` → `docs/research/stdlib/STD-XX.md`), see [docs/research/stdlib/PROMPTS.md](stdlib/PROMPTS.md).

---

## Research Report Index & Execution Waves

| Report ID   | Gate ID      | Target Report Path       | Wave    | Files to Attach in Chat (max 10)                                                     | Blocking Phase          | Subsystem / Architectural Scope                                                          |
| ----------- | ------------ | ------------------------ | ------- | ------------------------------------------------------------------------------------ | ----------------------- | ---------------------------------------------------------------------------------------- |
| **`DR-01`** | **`RDG-01`** | `docs/research/DR-01.md` | Wave 1  | *None*                                                                               | Phase 0                 | Bootstrap Implementation Language & Self-Hosting Strategy                                |
| **`DR-02`** | **`RDG-02`** | `docs/research/DR-02.md` | Wave 1  | *None*                                                                               | Phase 2                 | Programming Paradigm & Execution Semantics                                               |
| **`DR-03`** | **`RDG-03`** | `docs/research/DR-03.md` | Wave 1  | *None*                                                                               | Phase 1 / 2             | Ergonomic Syntax, Delimiter Design & Naming Conventions                                  |
| **`DR-04`** | **`RDG-04`** | `docs/research/DR-04.md` | Wave 2  | `DR-{01–03}.md`                                                                      | Phase 4                 | Static Type System, Constrained Type Groups & Zero-Overhead Inference                    |
| **`DR-05`** | **`RDG-05`** | `docs/research/DR-05.md` | Wave 2  | `DR-{01–03}.md`                                                                      | Phase 5                 | Compile-Time Execution (`comptime`) & Metaprogramming Architecture                       |
| **`DR-06`** | **`RDG-06`** | `docs/research/DR-06.md` | Wave 2  | `DR-{01–03}.md`                                                                      | Phase 6                 | Zero-GC Automatic Memory Management, Manual Control & SAST Verifier                      |
| **`DR-07`** | **`RDG-07`** | `docs/research/DR-07.md` | Wave 2  | `DR-{01–03}.md`                                                                      | Phase 4 / 6             | Error Handling Model & Zero-Cost Propagation Semantics                                   |
| **`DR-12`** | **`RDG-12`** | `docs/research/DR-12.md` | Wave 2  | `DR-{01–03}.md`                                                                      | Phase 2 / 3 / 10        | Incremental Query Engine, Fault-Tolerant Lossless CST & Built-in LSP                     |
| **`DR-13`** | **`RDG-13`** | `docs/research/DR-13.md` | Wave 2  | `DR-{01–03}.md`                                                                      | Phase 5                 | Intermediate Representations (`HIR` & SSA `MIR`) & Optimization Pipeline                 |
| **`DR-08`** | **`RDG-08`** | `docs/research/DR-08.md` | Wave 3  | `DR-{01–03,06,07}.md`                                                                | Phase 8 / 11            | Concurrency, Async/Structured Execution & High-Throughput I/O Model                      |
| **`DR-09`** | **`RDG-09`** | `docs/research/DR-09.md` | Wave 3  | `DR-{01–03,06,13}.md`                                                                | Phase 7                 | Dual-Mode Compiler Backend Architecture (Instant Dev vs. Production AOT)                 |
| **`DR-10`** | **`RDG-10`** | `docs/research/DR-10.md` | Wave 3  | `DR-{01–03,06,07,13}.md`                                                             | Phase 8                 | Cross-Compilation, Zero-Dependency Linking, C FFI & WebAssembly (`wasm32`)               |
| **`DR-11`** | **`RDG-11`** | `docs/research/DR-11.md` | Wave 3  | `DR-{01–03}.md`                                                                      | Phase 9                 | Package Manager, URL/Registry Resolution, Global Cache & Lockfiles                       |
| **`DR-14`** | **`RDG-14`** | `docs/research/DR-14.md` | Wave 3  | `DR-{01–03,12}.md`                                                                   | Phase 3 / 10            | Zero-Legacy AST Migration Engine (`corex upgrade`) & Canonical Formatter (`corex fmt`)   |
| **`DR-15`** | **`RDG-15`** | `docs/research/DR-15.md` | Wave 3  | `DR-{02–08}.md`                                                                      | Phase 11                | Stage-2 `.cx` Standard Library, TUI/CLI & Unified WebAssembly/Native UI Architecture     |
| **`DR-16`** | **`RDG-16`** | `docs/research/DR-16.md` | Wave 4  | `PLAN.md`, `DR-{01,11,12,14,20}.md`                                                  | Phase 9 (Seam) / 13.2   | Dependency-Conflict Solution Synthesis, Ranking & Lossless `corex.toml` Quick-Apply      |
| **`DR-17`** | **`RDG-17`** | `docs/research/DR-17.md` | Wave 4  | `PLAN.md`, `DR-{01,06,11,12,20}.md`                                                  | Phase 6 / 9 / 10        | Zero-Annotation Call-Graph Capability Sandboxing & `@no_alloc` / `@no_panic` Contracts   |
| **`DR-18`** | **`RDG-18`** | `docs/research/DR-18.md` | Wave 4  | `PLAN.md`, `DR-{01,08,09,15,20}.md`                                                  | Phase 7 / 8 / 11        | Deterministic `Context` Simulation (`corex test --sim`) & Native Coverage Fuzzing        |
| **`DR-19`** | **`RDG-19`** | `docs/research/DR-19.md` | Wave 4  | `PLAN.md`, `DR-{01,06,08,09,15,20}.md`                                               | Phase 7 (Seam) / 13     | Self-Hosted Tier C, Live Hot-Reloading (`run --watch`), `@must_vectorize` & VOPR Sim     |
| **`DR-20`** | **`RDG-20`** | `docs/research/DR-20.md` | Wave 4  | *None*                                                                               | Phases 6–13             | Holistic Superpower Catalog (`D-01`–`D-11`), Soundness Fixes & `195-LOC` Seam Audit      |
| **`DR-21`** | **`RDG-21`** | `docs/research/DR-21.md` | Wave 5  | `PLAN.md`, `DR-{02–08,12–15,20}.md`                                                  | Phase 7.5 (Pre-Ph. 8)   | Surface Syntax, `cx.*` Namespace, Unified `.` Paths & `SE-01`–`SE-08` Ergonomics         |
| **`DR-22`** | **`RDG-22`** | `docs/research/DR-22.md` | Wave 6  | `PLAN.md`, `DR-{02–04,06–08,10,15,21}.md`                                            | Phase 7.6 (Pre-Ph. 8)   | Canonical CoreX v1.0 Surface Lock (`ADR-22A`–`22F`) & `SE-09`–`SE-23` Advantages         |
| **`DR-23`** | **`RDG-23`** | `docs/research/DR-23.md` | Wave 7  | `PLAN.md`, `AGENTS.md`, `DR-{03,21,22}.md`                                           | Phase 10.6 (Pre-Ph. 11) | Final Pre-Stdlib Docstrings, `impl`, `else if`, Scalar Casing, `_ =` & `:` Audit         |
| **`DR-24`** | **`RDG-24`** | `docs/research/DR-24.md` | Wave 8  | `PLAN.md`, `AGENTS.md`, `DR-{03,14,21–23}.md`                                        | Phase 11.1b (Pre-11.2a) | `<= 2`-Char Comments/Docs, Quote & Interpolation Roles, Compact `@attr` & Inline `if`    |
| **`DR-25`** | **`RDG-25`** | `docs/research/DR-25.md` | Wave 8  | `PLAN.md`, `AGENTS.md`, `docs/SKILL.md`, `DR-{03,11,12,14,17,24}.md`                 | Phase 11.1c (Pre-11.2a) | Ruff/Oxlint-Grade Style Linter, Auto-Fixes, `corex.toml` Config & 4-Scope Suppression    |
| **`DR-26`** | **`RDG-26`** | `docs/research/DR-26.md` | Wave 9A | `PLAN.md`, `AGENTS.md`, `SYNTAX_WISHLIST.md`, `DR-{04–06,22,24,25}.md`               | Phase 11.4a–b (Pre-12)   | Final Surface Grammar (`=>`, `impl A \| B`, `+%=`), `@Type` Reflection & SAST Polish     |
| **`DR-27`** | **`RDG-27`** | `docs/research/DR-27.md` | Wave 9B | `PLAN.md`, `AGENTS.md`, `docs/SKILL.md`, `SYNTAX_WISHLIST.md`, `DR-{12,14,24–26}.md` | Phase 11.4c (Pre-Ph. 12) | Structured `/\|` Parameter, Return & `T!E` Docstrings, Hover UX, `fmt` & `W0xxx` Lints   |
| **`DR-28`** | **`RDG-28`** | `docs/research/DR-28.md` | Wave 9C | `PLAN.md`, `AGENTS.md`, `SYNTAX_WISHLIST.md`, `LAUNCH.md`, `DR-{12,17,25–27}.md`     | Phase 11.4d (Pre-Ph. 12) | AI-Agent Toolchain, Token-Minimal JSON Diagnostics, `< 5 ms` `corex doc` & `--llm-guide` |
| **`DR-29`** | **`RDG-29`** | `docs/research/DR-29.md` | Wave 9D | `PLAN.md`, `AGENTS.md`, `DR-{22–24,26–28}.md`                                        | Phase 11.4a (Pre-Ph. 12) | Universal `:` Return-Type Syntax (Retiring `->`) & Co-Designed Callable/Closure/`/\| =>` |
| **`DR-30`** | **`RDG-30`** | `docs/research/DR-30.md` | Wave 9E | `PLAN.md`, `AGENTS.md`, `DR-{03,11,21–24,29}.md`                                     | Phase 11.4a (Pre-Ph. 12) | `1 File = 1 Module` VFS Discovery (Retiring `mod`), `/`+`.` `use` Imports & `internal/`  |
| **`DR-31`** | **`RDG-31`** | `docs/research/DR-31.md` | Wave 9E | `PLAN.md`, `AGENTS.md`, `DR-{03,04,10,22,24,26,29}.md`                               | Phase 11.4a–b (Pre-12)   | Modal Casts (`as`/`as%`/`as\|`/`as?`), `&` Bounds, `@soa`, `bit_field` `Int[W]` & FFI    |
| **`DR-32`** | **`RDG-32`** | `docs/research/DR-32.md` | Wave 9E | `PLAN.md`, `AGENTS.md`, `DR-{03,07,21,22,24,26,29}.md`                               | Phase 11.4a (Pre-Ph. 12) | Symmetric `^label` Jumps, `:=` Sub-Patterns, `where` Guards & `\|>`/`let…else` Pruning   |
| **`DR-33`** | **`RDG-33`** | `docs/research/DR-33.md` | Wave 9F | `PLAN.md`, `AGENTS.md`, `DR-{24–26,30,31}.md`, `STD-09.md`                           | Phase 11.4c (Pre-Ph. 12) | Dual Module + Symbol `use` Connector (`&{…}` / `, .` / 2-Line) & `{…}` Brace Law         |
| **`DR-34`** | **`RDG-34`** | `docs/research/DR-34.md` | Wave 9G | `PLAN.md`, `AGENTS.md`, `DR-{22,24,26,29,31–33}.md`, `STD-08.md`                     | Phase 11.4h (Pre-Ph. 12) | Keyword Call/`@attr` Args (`=` vs. `:`), Call-Site Punning & Fixed-Array `[T; N]` Audit  |

---

## `DR-01` (Plugs into `RDG-01` → `docs/research/DR-01.md`): Bootstrap Implementation Language & Self-Hosting Strategy

```markdown
# Deep Research Request (DR-01): Optimal Bootstrap Implementation Language & Self-Hosting Architecture for CoreX (.cx)

## Context & Vision
I am building a new general-purpose systems and application programming language called **CoreX** (repository `corex-lang/corex`, file extension `.cx`, CLI binary `corex`):
> *"Build reliable software effortlessly at systems-level speed."*

CoreX has an explicit milestone of **100% self-hosting** (rewriting the compiler, memory/SAST verifier, package manager, formatter, migration tool, and LSP in CoreX itself) prior to Version 1.0, after which it must no longer depend on any external host language.

## Research Objectives
Conduct an exhaustive, evidence-based engineering analysis to determine:
1. **Optimal Stage-0 Bootstrap Language:** Compare **C (C11/C23)**, **Rust**, **Zig**, and **C++20/23** as the implementation language for the Stage-0 bootstrap compiler (`stage0/corex`). Evaluate across:
   - Velocity and safety of implementing arena-allocated AST/HIR/MIR data structures, a path-sensitive static memory vulnerability verifier (SAST), and a fault-tolerant incremental parser.
   - Ease of integrating or interfacing with backend code generators (e.g., Cranelift, LLVM C/C++ APIs, QBE, or custom machine code emitters) and embedded linkers (`lld`, `mold`, or custom object emitters).
   - Cross-compilation ergonomics on Windows, Linux, and macOS hosts.
   - Ease of translating Stage-0 compiler modules 1-to-1 into `.cx` during the self-hosting rewrite.
2. **Self-Hosting Bootstrap Pipeline & Trust/Reproducibility Chain:**
   - Analyze how modern self-hosted compilers (Zig, Rust, Go, Nim, Vale, Odin, Hylo) solve the "chicken-and-egg" bootstrap problem across platforms.
   - Compare maintaining a small committed WebAssembly (`wasm32`) bootstrap seed binary (like Zig's `zig1.wasm` + tiny C Wasm2C interpreter) vs. a minimal C-transpilation backend in the self-hosted `.cx` compiler vs. version-chained binary releases.
   - Specify the exact Stage 0 -> Stage 1 -> Stage 2 -> Stage 3 deterministic fixed-point verification protocol (eliminating hash-map iteration non-determinism, timestamp embedding, and padding entropy).

## Required Deliverables
1. **Ranked Recommendation & Architectural Decision Record (ADR)** selecting the Stage-0 bootstrap language and the long-term self-hosting seed strategy.
2. **Concrete Memory & Arena Foundation Blueprint** in the recommended bootstrap language (exact struct layouts for `BumpArena`, `StringInterner`, and `u32` ID handles).
3. **Deterministic Bootstrap Pipeline Specification** detailing how `corex` will bootstrap from source on any fresh Linux, macOS, or Windows machine after Stage 0 is retired.

```

---

## `DR-02` (Plugs into `RDG-02` → `docs/research/DR-02.md`): Programming Paradigm & Execution Semantics

```markdown
# Deep Research Request (DR-02): Optimal Programming Paradigm & Core Semantics for CoreX (.cx)

## Context & Vision
I am designing **CoreX** (`.cx`), a zero-GC, strongly and statically typed programming language built for instant compilation, compile-time safety, and C-level runtime speed.
Primary target workloads include:
- Ultra-fast, zero-cold-start CLI tools and rich Terminal UIs (TUIs).
- High-throughput, low-latency web backends and APIs.
- Snappy, lightweight web applications (`wasm32`) and native GUI apps without needing a separate frontend language.

I am open to any programming paradigm – imperative, functional, expression-oriented, data-oriented (DOD), value-oriented (mutable value semantics like Hylo/Swift), or a novel hybrid – provided it maximizes **developer ergonomics, flat learning curve, compile-time safety, and C-level execution speed**.

## Research Objectives
1. **Paradigm Comparative Analysis:** Evaluate pure imperative/procedural (C, Odin, Go), expression-oriented algebraic/imperative hybrids (Rust, Zig, Kotlin), functional-first systems models (OCaml/Flambda, Roc, Koka), Data-Oriented Design (DOD / SoA-first), and Mutable Value Semantics (Hylo) against CoreX's goals.
2. **State, Mutability & Value/Reference Semantics:**
   - Should bindings default to immutable (`let`/`val`) with explicit mutability (`mut`/`var`), or use mutable value semantics?
   - How should data composition work? Evaluate algebraic data types (structs + tagged sum types/enums) + traits/interfaces/protocols vs. class inheritance (and why inheritance helps or hurts zero-GC memory layout and devirtualization).
3. **Expression-Orientation & Control Flow:**
   - Analyze expression-oriented blocks (`if`, `match`, blocks returning values) vs. statement-oriented control flow for readability, cognitive load, and SSA IR lowering.
4. **First-Class Data-Oriented Ergonomics:**
   - How can CoreX make cache-friendly data layouts (Structure-of-Arrays `SoA`, packed bitfields, slices) effortless without sacrificing high-level ergonomics for web backends and UI code?

## Required Deliverables
1. **Synthesized Paradigm Specification for CoreX:** A cohesive hybrid paradigm definition with concrete justification for every axis (binding mutability, value vs. reference semantics, composition over inheritance, algebraic sum types, expression vs. statement rules).
2. **Semantic Invariants for the Compiler Frontend:** Exact rules for evaluation order, aliasing invariants, polymorphism (static monomorphization vs. explicit dynamic dispatch), and zero-cost abstraction guarantees.

```

---

## `DR-03` (Plugs into `RDG-03` → `docs/research/DR-03.md`): Ergonomic Syntax, Delimiter Design & Naming Conventions

```markdown
# Deep Research Request (DR-03): Empirical Syntax Design, Block Delimiters & Naming Conventions for CoreX (.cx)

## Context & Vision
I am designing the surface syntax for **CoreX** (`.cx`), a zero-GC, statically typed systems and application programming language.
Core syntax requirements:
- **Instant Intuitiveness:** 99% of developers should find `.cx` code clean, modern, and intuitive on first sight, without being a blind copy of C.
- **Formatting Freedom (No Indentation Scoping):** CoreX must *not* use Python-style indentation scoping. Code blocks must use explicit delimiters (curly braces `{ }`, round brackets `( )`, square brackets `[ ]`, chevrons `< >`, or another clean delimiter architecture) so developers can format code freely, supported by `corex fmt`.
- **Cohesive Naming & Casing Rules:** Establish ergonomic, unambiguous casing conventions (`snake_case`, `kebab-case`, `camelCase`, `PascalCase`, `SCREAMING_SNAKE_CASE`) across types, functions, variables, constants, modules, and packages.
- **Fast, Unambiguous Parsing:** The grammar must be `LL(k)` / Pratt-parsable in a single pass without C++/Rust turbofish (`::<T>`) parser ambiguities or context-sensitive lexer hacks.

## Research Objectives
1. **Empirical Readability & Cognitive Load Analysis:** Synthesize findings from programming language human-factors studies (Stefik & Siebert, Quorum studies, eye-tracking studies on token density, symbol noise, prefix vs. postfix types, and delimiter scanning).
2. **Delimiter & Generic Bracket Architecture:**
   - Evaluate block, grouping, indexing, and generic type parameter delimiters (`{ }`, `( )`, `[ ]`, `< >`).
   - Specifically analyze the `< >` generic ambiguity problem in C++/Rust (`foo<a, b>(c)` vs. comparison operators) and evaluate clean alternatives (e.g., `[T]` like Scala 3/Go/Python, or unambiguous `<T>` grammar constraints) that keep parsing context-free and visually clean.
3. **Semicolons, Statement Termination & Expression Ergonomics:**
   - Analyze optional semicolons with lexical newline insertion rules (Go/Kotlin/Swift style) vs. mandatory semicolons vs. newline/delimiter-insensitive grammar, ensuring formatting freedom and zero silent multiline traps.
4. **Casing & Identifier Ergonomics:**
   - Evaluate casing conventions across modern languages (Rust, Swift, Go, TypeScript, Python, Zig) and propose a cohesive, compiler-enforced casing matrix for CoreX.
5. **Complete Lexical & Surface Grammar Draft:**
   - Declarations (variables, constants, functions, structs, enums/unions, traits/interfaces, modules, imports), control flow (`if`/`else`, `match`, loops), closures/lambdas, string interpolation, pipeline/method syntax, and attributes/annotations.

## Required Deliverables
1. **Complete EBNF Grammar & Lexical Token Table (`TokenKind`)** for CoreX v1.0, proven free of lexer/parser lookahead ambiguities.
2. **Canonical Casing & Style Matrix** for all language constructs.
3. **Side-by-Side `.cx` Code Showcases:** Show how a CLI tool, an async HTTP JSON endpoint, a memory-intensive tree manipulation algorithm, and a reactive UI component look in the proposed `.cx` syntax.

```

---

## `DR-04` (Plugs into `RDG-04` → `docs/research/DR-04.md`): Static Type System, Constrained Type Groups & Zero-Overhead Inference

```markdown
# Deep Research Request (DR-04): Strong Static Type System, Constrained Type Groups & Type Inference for CoreX (.cx)

> **Attached Baseline Specifications (`DR-01`–`DR-03`):** Align all designs and `.cx` code snippets with the attached baseline reports:
> - **`DR-01.md`:** Zig Stage-0 bootstrap compiler (`stage0/corex`), `MultiArrayList` SoA arenas, `enum(u32)` handles (`0xFFFFFFFF` sentinel), page-aligned zeroed `BumpArena`, and `Wyhash(0)` `StringInterner`.
> - **`DR-02.md`:** Value-Oriented Algebraic Data-Oriented Hybrid (VO-ADOH) paradigm, Strict Mutable Value Semantics (MVS), `#soa` / `bit_field` / `SlotMap` primitives, mode-correct linear-time bidirectional typing, and Block-Argument SSA IR.
> - **`DR-03.md` (Authoritative for Surface Syntax):** Square-bracket generics (`Vec[T]`, `foo[T](x)`), `{ }` blocks, postfix `: Type` annotations, `T?` option sugar, `let`/`var`/`const` bindings, `;` statement termination, `@snake_case` attributes, and lexical casing (`PascalCase` `TYPE_IDENT`, `snake_case` `IDENT`, `SCREAMING_SNAKE_CASE` `CONST_IDENT`).

## Context & Vision
CoreX (`.cx`) requires a **strong, static type system** that maximizes both runtime performance and Language Server (`corex lsp`) intelligence while feeling effortless to write:
- **Smart Type Inference:** Catch nearly 100% of type errors at compile time with minimal annotation ceremony using the linear-time bidirectional typing foundation established in `DR-02`.
- **Constrained Type Groups / Aliases:** Include built-in and user-definable constrained type groups (e.g., using a generic `Number`, `Int`, or `Float` constraint directly in a function signature like `fn clamp(val: Number, low: Number, high: Number) -> Number`) that automatically resolve and monomorphize to concrete machine types (`i32`, `f64`, etc.) at compile time with **zero runtime boxing or vtable overhead**.

## Research Objectives
1. **Constrained Type Groups & Ergonomic Generics:**
   - Design the exact semantics of **Type Groups** (built-in groups like `Number`, `Signed`, `Unsigned`, `Integer`, `Float`, `Comparable`, `Numeric`, `Bytes`, and user-defined structural/nominal type unions or trait groups) using `DR-03`'s square-bracket generic syntax (`[T: Number]` and inline `val: Number` shorthand).
   - Specify how same-type vs. independent-type constraints work in signatures (e.g., when two parameters written with `Number` must unify to the *same* concrete type `T: Number` vs. independent numeric types, and how the syntax makes both cases effortless and unambiguous).
2. **Bidirectional Type Inference & Fast Compilation:**
   - Build upon `DR-02`'s Dunfield-Krishnaswami bidirectional typing rules ($\Rightarrow$ synthesis and $\Leftarrow$ checking) and local constraint solving.
   - Guarantee linear-time type checking (`>= 500,000` LOC/sec) with zero exponential overload disjunctions and preserve crisp error localization when code is incomplete in the IDE.
3. **Numeric Hierarchy, Literal Polymorphism & Overflow Safety:**
   - Design untyped/polymorphic numeric literals (adapting cleanly to the target concrete integer/float type in checking mode without noisy `as` casts, and defaulting cleanly in synthesis mode), explicit bit-width types (`i8`..`i128`, `u8`..`u128`, `isize`, `usize`, `f32`, `f64`), and compile-time vs. runtime integer overflow semantics.
4. **Algebraic Types, Null Safety & Refinement/Newtype Ergonomics:**
   - Formalize `T?` (`Option[T]`) niche-optimized enums, `distinct` newtypes, `#soa` slice typing, `bit_field` typing, and zero-cost constrained/refined types.

## Required Deliverables
1. **Formal Type System & Bidirectional Inference Specification** (typing judgments, constraint propagation algorithm, and complexity bounds).
2. **Constrained Type Groups Specification** detailing `.cx` syntax, unification semantics, monomorphization lowering, and error diagnostics.
3. **Compiler Data Structures (`TypeArena`, `TypeId`, `InternPool`, `SubstitutionMap`)** in Zig (for Stage 0) and `.cx` (for Stage 1) optimized for arena allocation and incremental query caching.

```

---

## `DR-05` (Plugs into `RDG-05` → `docs/research/DR-05.md`): Compile-Time Execution (`comptime`) & Metaprogramming Architecture

```markdown
# Deep Research Request (DR-05): Compile-Time Execution (`comptime`), Reflection & Metaprogramming for CoreX (.cx)

> **Attached Baseline Specifications (`DR-01`–`DR-03`):** Align all designs and `.cx` code snippets with the attached baseline reports:
> - **`DR-01.md`:** Zig Stage-0 bootstrap compiler (`stage0/corex`), `MultiArrayList` SoA arenas, `enum(u32)` handles (`0xFFFFFFFF` sentinel), page-aligned zeroed `BumpArena`, and `Wyhash(0)` `StringInterner`.
> - **`DR-02.md`:** Value-Oriented Algebraic Data-Oriented Hybrid (VO-ADOH) paradigm, Strict Mutable Value Semantics (MVS), `#soa` / `bit_field` / `SlotMap` primitives, mode-correct linear-time bidirectional typing, and Block-Argument SSA IR.
> - **`DR-03.md` (Authoritative for Surface Syntax):** Square-bracket generics (`Vec[T]`, `foo[T](x)`), `{ }` blocks, postfix `: Type` annotations, `T?` option sugar, `let`/`var`/`const` bindings, `;` statement termination, `@snake_case` attributes, and lexical casing (`PascalCase` `TYPE_IDENT`, `snake_case` `IDENT`, `SCREAMING_SNAKE_CASE` `CONST_IDENT`).

## Context & Vision
CoreX (`.cx`) aims to shift as much computation, configuration validation, serialization routing, and boilerplate generation as possible from runtime to compile time, while keeping the language syntax simple, readable, and IDE/LSP-friendly. Notice in `DR-03` that CoreX uses `@snake_case` attributes (e.g., `@derive(Serialize)`, `@cli_command`, `@route`) and square-bracket generics (`[T, const N: usize]`).

## Research Objectives
1. **Comparative Evaluation of Metaprogramming Paradigms:**
   - **Zig-style `comptime`:** Executing regular `.cx` code at compile time without a separate macro sub-language.
   - **Rust-style Hygienic Declarative & Procedural Token-Stream Macros:** Powerful syntax extension, but notorious for compile-time slowdowns and degraded IDE/LSP autocomplete/refactoring.
   - **Compile-Time Type Reflection + Structured `@derive` / `@comptime` Mirror APIs (C++26 `std::meta` / Mojo / Zig `@typeInfo`):** Structured compile-time type introspection and code emission that integrates with `DR-02`'s definition-site checked generics (`[T]`).
2. **LSP & Incremental Compilation Compatibility (CRITICAL):**
   - Analyze how metaprogramming and `@derive` / `@route` attributes interact with `corex lsp` (go-to-definition, hover types, rename refactoring, completion) and incremental query caching. Ensure metaprogramming never blinds the Language Server or forces slow external proc-macro dylib compilations.
3. **Compiler Interpreter (`MIR` VM / Bytecode Evaluator) Design:**
   - Design an ultra-fast, deterministic compile-time evaluator (register/bytecode VM over Block-Argument SSA `MIR`) capable of evaluating arbitrary pure `.cx` functions, lookup table generation, regex/route compilation, and struct/enum field reflection (e.g., zero-overhead `std::serde` JSON and `std::cli` argument parsers) at compile time.
   - Specify sandboxing invariants (deterministic memory representation compatible with `DR-01`'s reproducible build rules, endianness handling for cross-compilation, step budgets `--comptime-limit`, and forbidden host syscalls).

## Required Deliverables
1. **Recommended Metaprogramming & Compile-Time Execution Architecture for CoreX:** `.cx` syntax, semantics, and capabilities (`comptime` blocks/parameters, `@derive` / attribute reflection hooks, compile-time struct/enum introspection, and static assertions) consistent with `DR-03`'s `LL(k)` grammar.
2. **`MIR` Compile-Time Virtual Machine Blueprint:** Memory layout of compile-time values/allocations, constant folding integration, and caching strategy inside the incremental query database.

```

---

## `DR-06` (Plugs into `RDG-06` → `docs/research/DR-06.md`): Zero-GC Automatic Memory Management, Manual Control & SAST Verifier

```markdown
# Deep Research Request (DR-06): Zero-GC Memory Model, Automatic Compile-Time Cleanup & Static Vulnerability Verifier (SAST) for CoreX (.cx)

> **Attached Baseline Specifications (`DR-01`–`DR-03`):** Align all designs and `.cx` code snippets with the attached baseline reports:
> - **`DR-01.md`:** Zig Stage-0 bootstrap compiler (`stage0/corex`), `MultiArrayList` SoA arenas, `enum(u32)` handles (`0xFFFFFFFF` sentinel), page-aligned zeroed `BumpArena`, and path-sensitive `MIR` bitset dataflow foundation.
> - **`DR-02.md`:** Value-Oriented Algebraic Data-Oriented Hybrid (VO-ADOH) paradigm, Strict Mutable Value Semantics (MVS) with disjoint value trees, second-class references (`let`, `inout`, `sink`, `set`) + coroutine `subscript` (`yield`) projections, implicit `context.allocator`, and Ghost Lifetime Instructions on Block-Argument SSA `MIR`.
> - **`DR-03.md` (Authoritative for Surface Syntax):** Square-bracket generics (`Vec[T]`, `foo[T](x)`), `{ }` blocks, postfix `: Type` annotations, `T?` option sugar, `let`/`var`/`const` bindings, `defer` statements, and ownership/borrow surface tokens (`&`, `&mut`, `own`, `ref`).

## Context & Vision
CoreX's memory management has three strict requirements:
1. **No Runtime Tracing Garbage Collector:** Deterministic C-level speed and minimal memory footprint.
2. **Automatic Default with Compile-Time Safety:** Everyday coding must feel effortless – memory allocation and deallocation are handled automatically by the compiler by default **without forcing Rust-style lifetime annotation gymnastics (`<'a, 'b>`) on the developer**.
3. **Optional Manual Control + Built-In Static Vulnerability Analysis (SAST):** Power users can take explicit manual control over memory allocation, arenas, and raw layout when needed. To prevent manual or hybrid memory management from introducing C-style bugs, the compiler includes a built-in static analysis engine (SAST) and lifetime/ownership verifier on `MIR` that checks memory operations at compile time and emits crystal-clear errors/warnings for potential vulnerabilities (**use-after-free, double-free, memory leaks, dangling stack/arena escapes, uninitialized reads, and buffer overflows**).

## Research Objectives
1. **Unifying `DR-02` (MVS Parameter Modes) and `DR-03` (Surface Borrow/Ownership Tokens):**
   - `DR-02` established Hylo-style Strict Mutable Value Semantics (MVS) with second-class references (`let`, `inout`, `sink`, `set` + `subscript` projections), while `DR-03`'s EBNF grammar defined surface tokens `&`, `&mut`, `own`, and `ref`.
   - Synthesize and lock down the **single canonical surface mapping and semantic specification** (e.g., mapping default `param: T` / `&T` to immutable `let` projection, `&mut T` / `mut` to exclusive `inout` projection, `own T` to `sink` ownership transfer, and `out` / `set` to definite initialization) so the EBNF grammar in `DR-03` and the MVS exclusivity model in `DR-02` operate as one unified system.
2. **Synthesizing Automatic Scope Cleanup vs. Explicit `defer`:**
   - Resolve how automatic deterministic scope cleanup (for standard containers like `Vec[T]`, `String`, `Map[K, V]`) coexists with `DR-02`/`DR-03`'s `defer` / `errdefer` and linear resource verification (for manual allocations, `Arena`, `PoolAllocator`, `OwnPtr[T]`, sockets, and files).
   - Specify how cyclic graphs (`SlotMap[K, V]`), closures (`@local` vs. escaping), and async tasks are verified safely with zero GC and zero lifetime annotations.
3. **Built-In Static Vulnerability Analysis (SAST) & Symbolic Verifier on Block-Argument SSA `MIR`:**
   - Design the complete path-sensitive static analysis engine operating on `MIR` (`DR-01` & `DR-02`):
     - **Ghost-Instruction & Bitset Typestate Dataflow Analysis** for Use-After-Free (UAF), Double-Free, Uninitialized Reads, and Memory Leak detection across all CFG branches.
     - **Interprocedural Escape & Region/Arena Aliasing Summary Computation** (bottom-up SCC summary inference so functions returning projected views or taking arenas never require manual `'a` lifetime parameters while preventing arena/stack escapes).
     - **Abstract Interpretation / Integer Range Constraint Analysis** (intervals/octagons) for compile-time Buffer Overflow / Bounds Check Elimination.

## Required Deliverables
1. **Unified CoreX Memory & Ownership Specification:** Exact reconciliation of `DR-02` MVS modes and `DR-03` surface tokens (`&`, `&mut`, `own`, `ref`, `defer`), automatic scope drops vs. manual allocator control (`Arena`, `PoolAllocator`, `OwnPtr[T]`, raw `*T` / `*mut T` in `unsafe`).
2. **Formal `MIR` SAST & Lifetime Verification Algorithm:** Dataflow equations, lattice definitions, interprocedural function summary schema, arena-escape verification, range analysis for bounds-check elimination, and diagnostic generation rules (`E03xx`) for UAF, double-free, leaks, dangling escapes, and out-of-bounds accesses.

```

---

## `DR-07` (Plugs into `RDG-07` → `docs/research/DR-07.md`): Error Handling Model & Zero-Cost Propagation Semantics

```markdown
# Deep Research Request (DR-07): High-Performance, Ergonomic Error Handling Architecture for CoreX (.cx)

> **Attached Baseline Specifications (`DR-01`–`DR-03`):** Align all designs and `.cx` code snippets with the attached baseline reports:
> - **`DR-01.md`:** Zig Stage-0 bootstrap compiler (`stage0/corex`), `MultiArrayList` SoA arenas, and `enum(u32)` handles.
> - **`DR-02.md`:** Value-Oriented Algebraic Data-Oriented Hybrid (VO-ADOH) paradigm, niche-optimized sum types, variant size skew mitigation (`#[warn(variant_size_skew)]`), value-based error handling (`E!T` / `try` / `catch` / `errdefer`), and Block-Argument SSA IR.
> - **`DR-03.md` (Authoritative for Surface Syntax):** Square-bracket generics (`Result[T, E]`), postfix `?` propagation (`File::open(path)?`), postfix `T?` option sugar (`Option[T]`), `let .Some(x) = expr else { return ... };` guards, and contextual `.Ok(v)` / `.Err(e)` / `.Some(v)` / `.None` variant shorthand.

## Context & Vision
CoreX (`.cx`) needs the cleanest, highest-performance error handling mechanism possible – one that makes error handling effortless and readable, guarantees compile-time exhaustiveness, and introduces **zero hidden control flow and zero runtime overhead** (no C++ DWARF stack-unwinding exceptions or heap-allocated stack traces on normal error paths).

## Research Objectives
1. **Reconciling `DR-02` and `DR-03` into a Unified Error Syntax & Type Representation:**
   - `DR-03` established `Result[T, E]`, `T?` (`Option[T]`), postfix `?` propagation (`req.read_body().await?`), contextual `.Ok(val)` / `.Err(err)` constructors, and `let ... else { ... }` guards. `DR-02` highlighted the performance benefits of Zig/Sutter `P0709` value error unions (`E!T`, `errdefer`, and side-band `Diagnostics` to prevent 512-byte error payloads from bloating hot return paths).
   - Evaluate whether CoreX should use **`Result[T, E]` + postfix `?`** as the canonical surface syntax (Optionally with `T ! E` or `Result[T, E]` sharing the exact same register-level value-return ABI and `errdefer` support!), and lock down the single authoritative surface syntax and grammar rules.
2. **Register-Level ABI & Codegen Performance Analysis:**
   - Analyze machine-code generation on `x86_64`, `aarch64`, and `wasm32`: how returning `(payload, error_tag)` in registers + CPU carry/zero flags (Herb Sutter `P0709` / Swift 6 typed `throws` / Zig error union ABI) compares against stack-spilled structs when `sizeof(E)` differs from `sizeof(T)`.
   - Specify how cold error payloads are automatically boxed or passed via side-band diagnostics so `Result[T, E]` never inflates register returns on the happy path.
3. **Ergonomics, Error Composition & Deterministic Scope Cleanup:**
   - How errors compose across module boundaries without noisy boilerplate ceremonies.
   - How postfix `?` interacts with `defer` and `errdefer` blocks and automatic scope drops (`DR-06`).
   - Distinguish recoverable domain errors (`Result[T, E]`) from unrecoverable contract violations (`panic` / `assert`).

## Required Deliverables
1. **Canonical Error Handling Specification for CoreX:** Unified `.cx` syntax for declaring fallible functions, propagating errors (`?`), pattern-matching/recovering (`match`, `let ... else`, `catch`), adding error context, and `defer` / `errdefer` cleanup.
2. **Register-Level ABI & Block-Argument SSA `MIR` Lowering Specification:** How `Result[T, E]` and `T?` (`Option[T]`) are represented in `MIR` and lowered to zero-allocation register/flag returns on `x86_64`, `aarch64`, and `wasm32`.

```

---

## `DR-08` (Plugs into `RDG-08` → `docs/research/DR-08.md`): Concurrency, Async/Structured Execution & High-Throughput I/O Model

```markdown
# Deep Research Request (DR-08): Optimal Concurrency, Structured Async & High-Performance I/O Architecture for CoreX (.cx)

> **Attached Baseline Specifications (`DR-01`–`DR-03`, `DR-06`, `DR-07`):** Align all designs and `.cx` code snippets with the attached baseline reports:
> - **`DR-01.md`:** Zig Stage-0 bootstrap compiler, `MultiArrayList` SoA arenas, and three-tier backend architecture.
> - **`DR-02.md`:** VO-ADOH paradigm, Strict Mutable Value Semantics (MVS) with disjoint value trees, implicit `context` (`context.allocator`), and Block-Argument SSA IR.
> - **`DR-03.md` (Authoritative for Surface Syntax):** `async fn`, postfix `.await` (`req.read_body().await?`), square-bracket generics (`[T]`), `{ }` blocks, and lexical casing (`PascalCase` `TYPE_IDENT`, `snake_case` `IDENT`).
> - **`DR-06.md` & `DR-07.md`:** Zero-GC ownership/exclusivity & SAST verifier on `MIR`, `Arena` lifetime checking, and zero-cost `Result[T, E]` + `?` error propagation.

## Context & Vision
CoreX targets both **high-throughput, low-latency web backends/APIs** (handling hundreds of thousands of concurrent connections with minimal tail latency and memory) and **responsive TUI/Wasm/native UI applications**, all under a **zero-GC, statically verified MVS memory model** with zero cold-start overhead.

## Research Objectives
1. **Concurrency & Async Execution Model:**
   - Evaluate how `DR-03`'s `async fn` and postfix `.await` lower into state machines (stackless coroutines) vs. stackful fibers, and how CoreX avoids heap allocation per `.await` call via caller-allocated / arena-allocated task frames.
   - Evaluate memory footprint per concurrent task, C FFI call compatibility, compilation speed, and how synchronous and asynchronous code interoperate cleanly.
2. **Structured Concurrency & Zero-GC Memory Unification (`TaskGroup` / Scoped Nurseries):**
   - Design structured task scopes (`TaskGroup` / scoped nurseries) where child tasks are lexically bounded by their parent scope (`defer` / scope exit awaits and cancels all child tasks).
   - **Crucial MVS Synergy:** Prove how structured concurrency unifies with `DR-02`/`DR-06`'s zero-GC MVS memory model: because child tasks in a `TaskGroup` cannot outlive their lexical parent scope, spawned tasks can safely borrow immutable `let` data or disjoint `&mut` (`inout`) slice partitions and per-request `Arena` allocators without requiring `Arc[Mutex[T]]` heap wrappers or `'static` lifetime bounds!
3. **Compile-Time Data-Race Freedom in the `MIR` SAST Verifier:**
   - Specify how the `MIR` SAST verifier (`DR-06`) proves data-race freedom across OS threads and async tasks (via MVS disjoint ownership transfer `own`, immutable `let` sharing, and linear channel transfers) with zero annotation clutter.
4. **OS-Native Completion I/O Reactor Architecture:**
   - Design the cross-platform completion-based I/O engine (`io_uring` on Linux, `IOCP` on Windows, `kqueue` on macOS, and browser/WASI event loop integration on `wasm32`), comparing thread-per-core (share-nothing) vs. work-stealing schedulers and how registered I/O buffers interact safely with `DR-06` cancellation/cleanup.

## Required Deliverables
1. **CoreX Concurrency & Structured Task Specification:** `.cx` language primitives (`async fn`, `.await`, `TaskGroup`, channels, cancellation tokens), MVS borrowing rules across concurrent tasks, and compile-time data-race verification rules.
2. **Compiler Lowering & Runtime Scheduler Blueprint:** Coroutine state-machine lowering in Block-Argument SSA `MIR`, task-frame arena layout, and the OS completion ring (`io_uring` / `IOCP` / `kqueue` / `wasm32`) interface.

```

---

## `DR-09` (Plugs into `RDG-09` → `docs/research/DR-09.md`): Dual-Mode Compiler Backend Architecture (Instant Dev vs. Production AOT)

```markdown
# Deep Research Request (DR-09): Dual-Mode Compiler Backend Architecture (Instant Dev Mode vs. Optimizing Production AOT) for CoreX (.cx)

> **Attached Baseline Specifications (`DR-01`–`DR-03`, `DR-06`, `DR-13`):** Align all designs and `.cx` code snippets with the attached baseline reports:
> - **`DR-01.md` (`ADR-001`):** Establishes the three-tier backend direction: Tier A Self-Hosted C99 Emitter (`-ofmt=c` for `wasm32-wasi` bootstrapping), Tier B Production Optimizing Backend (static LLVM 20–23 + embedded `lld::lldMain` via isolated `src/corex_llvm.cpp`), and Tier C Fast Debug Backend (custom direct `x86_64`/`AArch64` machine-code emitter bypassing LLVM in `-O0` / `--dev` builds).
> - **`DR-02.md` & `DR-03.md`:** Strict MVS `noalias` parameter guarantees, `cx` ABI calling convention (<=16B in registers, >16B `const noalias` pointer), and `.cx` surface syntax.
> - **`DR-06.md` & `DR-13.md`:** Block-Argument SSA `MIR`, SAST range/bounds proofs, and `MIR` optimization pipeline.

## Context & Vision
CoreX requires a **Dual-Mode Compilation Pipeline**:
- **Development Mode (`corex run`, `corex build --dev`):** Instantaneous compilation (`>= 500,000` LOC/sec, sub-50ms incremental rebuilds) that skips heavy optimization passes so the developer feedback loop feels instant regardless of project size.
- **Production Mode (`corex build --release`):** Ahead-of-Time (AOT) compilation with maximum optimization passes producing native machine code that matches or outperforms C (`clang -O3`) and Rust (`rustc -O`), plus compact `wasm32` output.

## Research Objectives
1. **Deepening & Specifying the `ADR-001` Three-Tier Backend Architecture:**
   - Detail the exact engineering architecture of the **Fast Dev Backend (`--dev`)**: how the in-tree direct machine-code emitter (`x86_64`, `aarch64`, `wasm32`) and `-ofmt=c` backend are structured for single-pass lowering from Block-Argument SSA `MIR` (including fast linear-scan/tree register allocation and in-place binary patching for sub-50ms incremental rebuilds).
   - Detail the **Production AOT Backend (`--release`)**: how `src/corex_llvm.cpp` + `src/corex_llvm.h` bridges `MIR` to LLVM 20–23 and embedded `lld::lldMain` without bloated C++ header dependencies across the compiler.
2. **Exploiting CoreX Semantic Invariants to Beat C/C++ in `--release` Mode:**
   - Specify how CoreX's `DR-02`/`DR-06` guarantees (strict MVS `noalias` on all `let`, `&mut`/`inout`, and `own`/`sink` parameters, SAST-proven integer bounds ranges, and `#soa` contiguous column pointers) are lowered into LLVM IR metadata (`noalias`, `nonnull`, `dereferenceable`, `!range`, `llvm.loop.vectorize`, TBAA) so LLVM auto-vectorizes and optimizes `.cx` code more aggressively than C or C++.
3. **Unified `CodegenBackend` Interface & Zero Dev/Prod Divergence:**
   - Design the exact `CodegenBackend` interface in Zig (Stage 0) and `.cx` (Stage 1) consuming verified `MIR` so that `--dev` (direct emitter), `-ofmt=c` (bootstrap C emitter), and `--release` (LLVM AOT) share 100% identical struct layout, niche computation, and ABI lowering rules.

## Required Deliverables
1. **Complete `CodegenBackend` Interface & `MIR` Lowering Specification** (covering the direct `--dev` emitter, `-ofmt=c`, and `corex_llvm.cpp` `--release` backend).
2. **Fast Direct Machine-Code Emitter & In-Place Incremental Binary Patching Blueprint** (ELF/Mach-O/PE/Wasm function slot patching for sub-50ms rebuilds).
3. **LLVM Optimization Pass Pipeline & Alias/Range Metadata Lowering Specification.**

```

---

## `DR-10` (Plugs into `RDG-10` → `docs/research/DR-10.md`): Cross-Compilation, Zero-Dependency Linking, C FFI & WebAssembly (`wasm32`)

```markdown
# Deep Research Request (DR-10): Cross-Compilation, Standalone Static/Dynamic Linking, C FFI & WebAssembly (`wasm32`) Pipeline for CoreX (.cx)

> **Attached Baseline Specifications (`DR-01`–`DR-03`, `DR-06`, `DR-07`, `DR-13`):** Align all designs and `.cx` code snippets with the attached baseline reports:
> - **`DR-01.md`:** Zig Stage-0 bootstrap compiler, embedded `lld::lldMain` (`lld/ELF`, `COFF`, `MachO`, `wasm`), and deterministic linker flag matrix.
> - **`DR-02.md` & `DR-03.md`:** `extern fn`, `@repr(C)` / `#[repr(C)]`, `bit_field`, `union`, and `.cx` surface syntax.
> - **`DR-06.md`, `DR-07.md`, & `DR-13.md`:** Zero-GC memory/SAST boundary checks, register-level error ABI, and `MIR` representation.

## Context & Vision
CoreX must effortlessly cross-compile from any host machine (Windows, Linux, macOS) to all major targets (`x86_64` and `aarch64` Linux, macOS, Windows, and `wasm32`) out of the box – without forcing the user to install gigabytes of platform SDKs, Xcode, or Visual Studio build tools. Users must be able to choose between compiling a **single standalone static executable** or **dynamically linked binaries/libraries**, and call **C libraries (FFI)** with zero overhead.

## Research Objectives
1. **Out-of-the-Box Cross-Compilation & Embedded `lld` Linker Architecture:**
   - Specify how `corex` invokes embedded `lld::lldMain` (`lld::elf::link`, `lld::macho::link`, `lld::coff::link`, `lld::wasm::link`) in-process and how the `--dev` backend emits object files or links directly.
   - Detail how `corex` bundles or lazily synthesizes minimal target libc/syscall import stubs (`musl` for static Linux, `.tbd` text-based stub libraries for macOS `libSystem`, `.def`/import libraries for Windows `kernel32.dll`/`ntdll.dll`/`ucrtbase.dll`) so cross-compilation requires kilobyte-scale definitions rather than multi-gigabyte SDKs.
2. **Standalone Static (`--link=static`) vs. Dynamic (`--link=dynamic`) Linking Modes:**
   - Specify how `--link=static` and `--link=dynamic` (plus building shared libraries `.so`/`.dylib`/`.dll` and static archives `.a`/`.lib`) work on Linux, macOS, and Windows.
3. **Zero-Overhead C Interoperability (FFI) & SAST Boundary Safety:**
   - Design `.cx` C FFI ergonomics (`extern "C" fn`, `@repr(C) struct`, C header binding generation `corex bindgen` or direct header import).
   - Specify exact C ABI calling convention rules (`SysV AMD64`, `Win64`, `AAPCS64`, `wasm32` C ABI) for structs-by-value, bitfields, SIMD vectors, and function pointer callbacks.
   - Define SAST boundary annotations (`@trusted`, `@null_terminated`, `@owned_by_caller`, slice length coupling) so the `MIR` SAST verifier (`DR-06`) checks pointers crossing C FFI boundaries.
4. **First-Class WebAssembly (`wasm32`) Pipeline:**
   - Target both `wasm32-wasi` (for server/CLI Wasm) and `wasm32-freestanding` (for ultra-small browser web apps), including `SIMD128`, bulk-memory, tail-call proposals, and dead-code stripping for `< 10 KB` baseline `.wasm` bundles.

## Required Deliverables
1. **Cross-Compilation, Target Sysroot Stub & Embedded `lld` Linker Blueprint.**
2. **C FFI Syntax, ABI Lowering Matrix & SAST FFI-Boundary Verification Rules.**
3. **WebAssembly (`wasm32-wasi` & `wasm32-freestanding`) Codegen & Host-Bridge Specification.**

```

---

## `DR-11` (Plugs into `RDG-11` → `docs/research/DR-11.md`): Package Manager, URL/Registry Resolution, Global Cache & Lockfiles

```markdown
# Deep Research Request (DR-11): Zero-Friction Package Management, Content-Addressable Global Cache & Reproducible Lockfile Architecture for CoreX (.cx)

> **Attached Baseline Specifications (`DR-01`–`DR-03`):** Align all designs and `.cx` code snippets with the attached baseline reports:
> - **`DR-01.md`:** Deterministic build invariants, `BumpArena`, and `SourceMap` `FileId(u32)` ordering.
> - **`DR-02.md` & `DR-03.md`:** `kebab-case` package names in `corex.toml`, `snake_case` module names (`mod`, `use std::fs::{File, BufReader};`), and `.cx` syntax.

## Context & Vision
CoreX's package management must combine zero-friction developer ergonomics with rock-solid reproducibility and disk efficiency:
- **Zero-Friction Imports:** Developers can reference packages directly via short registry IDs or URLs (e.g., GitHub repositories), and `corex run` / `corex build` automatically fetches and resolves them on demand.
- **Content-Addressable Global Cache:** Downloaded packages are stored once in a centralized, content-addressable global cache on the machine (`~/.corex/cache`, avoiding duplicate downloads or duplicate files across projects) while using project-level lockfiles (`corex.lock`) for reproducible builds.

## Research Objectives
1. **Source Import & `corex.toml` Manifest Ergonomics:**
   - Design how `.cx` files and `corex.toml` manifests reference external packages (both registry packages and direct GitHub/Git URLs `[github.com/org/pkg@v1.2.0](https://github.com/org/pkg@v1.2.0)`, plus single-file `.cx` script imports) and how `corex` auto-synchronizes them without manual `install` rituals.
2. **Version Resolution Algorithm:**
   - Compare **Minimal Version Selection (MVS)** (Go's $O(V+E)$ deterministic algorithm requiring no SAT solver) vs. **PubGrub** (conflict-driven clause learning with human-readable error explanations).
   - Specify how diamond dependencies, major-version coexistence, feature flags, and local path overrides are handled.
3. **Content-Addressable Global Store (`~/.corex/cache`):**
   - Design the content-addressable storage layout using **BLAKE3** Merkle tree hashing (per-file content blobs + package directory manifest trees).
   - Analyze concurrent multi-process file locking, atomic cache writes, and **zero-copy VFS mapping** (mapping cached `.cx` files directly from the global read-only content store into the compiler's `SourceMap` without needing per-project `node_modules`-style copies!).
4. **Static Git/HTTP Registry Protocol & Cryptographic Supply-Chain Security:**
   - Design a static index / GitHub-compatible sparse registry protocol plus cryptographic BLAKE3 hash pinning and signature verification in `corex.lock`.

## Required Deliverables
1. **Complete `.cx` Package Import Rules, `corex.toml` Manifest & `corex.lock` Schemas.**
2. **Global Content-Addressable Cache (`~/.corex/cache/blake3/`) & Zero-Copy VFS Mapping Specification.**
3. **Dependency Resolution Algorithm & Offline/Hermetic Build Protocol.**

```

---

## `DR-12` (Plugs into `RDG-12` → `docs/research/DR-12.md`): Incremental Query Engine, Fault-Tolerant Lossless CST & Built-in LSP

```markdown
# Deep Research Request (DR-12): Fault-Tolerant Lossless CST, Incremental Query Engine & Built-in Language Server (`corex lsp`) Architecture

> **Attached Baseline Specifications (`DR-01`–`DR-03`):** Align all designs and `.cx` code snippets with the attached baseline reports:
> - **`DR-01.md`:** Zig Stage-0 implementation, `MultiArrayList` SoA storage, `u32` handles (`TokenIndex`, `NodeIndex`, `StringId`), and Section 2.2's recommendation of Carbon-style **Flat Postorder Parse Trees with Explicit State Stack** over pointer-heavy Red-Green trees.
> - **`DR-02.md`:** Linear-time mode-correct bidirectional type checking ($\Rightarrow$ synthesis / $\Leftarrow$ checking) and MVS parameter modes.
> - **`DR-03.md` (Authoritative for Surface Syntax):** 92-variant stateless `TokenKind` table, `LL(k)` + Pratt EBNF grammar, `[T]` vs. `[i]` `LL(1)` disambiguation via lexical casing (`TYPE_IDENT` vs. `IDENT`), and `;` statement termination.

## Context & Vision
CoreX packages a built-in Language Server (`corex lsp`), linter (`corex check`), and code formatter (`corex fmt`) directly inside the `corex` compiler binary. The compiler's lexer, parser, CST/AST, and semantic analyzer must be architected from Phase 1 around **fault-tolerant lossless syntax trees and demand-driven incremental computation** so editor interactions respond in `< 5 ms` even on 500,000-line codebases.

## Research Objectives
1. **Lossless Contiguous CST (`LosslessCstArena`) & Typed AST (`AstArena`) Architecture:**
   - Build upon `DR-01` Section 2.2 (Carbon-style flat postorder/bracketed SoA parse tree with explicit parser state stack, `MAX_PARSE_DEPTH = 512`) and `DR-03`'s 92-token grammar.
   - Specify how 100% of source bytes – including comments, blank lines, whitespace trivia, and malformed tokens – are represented losslessly alongside the SoA `TokenBuffer` so `corex fmt`, `corex upgrade`, and `corex lsp` round-trip any `.cx` file bit-for-bit without heap-pointer tree overhead.
2. **Fault-Tolerant Parsing & Bidirectional Type Recovery for Incomplete Code:**
   - Specify exact synchronization anchor sets for `DR-03`'s grammar (recovering cleanly at `;`, `{`, `}`, and top-level item starters `pub`, `fn`, `struct`, `enum`, `trait`, `impl`, `let`, `var`).
   - Specify how placeholder `Error` nodes propagate through `DR-02`'s bidirectional type checker (`Type::Error` unifying silently without cascading secondary errors) so autocomplete (`user.`) and signature help (`repo.find(`) work accurately while code is broken mid-keystroke.
3. **Demand-Driven Incremental Query Engine (`CompilerDb`) with Early Cutoff:**
   - Design the fine-grained query database (`parse_cst(FileId)` -> `lower_ast(FileId)` -> `item_tree(FileId)` -> `resolve_signatures(ModuleId)` -> `typecheck_body(DefId)` -> `verify_sast_mir(DefId)`).
   - Detail the **Early Cutoff** BLAKE3/Wyhash fingerprint mechanism: editing inside a function body re-parses that file and re-checks only that single `DefId` because the file's exported signature table fingerprint is unchanged.
4. **Built-In `corex lsp` Server Architecture:**
   - JSON-RPC 2.0 transport over stdio, lock-free cancellation of stale in-flight queries on `textDocument/didChange`, in-memory `Vfs` overlay buffers, semantic tokens, inlay hints (inferred `: Type`, implicit MVS borrow/move markers), and machine-applicable `CodeFix` actions.

## Required Deliverables
1. **Byte-Exact Data Structure Blueprint for `TokenBuffer`, `LosslessCstArena`, and `AstArena`** in Zig (Stage 0) and `.cx` (Stage 1).
2. **Fault-Tolerant Recovery Rules & Partial-AST Bidirectional Typing Rules** for `DR-03`'s grammar.
3. **Incremental Query Database (`CompilerDb`) & Early-Cutoff Invalidation Algorithm.**

```

---

## `DR-13` (Plugs into `RDG-13` → `docs/research/DR-13.md`): Intermediate Representations (`HIR` & SSA `MIR`) & Optimization Pipeline

```markdown
# Deep Research Request (DR-13): High-Level IR (`HIR`), Mid-Level SSA IR (`MIR`) & Optimization Pipeline for CoreX (.cx)

> **Attached Baseline Specifications (`DR-01`–`DR-03`):** Align all designs and `.cx` code snippets with the attached baseline reports:
> - **`DR-01.md`:** Zig Stage-0 implementation, `MultiArrayList` SoA storage, `u32` handles (`MirBlockId`, `MirValueId`, `TypeId`, `PackedOperand`, `MirLocation`), and dense `[]u64` bitsets.
> - **`DR-02.md`:** Establish **Block-Argument SSA IR** (MLIR `cf` / Cranelift CLIF / Swift SIL style with Braun forward SSA construction), **Maranget Pattern Matrix Decision Trees** with Jacobs clause-frequency heuristics, **Ghost Lifetime Instructions** (`access.let`, `access.inout`, `access.end`, `storage.move`, `storage.init`, `storage.deinit`), `#soa` field-pointer rewriting, and pointer-shape generic deduplication.
> - **`DR-03.md` (Authoritative for Surface Syntax):** `.cx` expressions, `[T]` generics, `|>` pipelines, `defer`, `?` propagation, and `match` patterns.

## Context & Vision
To support CoreX's compile-time evaluator (`comptime`), static vulnerability & memory verifier (`SAST`), automatic deterministic cleanup, and dual-mode backends (`--dev` and `--release`), the compiler needs clean, cache-friendly Intermediate Representations between the frontend `AST` and backend codegen.

## Research Objectives
1. **High-Level IR (`HIR`) Design & Desugaring:**
   - Define the exact lowering from `AstArena` (`DR-03`) to `HIR`: desugaring `|>` pipelines, postfix `?` error/option propagation, `for x in iter` loops, `let ... else` guards, string interpolation `"{x}"`, `#soa` element projection rewriting (`slice[i].field` -> `slice.field_ptr[i]`), and `bit_field` subscript synthesis (`DR-02`).
2. **Block-Argument SSA `MIR` with Place Projections & Ghost Instructions:**
   - Formalize the instruction and terminator catalog for CoreX's **Block-Argument SSA `MIR`** (`DR-02`).
   - Detail how memory places (`Place { base: LocalId, projections: Slice[Projection] }`) coexist with pure SSA register values and `DR-02`'s Ghost Lifetime Instructions (`access.let`, `access.inout`, `access.end`, `storage.*`) so the Phase 6 SAST & exclusivity verifier can reason precisely about disjoint struct fields (`&r.pos.x` vs. `&r.dim.y`), and then erase ghost instructions and promote non-escaped places into pure SSA values (SROA / `mem2reg`).
3. **Pass Ordering & Monomorphization Bloat Mitigation:**
   - Specify the exact `MIR` pass pipeline for `--dev` (minimal fast passes: ghost verification, drop/defer elaboration, monomorphization) vs. `--release` (inlining, SROA, Maranget switch fusion, SAST-driven bounds-check elimination, constant folding, dead-block/dead-code elimination, and `DR-02` pointer-shape identical code folding).
   - Define the `MIR` well-formedness verifier invariants checked after every pass.

## Required Deliverables
1. **Complete `HIR` and Block-Argument SSA `MIR` Instruction, Place & Terminator Catalog** with compact arena-allocated SoA data structures in Zig (Stage 0) and `.cx` (Stage 1).
2. **`AST` -> `HIR` -> `MIR` Lowering Algorithms** (including Braun SSA construction, Maranget decision-tree lowering, and `defer`/`errdefer` CFG edge elaboration).
3. **`MIR` Pass Ordering, Verification Invariants & Polymorphic Code-Bloat Mitigation Specification.**

```

---

## `DR-14` (Plugs into `RDG-14` → `docs/research/DR-14.md`): Zero-Legacy AST Migration Engine (`corex upgrade`) & Formatter (`corex fmt`)

```markdown
# Deep Research Request (DR-14): Zero-Legacy Automated Migration Engine (`corex upgrade`) & Canonical Formatter (`corex fmt`) for CoreX (.cx)

> **Attached Baseline Specifications (`DR-01`–`DR-03`, `DR-12`):** Align all designs and `.cx` code snippets with the attached baseline reports:
> - **`DR-01.md` & `DR-12.md`:** `LosslessCstArena`, `TokenBuffer` trivia representation, and `DiagnosticSink` machine-applicable `CodeFix` byte replacements.
> - **`DR-02.md` & `DR-03.md` (Authoritative for Surface Syntax & Formatting Rules):** Deterministic block-aware `;` statement termination, 4-space indentation, same-line `{`, trailing commas on multiline lists, leading `|>` / `.` multiline chains, and compiler-enforced lexical casing (`PascalCase` `TYPE_IDENT`, `snake_case` `IDENT`, `SCREAMING_SNAKE_CASE` `CONST_IDENT`).

## Context & Vision
CoreX enforces a strict **Zero-Legacy Compiler Philosophy**:
> *"Do not bloat or slow down the compiler with backward-compatibility branches for old language versions. The compiler should only ever target the current specification to stay as lean and fast as possible; if breaking syntax or standard library improvements are introduced in future versions, the built-in tooling should provide an automated migration command (`corex upgrade` / `corex fix`) that rewrites older `.cx` source code to the newest spec."*

Additionally, CoreX includes a deterministic built-in formatter (`corex fmt`) implemented in Phase 3 so all `.cx` code in the repository and ecosystem is canonically formatted from day one.

## Research Objectives
1. **Canonical Pretty-Printing & Formatting Engine (`corex fmt`):**
   - Design the Wadler-Lindig / `Doc` algebra (`Group`, `Indent`, `Line`, `SoftLine`, `IfBreak`, `LineSuffix`) operating directly over `DR-12`'s `LosslessCstArena` to enforce `DR-03`'s exact formatting rules.
   - Specify comment-attachment, blank-line preservation, and `corex fmt --fix` automatic casing/semicolon normalization so `corex fmt` is 100% idempotent (`fmt(fmt(x)) == fmt(x)`) and formats `>= 1,000,000` LOC/sec.
2. **Zero-Legacy Automated Source Migration Architecture (`corex upgrade`):**
   - Design `corex upgrade` so that **zero legacy grammar branches or deprecated AST nodes ever pollute the main compiler pipeline**:
     - How versioned migration rules (`v1.0 -> v1.1`, etc.) are represented as isolated CST token/pattern rewrite rules and semantic API rename tables inside the `upgrade` tool subsystem.
     - How `corex.toml` tracks the project's spec version (`corex = "1.0"`), detects when a project or cached dependency targets an older spec, and executes a one-command lossless upgrade (`corex upgrade`) preserving all comments and formatting.
     - How `DiagnosticSink` machine-applicable `CodeFix` edits unify with `corex fix` and `corex upgrade`.

## Required Deliverables
1. **`corex fmt` Document Algebra, Trivia-Attachment & Formatting Rules Specification** for `DR-03`'s grammar.
2. **`corex upgrade` Zero-Legacy Migration Engine Blueprint** (declarative CST/semantic rewrite rule representation, `corex.toml` version gating, and conflict-free byte-patch application).

```

---

## `DR-15` (Plugs into `RDG-15` → `docs/research/DR-15.md`): Stage-2 `.cx` Standard Library, TUI/CLI & Unified WebAssembly/Native UI Architecture

```markdown
# Deep Research Request (DR-15): Stage-2 Batteries-Included Standard Library (`std`), TUI/CLI Engine & Unified WebAssembly/Native App Architecture in CoreX (.cx)

> **Attached Baseline Specifications (`DR-02`–`DR-08`):** Align all designs and `.cx` code signatures with the attached baseline reports:
> - **`DR-02.md`:** VO-ADOH paradigm, Strict MVS parameter modes, implicit `context` (`context.allocator`, `context.logger`), `#soa` slices, `bit_field`, `SlotMap[K, V]` generational arenas, `Span16` unboxed HTTP spans, `simdjson`-style 64-bit contiguous JSON tape, Ratatui-style buffer-diffing TUI, and Xilem/Masonry-style `SlotMap` + `IdPath` + `Adapt` lens reactive UI architecture.
> - **`DR-03.md` (Authoritative for Surface Syntax):** Square-bracket generics (`Vec[T]`, `Result[T, E]`), `T?` option sugar, `@snake_case` attributes (`@cli_command`, `@arg`, `@route`, `@derive`, `@component`, `@state`), trailing declarative view blocks (`Card(padding: 16) { ... }`), and canonical casing (`PascalCase` types/variants, `snake_case` functions/methods/fields).
> - **`DR-04.md`–`DR-08.md`:** Constrained Type Groups (`Number`), `comptime` reflection, zero-GC `Arena` / `PoolAllocator` / MVS ownership, `Result[T, E]` + `?` error handling, and `TaskGroup` structured async I/O (`io_uring` / `IOCP` / `kqueue` / `wasm32`).

## Context & Vision
CoreX follows a **Two-Stage Standard Library** strategy:
- **Stage 1:** Minimal `core` intrinsics and OS syscall bindings inside the compiler bootstrap phase.
- **Stage 2:** A rich, "batteries-included", modular, tree-shakeable standard library written **100% in CoreX (`.cx`)** covering my primary personal and general-purpose use cases:
  1. Writing zero-cold-start, ultra-fast **CLI tools** and rich **Terminal UIs (TUIs)**.
  2. Building high-throughput, low-latency, lightweight **web backends and APIs**.
  3. Building snappy, lightweight, and visually polished **web applications (via WebAssembly `wasm32`) and native apps** without needing a separate frontend language (no JS/TS framework bloat).

## Research Objectives
1. **Modular, Tree-Shakeable `std` Package Hierarchy:**
   - Design the exact module hierarchy (`std::mem`, `std::col`, `std::str`, `std::io`, `std::fs`, `std::cli`, `std::tui`, `std::async`, `std::net`, `std::http`, `std::serde`, `std::crypto`, `std::ui`, `std::test`, `std::bench`) so importing a single module incurs zero dead-code or cold-start overhead.
   - Specify how `std` containers (`Vec[T]`, `Map[K, V]`, `SlotMap[K, V]`, `String`) integrate `DR-02`'s implicit `context.allocator` with explicit `&mut Arena` overrides.
2. **World-Class `std::cli` & `std::tui` Architecture:**
   - **`std::cli`:** Zero-allocation `comptime`-generated argument/flag/subcommand parser driven by `@cli_command`, `@arg`, and `@flag` attributes (`DR-03` Showcase 1) with automatic monochrome Unicode box-drawing (`╭`, `│`, `╰`, `▸`, `✓`, `✗`, `⚠`) + ANSI help generation (strictly zero colored emojis).
   - **`std::tui`:** High-performance Terminal UI engine building on `DR-02`'s double-buffered `Cell` grid, Cassowary/Flexbox layout solver, cell-level diff renderer, raw-mode mouse/keyboard/resize event stream, and synchronized terminal output (`DECSET 2026`) for tear-free 120 FPS rendering.
3. **High-Throughput `std::http` & `std::serde` Architecture:**
   - Zero-copy HTTP/1.1, HTTP/2, and WebSocket server/client using `DR-02`'s unboxed `Span16` parser, per-request `context.allocator` bump arena, `@route` attribute router (`DR-03` Showcase 2), and `comptime`-specialized `std::serde` (featuring `DR-02`'s 64-bit contiguous `simdjson` tape and zero-copy struct serialization).
4. **Unified `std::ui` for WebAssembly (`wasm32`) & Native Apps (Zero JS Framework):**
   - Flesh out `DR-02` & `DR-03` Showcase 4's reactive UI architecture (`@component`, `@state`, `Signal[T]`, trailing view blocks `Card(...) { ... }`, `SlotMap[WidgetId, WidgetNode]`, and `IdPath` + `Adapt` lens `&mut AppState` routing).
   - Specify the dual-target rendering backend: how the exact same `.cx` component tree compiles to (a) surgical binary DOM/Canvas2D/WebGPU command buffers over a tiny (`< 3 KB`) `wasm32` host bridge in the browser, and (b) hardware-accelerated native OS windows on desktop.

## Required Deliverables
1. **Complete `std` Module Map & Canonical `.cx` Public API Signatures** across all 15 `std::*` modules, strictly adhering to `DR-03` syntax and casing rules.
2. **Technical Blueprint for `std::cli` and `std::tui`** (double-buffered cell renderer, layout solver, and monochrome Unicode glyph widget toolkit).
3. **Technical Blueprint for `std::http` / `std::serde` and the Unified `std::ui` (`wasm32` + Native) Application Engine.**

```

---

## `DR-16` (Plugs into `RDG-16` → `docs/research/DR-16.md`): Dependency-Conflict Solution Synthesis, Ranking & Lossless `corex.toml` Quick-Apply

`````markdown
# Deep Research Request (DR-16): Pre-Verified Dependency-Conflict Solution Synthesis, Multi-Criteria Ranking & Lossless Interactive/LSP Manifest Quick-Apply for CoreX (.cx)

> **Live Repository & Attached Baseline Files (`PLAN.md`, `DR-{01,11,12,14,20}.md`):**
> - **Repository:** [corex-lang/corex](https://github.com/corex-lang/corex) (`main` branch – inspect `PLAN.md`, `docs/research/DR-01.md`–`DR-20.md`, and `stage0/src/` directly if web/GitHub access is available).
> - **`DR-01.md`:** Arena-allocated SoA data structures (`BumpArena`, `StringInterner`, `Span`, `FileId(u32)`), deterministic execution invariants, and monochrome Unicode + ANSI CLI diagnostics (`╭`, `│`, `╰`, `├`, `─`, `▸`, `•`, `✓`, `✗`, `⚠`; zero colored emojis).
> - **`DR-11.md` & `DR-20.md`:** `corex.toml` manifest and single-file `---` script frontmatter schemas, `corex.lock` schema, two-phase **Bounded-MVS + PubGrub CDCL** resolver, `SeriesKey` major-version partitioning, `[resolution].exclude` security/regression bans, `links` native C symbol uniqueness, `--locked` / `--offline` / `--frozen` hermetic build modes, and `DR-20` Audit 3.5's split (`35-LOC` Phase 9 PubGrub DAG + lossless `corex.toml` CST seam, with full counterfactual MCS/MaxSAT synthesis implemented `1x` in `.cx` in `Phase 13.2`).
> - **`DR-12.md` & `DR-14.md`:** Incremental `CompilerDb`, `DiagnosticSink`, `SuggestedFix` (`TextEdit` byte spans, `FixApplicability`, `EditPriority`), `TransactionalPatcher`, `corex upgrade` / `corex fix`, and `corex lsp` (`textDocument/codeAction`).

## Context & Vision
In `DR-11.md`, CoreX resolves 99.9% of dependency graphs automatically via Bounded-MVS, automatic cross-major symbol mangling, and PubGrub routing around excluded versions. However, when a dependency conflict is **genuinely ambiguous or unsatisfiable without altering user intent** (e.g., contradictory root `corex.toml` version bounds and `[resolution].exclude` rules, cross-major public API type mismatches, or conflicting native `links = "..."` C static libraries), `DR-11` currently stops after rendering PubGrub's plain-English root-cause proof tree.

CoreX should go one step further than `cargo`, `uv`, `go`, and `npm`:
1. Emit a crystal-clear monochrome diagnostic explaining the exact conflict cause (via `DR-11`'s PubGrub proof tree).
2. Automatically search and **mathematically pre-verify** distinct candidate ways to resolve the conflict (so the user never has to guess by trial-and-error, and choosing a displayed solution is guaranteed to produce a 100% conflict-free `corex.lock` without hitting a second downstream conflict).
3. Display the ranked, pre-verified solutions directly inside the same diagnostic (with exact `corex.toml` diff previews) and let the developer **apply a chosen solution in one step** – interactively in a TTY terminal (continuing the build immediately in-process), via a deterministic CLI flag in non-interactive shells, or via a one-click Quick Fix Code Action in `corex lsp` – while preserving 100% of comments and formatting in `corex.toml`.

## Research Objectives
Conduct a rigorous, evidence-based systems and solver-engineering analysis covering:
1. **Counterfactual Conflict-Solution Enumeration over Bounded-MVS + PubGrub (`< 10 ms` Budget):**
   - Analyze prior art in SAT/MaxSAT package conflict remediation – including SUSE `libsolv` (`zypper`/`dnf` problem-solution rules), MARCO/CAMUS Minimal Unsatisfiable Subset (MUS) & Minimal Correction Subset (MCS) duality, Partial Weighted MaxSAT, and OCaml `opam` (`MCCS` multi-criteria CUDF optimization).
   - Design the exact algorithm extending `DR-11`'s PubGrub decision-level-0 conflict DAG to enumerate distinct, minimal, **100% pre-verified** resolution candidates (covering single- and multi-package version bound adjustments, side-by-side major-version aliasing `pkg-v1 = { package = "...", version = "..." }`, `[resolution].exclude` narrowing, feature-flag adjustments, and `links` native library unification) under strict CPU/step caps so pathological graphs never blow up combinatorially.
2. **Security-Aware Multi-Criteria Ranking & Deduplication:**
   - Define a deterministic lexicographic objective function ranking candidate solutions by safety and minimal disruption (e.g., penalizing relaxation of CVE security exclusions in `[resolution].exclude`, preferring patch/minor bumps over major downgrades, minimizing total changed manifests/packages, and flagging any security or breaking-API implications explicitly).
3. **Lossless, Comment-Preserving `corex.toml` CST & `TransactionalPatcher` Lowering:**
   - Design a compact, arena-allocated, lossless TOML v1.0 Concrete Syntax Tree (supporting both project `corex.toml` files and single-file `.cx` `---` TOML frontmatter) that tracks exact byte `Span`s of keys, inline tables, arrays, and `#` comments.
   - Specify how each verified conflict solution lowers into conflict-free `SuggestedFix` (`[]TextEdit`) bundles compatible with `DR-14`'s `TransactionalPatcher` so rewriting dependency entries or inserting aliases preserves 100% of user comments, blank lines, and alignment.
4. **Interactive TTY Prompt, Non-Interactive CLI Flag & `corex lsp` Code Action Protocol:**
   - Specify the exact monochrome CLI diagnostic layout (`╭`, `│`, `╰`, `├`, `─`, `▸`, `•`, `✓`, `✗`, `⚠`) combining the PubGrub conflict proof tree, numbered verified solution cards with `corex.toml` diffs, and the interactive selection prompt.
   - Define strict safety and determinism guards: when interactive prompting is allowed (`stdin` & `stderr` TTYs, not `--locked` / `--frozen` / `--no-input` / `CI=true`), how in-process build continuation works immediately after patching `corex.toml` and writing `corex.lock`, how non-interactive CLI invocation (`corex fix` / `corex upgrade`) applies a chosen solution deterministically, and how `corex lsp` (`DR-12`) exposes each verified solution as a ranked `textDocument/codeAction` Quick Fix on `corex.toml`.

## Required Deliverables
1. **Formal Counterfactual MCS / MaxSAT Solution Enumeration & Security-Aware Ranking Algorithm** integrated with `DR-11`'s Bounded-MVS + PubGrub solver (including exact Zig / `.cx` SoA arena data structures and complexity/step bounds).
2. **Lossless `corex.toml` & Script-Frontmatter CST + Comment-Preserving `TextEdit` Patching Specification** integrated with `DR-14`'s `TransactionalPatcher`.
3. **End-to-End Monochrome CLI Diagnostic Layout, Interactive TTY State Machine, CLI Flags & `corex lsp` Code Action Specification** (with concrete conflict scenarios and exact rendered terminal examples).

## Output Formatting Requirement (CRITICAL)
Output your entire completed specification report wrapped inside **one single outer 4-backtick ````markdown … ```` code block** (using standard 3-backtick ``` fences for any inner code blocks or diagrams, monochrome Unicode glyphs `╭`, `│`, `╰`, `├`, `─`, `▸`, `•`, `✓`, `✗`, `⚠` with zero colored emojis, Unicode ellipsis `…` in prose, and en dashes ` – ` instead of em dashes) so the entire report can be copied and pasted directly into `docs/research/DR-16.md`.
`````

---

## `DR-17` (Plugs into `RDG-17` → `docs/research/DR-17.md`): Zero-Annotation Call-Graph Capability Sandboxing & `@no_alloc` / `@no_panic` Contracts

`````markdown
# Deep Research Request (DR-17): Zero-Annotation Interprocedural Call-Graph Effect/Capability Inference, Supply-Chain Lockfile Sandboxing & `@no_alloc` / `@no_panic` Verification for CoreX (.cx)

> **Live Repository & Attached Baseline Files (`PLAN.md`, `DR-{01,06,11,12,20}.md`):**
> - **Repository:** [corex-lang/corex](https://github.com/corex-lang/corex) (`main` branch – inspect `PLAN.md`, `docs/research/DR-01.md`–`DR-20.md`, and `stage0/src/` directly if web/GitHub access is available).
> - **`DR-01.md` & `DR-12.md`:** Arena-allocated SoA compiler tables (`BumpArena`, `CompilerDb` Early Cutoff, `DiagnosticSink`), monochrome CLI diagnostics (`╭`, `│`, `╰`, `├`, `─`, `▸`, `•`, `✓`, `✗`, `⚠`; zero colored emojis), and `< 10 ms` `corex lsp` protocol.
> - **`DR-06.md` & `DR-20.md`:** Phase 6 4-pass `MIR` SAST engine – specifically Pass 3 Tarjan Strongly Connected Component (SCC) bottom-up `FnRegionSummary` inference (extended by `DR-20` `D-02` with `own_frame_bytes` + `max_subtree_bytes` for `@max_stack(N)` and `D-04` 2-bit `ScratchEffect`), Pass 4 demand-sliced Pentagon (`MAX_SUB_VARS = 256` per `DR-20` `Fix-06A`), MVS `yield`-projection panic guards (`DR-20` `Fix-06B`), `DR-20` `Fix-17` sandbox hardening, and `DR-20` `D-08` `.cxi` public-interface digest export.
> - **`DR-11.md` & `DR-15.md`:** `corex.toml` / `corex.lock` package schemas, zero hidden pre-`main` `init()` constructors, zero arbitrary `build.rs` scripts, and explicit `Context` (`context.allocator`, `Context.scratch[0..2]`) propagation.

## Context & Vision
CoreX forbids pre-`main` global constructors and arbitrary Turing-complete build scripts, and Phase 6 (`DR-06` Pass 3) already traverses the `MIR` call graph bottom-up in Tarjan SCC order. By piggybacking a compact `EffectCapabilityMask` (`fs`, `net`, `env`, `process`, `ffi`, `unsafe`, `alloc`, `may_panic`) onto `FnRegionSummary`, CoreX unlocks two major capabilities with **zero permission annotations in ordinary `.cx` code** and **zero runtime overhead**:
1. **Compile-Time Supply-Chain Capability Sandboxing (Phases 6 & 9):** Automatically infer the exact OS/FFI capabilities transitively reachable from every package, record them in `corex.lock` and the `.cxi` public summary (`DR-20` `D-08`), and enforce `corex.toml` policies so if a compromised patch update to a pure library (e.g., JSON, math, formatting) suddenly touches `std::net`, `std::process`, or `ffi`, compilation halts before a single instruction runs.
2. **Hard Real-Time, Projection & Kernel Safety Contracts (`@no_alloc` & `@no_panic`, Phases 6 & 10):** Statically prove that annotated hot functions (and un-refilled non-`Copy` `subscript`/`yield` projection scopes per `DR-20` `Fix-06B`) never allocate heap memory and retain zero un-elided panic edges after demand-sliced Pentagon bounds verification.

## Research Objectives
1. **Compact `EffectCapabilityMask` Algebra, Indirect-Call Soundness & `DR-20` `Fix-17` Hardening:**
   - Design the exact bitmask layout (`u16` / `u32`) packed cleanly alongside `DR-06`/`DR-20`'s extended `FnRegionSummary` (`ret_provenance_mask`, `global_escape_mask`, `consumed_param_mask`, `param_flow_matrix`, `own_frame_bytes`, `max_subtree_bytes`, `ScratchEffect`) without breaking `CompilerDb` Early Cutoff.
   - Close all `DR-20` `Fix-17` sandbox bypasses: (a) enforce hermetic `MirVm` `comptime` (zero host syscalls) and package-root path-jailing on `@embed_bytes`; (b) taint any `extern` declaration, `@export`, `@link_name`, `@link_section` (e.g., `.init_array` / `.CRT$XCU`), or inline `asm` with `ffi | unsafe`; and (c) propagate `EffectCapabilityMask` soundly across function pointers (`fn(…)`), `@local` / `own` closures, and `dyn Trait` vtable dispatch without requiring verbose effect polymorphism on everyday `.cx` code.
2. **Exact `@no_alloc` & `@no_panic` Semantics on `MIR`:**
   - Define what constitutes an allocation (`context.allocator` / `System` heap vs. stack, `FixedBuffer`, or pre-allocated `Context.scratch[0..2]` checkpoints) and what constitutes a residual `may_panic` edge after `DR-06`/`DR-20` demand-sliced Pentagon bounds-check elision, division/overflow checks, `.unwrap()` / `unreachable` terminators, and MVS `yield` projection guards (`Fix-06B`).
   - Specify shortest-witness call-chain trace reconstruction so `@no_alloc`, `@no_panic`, and supply-chain capability diagnostics display the exact multi-hop `fn A -> fn B -> syscall/panic` chain with source spans.
3. **`corex.lock` / `corex.toml` Supply-Chain Policy, `.cxi` Digest Seam (`D-08`) & `corex check` / `corex lsp` Integration:**
   - Specify how per-package capabilities are serialized in `corex.lock` and hashed into the Phase 9 `.cxi` public-interface digest (`DR-20` Seam #7), how trust-on-first-lock vs. capability-escalation-on-upgrade blocking works in `corex build` / `corex upgrade`, how `corex.toml` can declaratively restrict dependency capabilities, and how `corex lsp` surfaces inferred capabilities/contracts on hover.

## Required Deliverables
1. **Formal `MIR` `EffectCapabilityMask` + Extended `FnRegionSummary` Layout, Indirect-Call Rules & `Fix-17` Sandbox Hardening Specification** (exact Zig / `.cx` SoA structs).
2. **`@no_alloc` & `@no_panic` Verification Rules, Shortest-Witness Call-Chain Diagnostic Renderer & `E03xx`/`W03xx` Catalog Entries** (preserving existing `E0301`–`E0307` / `W0308` codes).
3. **`corex.lock` / `corex.toml` Capability Schema, `.cxi` Digest Seam & `corex check` / `corex lsp` Specification.**

## Output Formatting Requirement (CRITICAL)
Output your entire completed specification report wrapped inside **one single outer 4-backtick ````markdown … ```` code block** (using standard 3-backtick ``` fences for any inner code blocks or diagrams, monochrome Unicode glyphs `╭`, `│`, `╰`, `├`, `─`, `▸`, `•`, `✓`, `✗`, `⚠` with zero colored emojis, Unicode ellipsis `…` in prose, and en dashes ` – ` instead of em dashes) so the entire report can be copied and pasted directly into `docs/research/DR-17.md`.
`````

---

## `DR-18` (Plugs into `RDG-18` → `docs/research/DR-18.md`): Deterministic `Context` Simulation (`corex test --sim`) & Native Coverage Fuzzing (`corex test --fuzz`)

`````markdown
# Deep Research Request (DR-18): Deterministic Concurrency/Fault-Injection Simulation (`corex test --sim`) & Zero-Config Coverage-Guided Native Fuzzing (`corex test --fuzz`) for CoreX (.cx)

> **Live Repository & Attached Baseline Files (`PLAN.md`, `DR-{01,08,09,15,20}.md`):**
> - **Repository:** [corex-lang/corex](https://github.com/corex-lang/corex) (`main` branch – inspect `PLAN.md`, `docs/research/DR-01.md`–`DR-20.md`, and `stage0/src/` directly if web/GitHub access is available).
> - **`DR-08.md` & `DR-20.md`:** Caller-inlined stackless coroutines (`<= 16 KiB` static frame cap), lexical `TaskGroup` nurseries, `@linear` `CompletionReaper` DMA-safe cancellation (`Fix-08B`), `Context.reactor: *const ReactorVTable` (`25-LOC` Phase 8 seam), and `Fix-18A` (`Context.rng`-seeded `Map`/`Set` + `--sim` warning on pointer-to-integer `&x as usize` casts).
> - **`DR-09.md`:** Dual-mode codegen (`-ofmt=c` + LLVM 20–23 AOT via `corex_llvm.cpp` in `Pre-v0.0.1`, plus self-hosted Tier C `--dev` in `Phase 13.0`).
> - **`DR-15.md`:** Explicit `Context` register/slot (`allocator`, `scratch[0..2]`, clocks, entropy, reactor) and `std::test` architecture.

## Context & Vision
CoreX routes all memory allocation, monotonic/wall clocks, entropy, and async `TaskGroup` / completion I/O through its explicit `Context` rather than hidden OS globals. This architecture enables two built-in `corex test` verification engines with **zero production runtime overhead**:
1. **Deterministic Simulation & Fault-Injection Testing (`corex test --sim --seed <u64>`, Phases 8 & 11):** Inspired by FoundationDB, TigerBeetle VOPR, and Rust `turmoil`/`loom`, swap in a deterministic single-threaded simulation `Context` that virtualizes time (running hours of timeouts in microseconds), deterministically permutes `TaskGroup` task wakeups and I/O completions, and systematically injects `Allocator` `OOM` and I/O errors with 100% bit-exact replay from a 64-bit seed.
2. **Zero-Config Coverage-Guided Native Fuzzing & Counterexample Shrinking (`corex test --fuzz`, Phases 7 & 11):** Upgrade `DR-15`'s basic PRNG property fuzzer into compiler-instrumented coverage-guided fuzzing (using lightweight 8-bit edge counters in `--fuzz` builds) with structure-aware input mutation, automatic counterexample minimization, and zero-friction deterministic regression corpus snapshots.

## Research Objectives
1. **Zero-Overhead `Context` Seam & Deterministic Simulation Reactor (`corex test --sim`):**
   - Specify the exact `Context` interface in Phase 8 / Phase 11 so production `--release` builds inline direct OS clock/reactor calls with zero vtable indirection penalty, while `--sim` builds bind a seeded deterministic `SimReactor` + virtual clock + PRNG + iterative/random `OOM` fault-injecting `Allocator`.
   - Guarantee strict determinism (banning or trapping unseeded host syscalls, hash-seed randomization, and pointer-address ordering leaks during `--sim` execution).
2. **Minimal-Bloat Coverage Instrumentation & Structure-Aware Shrinking (`corex test --fuzz`):**
   - Compare LLVM `SanitizerCoverage` (`inline-8bit-counters` + `pc-table` + CMP tracing in `corex_llvm.cpp`) vs. `MIR` / Tier-C `--dev` edge counters so Stage-0 and Stage-1 compiler complexity stays minimal while fuzzing throughput remains high.
   - Design an in-process zero-libFuzzer `.cx` fuzzing loop + byte-stream-backed structure-aware generator/shrinker (`Arbitrary` trait / internal-choice-sequence shrinking like Hypothesis/`proptest`) that turns any discovered panic, SAST assertion, or invariant failure into a committed, deterministic `@test` corpus entry.

## Required Deliverables
1. **`Context` Simulation Seam & Deterministic `SimReactor` / Virtual-Time / `OOM` Fault-Injection Specification.**
2. **Compiler `--fuzz` Instrumentation Contract (`corex_llvm.cpp` / `--dev`), In-Process Coverage-Guided Mutation Engine & Counterexample Shrinker Blueprint.**
3. **CLI Workflow, Corpus Layout & Monochrome Terminal Output Specification for `corex test --sim` and `corex test --fuzz`.**

## Output Formatting Requirement (CRITICAL)
Output your entire completed specification report wrapped inside **one single outer 4-backtick ````markdown … ```` code block** (using standard 3-backtick ``` fences for any inner code blocks or diagrams, monochrome Unicode glyphs `╭`, `│`, `╰`, `├`, `─`, `▸`, `•`, `✓`, `✗`, `⚠` with zero colored emojis, Unicode ellipsis `…` in prose, and en dashes ` – ` instead of em dashes) so the entire report can be copied and pasted directly into `docs/research/DR-18.md`.
`````

---

## `DR-19` (Plugs into `RDG-19` → `docs/research/DR-19.md`): Stateful Live Hot-Reloading (`corex run --watch`), `@must_vectorize` SIMD Contracts & Cluster Simulation

`````markdown
# Deep Research Request (DR-19): Forward-Compatible Phase-7 Hot-Reload Seam & Post-v0.0.1 (`0.x`) Stateful Live Hot-Code Patching (`corex run --watch`), `@must_vectorize` SIMD Contracts & Multi-Node Simulation for CoreX (.cx)

> **Live Repository & Attached Baseline Files (`PLAN.md`, `DR-{01,06,08,09,15,20}.md`):**
> - **Repository:** [corex-lang/corex](https://github.com/corex-lang/corex) (`main` branch – inspect `PLAN.md`, `docs/research/DR-01.md`–`DR-20.md`, and `stage0/src/` directly if web/GitHub access is available).
> - **`DR-09.md` & `DR-20.md`:** `50-LOC` Phase 7 `--dev` `GOT` indirection + `{TypeId, LayoutShapeKey, FieldHash64}` + `poll_reload()` + `LoopContractMask` seams (`DR-20` Seam Checklist #3–#4), `SIGKILL`-safe macOS `UnlinkAndReplace` (`Prune-02`), self-hosted `Phase 13.0` Tier C `--dev` native emitter (`Prune-01`), delayed-unroll `@must_vectorize` (`Audit 3.7`), and TigerBeetle VOPR-style two-phase (*Safety* → *Frozen-Liveness*) multi-node simulation (`Audit 3.7`).
> - **`DR-06.md` & `DR-08.md`:** Strict MVS ownership (`Copy`, `AutoDrop`, `@linear`), `SlotMap` UI state arenas, and structured `TaskGroup` event loops.
> - **`DR-15.md`:** `std::tui`, `std::http`, and GPUI/Masonry-style `std::ui` architecture (`Phase 13.1`–`13.4`).

## Context & Vision
To keep CoreX's `v0.0.1` initial self-hosting critical path (`Phases 6–12`) lean so Stage-0 Zig is retired as quickly as possible while unlocking major `Phase 13` (`Post-v0.0.1` / `0.x`) capabilities without rewriting the backend, `DR-19` specifies two tiers:
1. **Pre-v0.0.1 Forward-Compatible Seam (Phase 7 – Tiny Footprint):** Define the minimal `Atom` / `GOT` symbol-indirection and `TypeLayoutHash` metadata table to emit in Phase 7 `--dev` builds so Phase 13 requires zero backend rewrite.
2. **Post-v0.0.1 (`0.x`) Phase 13 Capabilities (implemented directly in the self-hosted `.cx` compiler once Stage 0 is retired):**
   - **Sub-50ms Stateful Live In-Process Hot-Code Reloading (`corex run --watch`):** Patch updated machine code directly into a running `--dev` process across Linux, macOS (`MAP_JIT` / `pthread_jit_write_protect_np`), and Windows (`VirtualProtect` / IPC shim), preserving live `AppState` and `Arena` memory at quiescent frame/request boundaries whenever `TypeLayoutHash` is unchanged and cleanly restarting when `struct`/`enum` layouts change.
   - **Target-Verified Hardware SIMD Contracts (`@must_vectorize`):** Per-target static verification of loop vectorization and lane widths across `x86_64` (`AVX2`/`AVX-512`), `aarch64` (`NEON`/`SVE`), and `wasm32` (`SIMD128`), plus `corex lsp` SIMD remarks.
   - **Multi-Node Deterministic Cluster & Crash-Consistency Simulation:** Extend `DR-18`'s `corex test --sim` to multi-node virtual networks (partitions, packet reordering) and virtualized power-loss/fsync crash-consistency testing.

## Research Objectives
1. **Minimal Phase-7 `Atom` / `GOT` & `TypeLayoutHash` Seam (`< 200 LOC`):**
   - Specify the exact metadata records and epoch-quiescent safepoint protocol needed in Phase 7 `--dev` builds so `--release` pays zero cost and Phase 13 plugs in cleanly.
2. **Cross-OS Live Process Patching & Memory-Safety Soundness (Phase 13):**
   - Solve active stack-frame hazards, stale function pointers / vtables, TLS/static state, `@linear` OS handles, and OS `W^X` code-signing constraints across Linux, macOS Apple Silicon, and Windows without permitting Use-After-Free or type confusion under MVS.
3. **Deterministic `@must_vectorize` Verification & Multi-Node Virtual Network/FS Architecture (Phase 13):**
   - Design target-parameterized `@must_vectorize` verification over LLVM optimization remarks / `#soa` loop IR without false-positive brittleness in `--dev` mode, and specify multi-node virtualized TCP/UDP + page-cache/fsync simulation over `DR-18`'s `SimReactor`.

## Required Deliverables
1. **Exact Phase-7 Forward-Compatible `Atom` / `GOT` & `TypeLayoutHash` Binary Seam Specification.**
2. **Phase-13 Cross-Platform Stateful Live Hot-Reloading Architecture & MVS Soundness Proof.**
3. **Phase-13 `@must_vectorize` Target Contract Specification & Multi-Node Network/Storage Simulation Blueprint.**

## Output Formatting Requirement (CRITICAL)
Output your entire completed specification report wrapped inside **one single outer 4-backtick ````markdown … ```` code block** (using standard 3-backtick ``` fences for any inner code blocks or diagrams, monochrome Unicode glyphs `╭`, `│`, `╰`, `├`, `─`, `▸`, `•`, `✓`, `✗`, `⚠` with zero colored emojis, Unicode ellipsis `…` in prose, and en dashes ` – ` instead of em dashes) so the entire report can be copied and pasted directly into `docs/research/DR-19.md`.
`````

---

## `DR-20` (Plugs into `RDG-20` → `docs/research/DR-20.md`): Holistic Superpower Catalog, Soundness Fixes & Pre-`v0.0.1` Scope Audit

> Resolved and committed in [DR-20.md](DR-20.md) (`Bucket A` `Phases 6–11` integrations, `Bucket B` `Phase 13.0`–`13.4` post-`v0.0.1` capabilities, `Bucket C` `Prune-01`–`07` / `Reject-01` scope and soundness amendments, and the `195-LOC` Pre-`v0.0.1` Seam Reservation Checklist).

---

## `DR-21` (Plugs into `RDG-21` → `docs/research/DR-21.md`): Surface Syntax, Standard Namespace (`cx.*`) & Zero-Cost Ergonomic Elevation

> Resolved in [DR-21.md](DR-21.md) (`ADR-21A`/`21B` `cx.*` public standard namespace + `--internal-core` Stage-1 kernel boundary, `ADR-21C` unified `.` path/member separator retiring `::`, `SE-01`–`SE-08` zero-cost surface elevations – flow-sensitive `is` chains retiring `if let`/`while let`, `(x := expr)` condition bindings, `orelse` `T?` coalescing, `$` slice length indexing, `for item, i`, `T?` labeled value-break loops, `= expr;` functions + named/default call arguments, and `with context.<slot> = expr` blocks – plus `UR-21-00`–`UR-21-07` `corex upgrade` rules).

---

## `DR-22` (Plugs into `RDG-22` → `docs/research/DR-22.md`): Definitive Surface Syntax Canonicalization, Micro-Ergonomic Polish & Zero-Cost Language Advantages

> Resolved in [DR-22.md](DR-22.md) (`ADR-22A`–`22F` One Canonical Way surface lock – word-based `and`/`or`/`not` + `~x`, `let`/`var` + `&T`/`&mut T`/`own T`/`&out T` MVS parameter modes with callee-local `var x: T`, payload-first `T!E` + 4-tier `Type` precedence, `@attr(k: v)` + `bit_field Name: uN` + `enum Name: Int` + `.len()` + `Number` + `@no_alloc`, 4-tier `pub(super)`/`pub(pkg)`/`pub` visibility, and `*T`/`*mut T`/`*opaque` + `&raw [mut]` + postfix `ptr.*` – alongside `120` `TokenKind`s, `SE-09`–`SE-23` zero-cost language advantages, and `UR-22-00`–`UR-22-06` `corex upgrade` rules).

---

## `DR-23` (Plugs into `RDG-23` → `docs/research/DR-23.md`): Pre-Stdlib Surface Syntax Audit – Docstrings, Method Attachment, Conditionals, Scalar Casing, Discard Statements & Type Annotations

> Resolved in [DR-23.md](DR-23.md) (`ADR-23A`–`23F` final pre-stdlib surface lock – strict line-only `///` outer item docs + file-top-only `//!` module headers banning `/**`/`/*!` block doc comments, separate `impl` blocks banning inline type-body `fn`/`subscript` and `pub impl`, compositional two-token `else if` over `elif`, 20 lowercase `PRIM_TYPE` scalars with O(1) `E0403` foreign-scalar hints, bare `_ = expr;` as the sole statement-level discard retiring non-binding `let _ = expr;` / `var _ = expr;`, and postfix colon `x: T` type annotations – adding `0` `TokenKind`s [`120 / 128`], diagnostics `E0118`, `E0229`–`E0236`, `E0439`, and `UR-23-00`–`UR-23-06` `corex upgrade` rules).

---

## `DR-24` (Plugs into `RDG-24` → `docs/research/DR-24.md`): First-Principles Surface Polish – `<= 2`-Char Comments & Docstrings, String/Char Quotes & Interpolation, Compact Attributes & Inline Conditionals

> Resolved in [DR-24.md](DR-24.md) (`ADR-24A`–`24D` first-principles surface polish – 2-char stateless line-only `//`, `/|` vertical-wall outer docstring, and `/#` top-of-file module banner docstring retiring `/* … */`, `///`, and `//!` while banning `\t` tab indentation; unprefixed plain `"…"` `str` with literal `{`/`}` paired with explicit `f"…"` / `f#"…"#` interpolation [`TokenKind.fmt_string_lit`, `121 / 128`], `'a'`/`b'a'` scalars, and `"<newline> … "` dedented multiline strings retiring `"""`; consolidated `@repr(C, align: …, packed: true, zero_pad: true)` + `@link(name: …, section: …)`, `<= 100`-col horizontal `corex fmt` `@attr` packing, and `W0333` private-contract stripping; and `if cond => a else b` inline conditional expressions – plus diagnostics `E0115`–`E0116`, `E0118`, `E0237`–`E0239`, `W0119`, `W0120`, `W0333`, and `UR-24-00`–`UR-24-06` `corex upgrade` rules).

---

## `DR-25` (Plugs into `RDG-25` → `docs/research/DR-25.md`): Built-In Style & Clarity Linter (`corex check`), Auto-Fix Catalog, `corex.toml` Config & 4-Scope Suppression

> Resolved in [DR-25.md](DR-25.md) (`ADR-25A`–`25C` built-in linter and configuration lock – 47-rule v1.0 catalog [`RuleId 0..46` in `RuleMask64`, `4.48 KiB` `.rodata`, `0` `TokenKind` delta, `34/47` auto-fixable] with bijective `[W0xxx/kebab-case]` addressing across 6 categories fused into existing single-pass compiler hooks; zero-dotfile `[lint]`, `[fmt]`, and `[lsp]` inside `corex.toml` with implicit `[workspace.lint]` inheritance, `[[lint.overrides]]` globs, `E0017`–`E0020`/`W0005` guardrails, and `< 0.3 ms` `CompilerDb` `project_file_diagnostics` leaf re-projection; and orthogonal 4-scope suppressions pairing `corex.toml` globs, file-top `// corex check: file-expect(…) -- …` / `file-allow(…)`, laminar AST `@expect(…, reason: "…")` / `@allow(…)`, and trailing `// corex check: expect(…) -- …` / `allow(…)` with `E0240` blanket-ignore bans and `W0002` self-cleaning `--fix` pruning).

---

## `DR-26` (Plugs into `RDG-26` → `docs/research/DR-26.md`): Final Pre-Self-Hosting Surface Grammar, Compile-Time Type Reification & MVS/SAST Ergonomics Lock

> Resolved in [DR-26.md](DR-26.md) (`ADR-26A`–`26F` final pre-self-hosting CoreX v1.0 lock – `fn sig -> T => expr;` on non-`unit` functions [`E0241`, `E0242`, `W0211`], statement-terminated braced control flow [`E0243`], `@cfg(k != v)`, `with` struct-lit lookahead, and `@linear` `..` rest patterns; closed multi-target `impl [Trait for] T1 | T2 | …` [`E0442`, `E0443`] + 6 atomic `+%=`, `-%=`, `*%=`, `+|=`, `-|=`, `*|=` tokens [`127 / 128` inside `16 B` `TokenSet128`, bit `127` spare]; body-scoped `@Type(const MetaTypeId)` [`E0444`] + `@variant_{tag,init,field,extract}` [`E0523`]; scoped `@attribute_schema` `T → .Some(val)` lifting [`W0212`], `comptime` `lhs = f"…"` `: str` propagation [`E0445`] + `ComptimeStrBuilder`, and `.data.rel.ro` vtable promotion + `(extern "C" fn(…))?` `ReactorVTable` slots; transparent `match &Enum` deref + explicit `&x`/`&mut x` borrows [`E0446`], split-edge `errdefer` `@linear` CFG discharge [`E0447`, `W0336` `unreachable-errdefer`], `T?.take`/`replace`, `[.None; N]` & `for x in own arr`, and pointer-free `E` provenance stripping; 5-variant `MemoryOrder` [`Consume` removed, `E0448`], `@no_panic` `[T].get*`/`chunk_at[N]` + `&[]`, `[u8].read_{le,be}_u*`/`write_*`, raw-pointer `.null` [`E0449`], `@simd_store_unaligned` [`E0450`], pointee `==` on `&T` + `@ptr_eq`, `arr[a..b]` + `b"…"` `==`, and `UR-26-00`–`UR-26-08` `corex upgrade` rules).

---

## `DR-27` (Plugs into `RDG-27` → `docs/research/DR-27.md`): Structured `/|` Docstring Micro-Grammar, IDE Hover/Rename UX, `corex fmt` Auto-Ordering & `W0xxx` Validation

> Resolved in [DR-27.md](DR-27.md) (`ADR-27A`–`27D` structured zero-redundancy `/|` docstring lock – `0` `TokenKind` delta; CommonMark-disjoint operator-mirrored sigils `: name:`, `->`, `! Variant:` / `! Outer.Inner:`, `?`, and `unsafe:` plus casing-disambiguated `[SymbolPath]` intra-doc links; zero-copy `DocAst` SoA trivia sub-scanner with Barrier-1 Early Cutoff; CST-pure `corex fmt` section ordering, parameter auto-sorting, and `< 150`-col `+4`-space hanging indents paired with semantic `corex check --fix` cross-module `! Variant:` sorting; `10` zero-noise warning lints [`RuleId 47..56` → `57 / 64` in `RuleMask64`, `W0213`–`W0215`, `W0415`–`W0421`]; and tight bulleted `corex lsp` hover cards, bit-8 `documentation` semantic tokens, `: `/`! ` snippet completion, and atomic bidirectional `F2` rename).

---

## `DR-28` (Plugs into `RDG-28` → `docs/research/DR-28.md`): First-Class AI-Agent Toolchain, Token-Minimal Structured Diagnostics, Sub-5 ms `corex doc` & Embedded `--llm-guide`

> Resolved in [DR-28.md](DR-28.md) (`ADR-28A`–`28D` AI-agent-native toolchain lock – `0` `TokenKind` delta; streaming `--format=ndjson` / `--format=json` v1 wire protocol [`195–296 B`, `64–107` BPE tokens/diag, 4-int `[start_b, end_b, line, col]` spans, `DR-17` `wit` hops, `"fixed": true` audit retention, `--sim`/`--fuzz` replay records, `--fix-code`, `--max-errors`, `--explain`, `E0022`]; zero-daemon `< 5 ms` `corex doc` CLI [`.cxi`+`.cxd` `mmap` & CST `subtree_size` body-skip, 1-turn inline `T!E` error-variant expansion, `FnRegionSummary` contract footer, `--signatures`, `--search`, `--format=md|json`, `E0021`]; `<= 4.00 KiB` raw-DEFLATE `.rodata` `corex doc --llm-guide` verified by `drift_guard_test`; and `Stage L0` 1-line `corex.toml` agent hint + `Stage L2` `llmstxt.org` v2 `/llms.txt` & `Accept: text/markdown` pipeline).

---

## Companion Pre-`Phase 12` Standard Library Specification: `STD-08` (`XulbuX`-Grade `cx.color`, `cx.ansi`, `cx.cli` v2 & Civil `cx.time`)

> Resolved in [stdlib/STD-08.md](stdlib/STD-08.md) (`ADR-STD08-A`–`ADR-STD08-E`; prompt cataloged in [docs/research/stdlib/PROMPTS.md](stdlib/PROMPTS.md)).

---

## `DR-29` (Plugs into `RDG-29` → `docs/research/DR-29.md`): Holistic Return-Type Syntax (`:` vs. `->`) & Co-Designed Callable, Closure, and `/|` Docstring Grammar

> Resolved in [DR-29.md](DR-29.md) (`ADR-29A`–`29C` universal `:` return-type & callable/closure/`/|` grammar lock – `-1` `TokenKind` retiring `TokenKind.arrow` `->` → **`126 / 128`** contiguous `enum(u8)` tokens [`0..125`, `2` spare bits `126..127` in `TokenSet128`]; universal postfix `: ReturnType` across `fn`, `trait`/`impl` methods, `subscript`, `test`, `bench`, `fn(A): B`, and `[own] |A|: B` [`: unit` omitted; adjacent `-` + `>` recovered in `O(1)` via `E0244`]; co-designed closures preserving terse untyped `|x| expr` while requiring `=> expr` or `{ … }` on return-typed `|x: A|: B => expr` [`E0245`], parenthesized outer `(CallableType)?` / `(CallableType)!E` postfix guard [`E0246`], and canonical `: (CallableType)` `corex fmt` return grouping; `/| =>` return docstring sigil harmonization [`0` `RuleMask64` delta, `W0215` auto-fixing legacy `/| ->`]; and `UR-29-00`–`UR-29-02` fused with `UR-26-00`–`UR-26-08` for single-pass `Phase 11.4a` migration).

---

## `DR-30` (Plugs into `RDG-30` → `docs/research/DR-30.md`): First-Principles Module System, Zero-Boilerplate Filesystem Discovery, Import (`use`) Grammar, Relative Paths & Visibility

> Resolved in [DR-30.md](DR-30.md) (`ADR-30A`–`30D` bijective module & dual-axis import architecture – `-1` `TokenKind` retiring `TokenKind.kw_mod` `mod` [`E0250`, banning `mod.cx`/`index.cx` `E0023`]; strict **`1 File == 1 Module`** filesystem bijection [`src/a/b.cx` ↔ `a/b`, `src/lib.cx` ↔ `pkg`] with **import-driven `O(1)` `VfsSourceMap` exact-path lookup** [`0` `readdir`] and file-top **`@cfg(expr);`** `11`-token Early Cutoff; **dual-axis header-only `use` grammar** `[Vis] use <ModuleSpec> [as (<id> | "_")][.<SymbolTree>];` separating `/` module paths [`cx/fs`, `pkg/a`, `./sib`, `../up`, `"url@ver[/sub]"`] from `.` symbol/variant projection [`use cx/fs as fs.{BufReader, File};`, retiring `{self}` `E0253`, `*` globs `E0251`, and all-dot module paths `E0254`]; 4-tier `private` < `pub(super)` < `pub(pkg)` < `pub` visibility paired with hard-enforced `**/internal/**` directory jailing [`E0025`]; 4-tier `corex fmt` import merging/sorting, `W0216`–`W0217` [`RuleId 57..58`], and `UR-30-00`–`UR-30-05`).

---

## `DR-31` (Plugs into `RDG-31` → `docs/research/DR-31.md`): First-Principles Type Casts (`as`), Generic Constraint Algebra (`+`/`&`/`|` & `where`), Layout/Type Modifiers (`#soa`, `bit_field`, `distinct`, `dyn`/`any`) & `subscript`/`extern` Consistency

> Resolved in [DR-31.md](DR-31.md) (`ADR-31A`–`31D` modal type conversions, symmetric constraints, layout modifiers & MVS/FFI harmonization – `-1` `TokenKind` retiring `TokenKind.hash_soa` `#soa` in favor of **`@soa`** [`E0257`]; **modal `as` cast family** at `0` new tokens [`x as T` portable lossless widening only `E0451`, `x as% T` bit-truncating/lossy-round, `x as| T` clamping/saturating, `x as? T` fallible `T?` incl. `Int as? BackedEnum`, `W0218` `RuleId 59`] + provenance-preserving **`ptr.cast[U]()`/`cast_mut()`/`addr()`/`with_addr()`/`from_addr()`** & **`@bit_cast[T](x)`** [`E0452`]; symmetric **`&`/`|` generic bounds** + inline `[I: Iterator[Item = T]]` & `[Self: Clone]` [retiring declaration `where` clauses & `Type is Pat` `E0256`, while leaving `kw_where` dedicated to `DR-32` `match` guards] + **`&dyn Trait` / `OwnPtr[dyn (A & B)]`** [`any` retired `E0454`]; auto-width **`bit_field`** with host-typed **`Int[W]`** [`u8[7]`] + **`_: W = 0`** padding [`E0453`, `W0422` `RuleId 60`] and **`@repr(transparent) struct Id(vis T);`** `.0` newtypes [retiring `distinct`/`~id`/`~T` `E0258`]; MVS **`subscript { & => …, &mut => … }`** & **`extern "C" { let a: T; var b: T; }`** [`E0259`, `E0455`]; and `UR-31-00`–`UR-31-06` migrating all `4,170` `as` sites).

---

## `DR-32` (Plugs into `RDG-32` → `docs/research/DR-32.md`): Control-Flow Labels, Pattern-Matching Micro-Grammar (`@`, Guards, `..`), Scoped Captures & `DR-03` Dead-Syntax Pruning (`|>`, `let…else`)

> Resolved in [DR-32.md](DR-32.md) (`ADR-32A`–`32D` symmetric labels, sigil-clean patterns, scoped captures & `TokenSet128` prune – `-1` `TokenKind` retiring `TokenKind.pipe_gt` `|>` [`E0264`] → **`123 / 128` final v1.0 `TokenKind`s** [`0..122`, **`5` spare bits `123..127`** in `TokenSet128`] and **14 contiguous Pratt tiers (`2..28`)**; 100% symmetric **`^label`** jumps on `for`/`while`/`loop`/`match` [`^find for … { break ^find i; }`, `^fsm match … { continue ^fsm .Next }`, rejecting labeled `{ }` blocks `E0260` and unlabeled `break` inside `^fsm match` `E0456`]; sigil-clean **`[var | & | &mut] x := SinglePat`** sub-bindings [retiring `@` patterns `E0261`], **`Pat where CondExpr =>`** `match` guards [retiring `Pat if cond =>` `E0262`, `W0221` `RuleId 62`], **`[h, ..&mid, t]`** slice rest captures + `W0220` [`RuleId 61` → **`63 / 64` total `RuleMask64` lints**] char-range guard [`E0458`], and **`let…else` retirement** [`E0263`]; **`catch |[var | &]e|`**, read-only **`errdefer |e|`**, `for Pat [, i] in [own] iter` [`E0459`], braceless **`defer SimpleCleanupStmt;`**, and multi-slot `with` `StructLit` lookahead; and `UR-32-00`–`UR-32-05`).

---

## `DR-33` (Plugs into `RDG-33` → `docs/research/DR-33.md`): Dual Module + Symbol `use` Micro-Grammar (`as fs.{…}` Replacement) & Canonical Single-Symbol `{…}` Delimiter Law

> Resolved in [DR-33.md](DR-33.md) (`ADR-33A`–`33B` dual module+symbol `use` & exception-free single-symbol brace normalization – `0` `TokenKind` delta [`123 / 128`, `5` spare bits `123..127` in `TokenSet128`], `0` `RuleMask64` delta [`64 / 64`], and `0` pre-`v0.0.1` `UR-*` rules; **`ADR-33A` spaced intersection-and-projection dual connector** `[Vis] use <ModuleSpec> [as <IDENT>] & .<SymbolTree>;` [`use ./fs & .FsError;`, `pub use ./col & .{Deque, Map, Set, SlotMap, Vec};`, `use cx/fs as vfs & .BufReader as Reader;`, retiring `as fs.{…}` via 1-pass `E0253` fix and recovering `&{…}` / `& {…}` via `E0252`]; **`ADR-33B` Regime 1 universal `arity >= 2` `{…}` brace law** unwrapping 1-item `.{Sym}` → `.Sym` and `Type.{Variant}` → `Type.Variant` [plus stripping identity `use ./fs as fs;`] across 5-step comment-preserving `corex fmt`, 1-pass `W0202` `RuleId 13` auto-fixes, and `W0404` 2-to-1 pruning [`-69.2%` `{}` glyphs, `32%` vs. `96%` rainbow-braced lines]; and quiet `punctuation.*.import.corex` scoping on `./`, `../`, `/`, `.`, and `&` in `vscode-ext-corex` & `corex lsp`).

---

## `DR-34` (Plugs into `RDG-34` → `docs/research/DR-34.md`): Keyword Call & `@attribute` Arguments (`=` vs. `:`), Call-Site Argument Punning & First-Principles Fixed-Size Array Syntax (`[T; N]` vs. Alternatives)

`````markdown
# Deep Research Request (DR-34): Empirical & Compiler-Engineering Investigation of Keyword Argument / `@attribute` Punctuation (`=` vs. `:`), Call-Site Same-Name Argument Punning, and Fixed-Size Array / Repeat-Literal Syntax (`[T; N]` vs. Alternatives) for CoreX (.cx)

> **Research Execution Requirement:** Conduct a multi-source external literature, language-specification, and production compiler-frontend `Deep research` investigation before synthesizing the final CoreX ADR specification. Survey published programming-language human-factors and eye-tracking literature (Green & Petre's *Cognitive Dimensions of Notations*, Stefik & Siebert's empirical syntax trials, Dorn's readability model, *Atoms of Confusion*, and ICPC type-annotation gaze studies) alongside official grammars, RFCs/PEPs/SEPs, and production recursive-descent parser implementations across **Python** (`CPython` `python.gram`, `PEP 3102`, `PEP 570`, `PEP 572`, `PEP 736` rejected/debated keyword shorthands), **Rust** (`rustc_parse`, `RFC 1682` field init shorthand, `RFC 3289` / named-arg proposals, `[T; N]` / `[val; N]`), **Swift** (`swift-syntax`, `SE-0341`), **Kotlin**, **Scala 3**, **C# 12/13**, **Ruby 3.1+** (`foo(x:)` punning), **OCaml** (`~loc` labeled punning), **Gleam**, **TypeScript** (`{ x }` object punning), **Zig** (`zig/src/Parse.zig` `[N]T` & `[_]T`), **Odin** (`Odin/src/parser.cpp` `[N]T` & `arg = val`), **Go** (`[N]T`), **Mojo**, and **Hylo**.
>
> **First-Principles Novelty Mandate (CRITICAL):** Popularity or mainstream familiarity must **never** bias the winner. Evaluate **novel, first-principles CoreX syntax candidates** on equal footing with established language designs across both research axes (`ADR-34A` and `ADR-34B`). If a novel or newly synthesized syntax achieves demonstrably superior punctuation role clarity, horizontal compactness, `LL(1)`/`LL(2)` non-backtracking determinism (`>= 2.0 GB/s`), and IDE ergonomics with zero collisions, the novel design **must** win; conversely, if an existing or current CoreX syntax objectively wins across all engineering and human-factors criteria, prove why rigorously.
>
> **Attached Baseline Files (`PLAN.md`, `AGENTS.md`, `DR-{22,24,26,29,31–33}.md`, `STD-08.md`):**
> - **Repository:** [corex-lang/corex](https://github.com/corex-lang/corex) (`123 / 128` `TokenKind`s with `5` spare bits `123..127` in `16 B` `TokenSet128`; `64 / 64` `RuleMask64` warning slots; 14 Pratt precedence tiers `2..28`; pre-`v0.0.1` zero-legacy rule in `AGENTS.md` §2 requiring `0` new `UR-*` upgrade rules and direct corpus updates before `Phase 12`).

## Context & Problem Statement
Before launching `Phase 12` (rewriting the `~300K`-LOC self-hosted `compiler/**/*.cx` toolchain in CoreX), two remaining surface-grammar questions must be resolved from first principles so every punctuation mark in CoreX v1.0 has a crystal-clear, non-overlapping cognitive role:

1. **Axis A (`ADR-34A`) – Role Separation of `:` vs. `=` Across Keyword Call Arguments, `@attribute` Arguments, Struct Literals & Call-Site Same-Name Punning:**
   - Following `DR-29` (which retired `->` and unified all return-type annotations onto `:`, e.g., `fn assert(cond: bool, msg: FmtArgs = "", /, *, loc: SourceLoc = @caller_location()): unit`), `:` is now CoreX's universal **type-annotation / trait-bound** operator (`x: T`, `fn(): T`, `[T: Bound]`).
   - Meanwhile, parameter and field **default values** in declarations already use `=` (`loc: SourceLoc = @caller_location()`), variable bindings use `=` / `:=` (`let x = 1;`, `(x := expr)`), and associated-type constraints use `=` (`[I: Iterator[Item = T]]`). Crucially, plain `=` (`TokenKind.eq`) is **not** an expression operator in CoreX (assignment `a = b;` is strictly a statement, walrus expression binding is `:=`, and equality is `==`).
   - Yet call-site keyword arguments (`panic(message, loc: loc)`), `@attribute` arguments (`@std_cap_boundary(clears: [may_panic])`, `@opt(short: 'o')`), and struct literals (`Point { x: 1, y: 2 }`) still use `:` from `DR-21`.
   - Furthermore, while struct literals and patterns support `{ x, y }` same-name field punning (`Point { x, y }`), call sites have **no same-name keyword punning** because bare `panic(message, loc)` is a positional argument – forcing repetitive `panic(message, loc: loc)` / `panic(message, loc=loc)` boilerplate whenever forwarding `loc`, `alloc`, `timeout`, or `flags` by name.

2. **Axis B (`ADR-34B`) – First-Principles Audit of Fixed-Size Array Type & Repeat-Initializer Syntax (`[T; N]` & `[val; N]` vs. Alternatives):**
   - `const H384_INIT: [u64; 8] = […];` and `let buf = [0_u8; 64];` were carried over verbatim from Rust in `DR-03` and were **never** subjected to a dedicated first-principles comparative syntax study in `DR-21`–`DR-33`.
   - After `DR-22` retired `;` from all `struct`, `enum`, `union`, and `bit_field` member lists in favor of `,`, fixed-size arrays (`[T; N]`) and array repeat initializers (`[val; N]`) are the **sole remaining non-statement use of `;` inside delimiters** in the entire CoreX grammar.

## Research Objectives
1. **`ADR-34A` – Exhaustive Punctuation Role Matrix (`:` vs. `=`) & Call-Site Keyword Punning:**
   - Compare keeping `:` vs. adopting `=` (compact `k=v` vs. spaced `k = v` in `corex fmt`) across all three named key-value surfaces:
     (i) **Call-site keyword arguments** (`panic(message, loc=loc)` vs. `panic(message, loc: loc)`),
     (ii) **`@attribute` & `@attribute_schema` arguments** (`@std_cap_boundary(clears=[may_panic])` / `@opt("-o", env="OUT")` vs. `clears: […]`), and
     (iii) **Struct / union variant literals & destructuring patterns** (`Point { x: 1, y: 2 }` vs. `Point { x = 1, y = 2 }` – testing whether keeping `:` on data literals while using `=` on call/attribute parameter binding improves or degrades visual distinction, `with` struct-literal lookahead `DR-32`, and JSON/TS ergonomics).
   - Evaluate **established and novel call-site same-name keyword punning designs** (alongside the null hypothesis of **no call-site punning** if every shorthand harms readability or refactor safety):
     - Postfix `=` (`panic(message, loc=)` – explicitly verify zero lexical/syntactic collision with `DR-24` `f"{expr=}"` self-documenting f-string interpolation when calls appear inside holes, e.g., `f"{compute(loc=)}"` and `f"{compute(loc=)=}"`!),
     - Prefix `=` (`panic(message, =loc)`),
     - Postfix `:` (`panic(message, loc:)`, Ruby 3.1+ precedent),
     - Prefix `:` or sigil (`panic(message, :loc)`, `~loc`),
     - Novel CoreX designs (e.g., trailing keyword pack or delimiter forms),
     - Analyze `LL(1)`/`LL(2)` parser lookahead, `corex fmt` / `W0xxx` canonicalization (should `loc=loc` auto-fold or stay author-controlled?), `corex lsp` hover/inlay-hints, and **`F2` rename soundness** (renaming local `loc` vs. renaming `fn` parameter `loc` must automatically expand `loc=` → `loc=new_local` or `new_param=loc` without breaking semantics!).
2. **`ADR-34B` – Exhaustive Fixed-Size Array Type & Value Repeat-Initializer Evaluation:**
   - Benchmark `[T; N]` / `[val; N]` against **all established and novel first-principles alternatives** across 1D arrays, 2D/3D nested matrices (`mat[row][col]` indexing order vs. type declaration order!), `@soa` fixed arrays, inferred-length arrays (`[T; _]` / `[_]T`), slice symmetry (`&[T]`, `&mut [T]`), and value/pattern repeat forms:
     - **Baseline:** `[T; N]` & `[val; N]` (Rust),
     - **Prefix Dimension:** `[N]T` & `[N][M]T` (Zig / Go / Odin – analyze compatibility with CoreX `&[T]` slices vs. `&[]T`, `@soa [N]T`, and value repeat syntax),
     - **In-Bracket Separators & Juxtaposition:** `[T, N]`, `[T * N]` / `[N * T]`, `[T x N]`, `[T: N]`, whitespace-juxtaposed **`[T N]`** (e.g., `[u64 8]`, testing arbitrary complex element types like `[&mut Entry[u32] MAX_CAP]` and `[fn(u32): bool 4]`), postfix `T[N]` (testing collision with `[T]` generics `Vec[N]` and `DR-31` `bit_field` `u8[7]` bit-width types!), and nominal/hybrid or novel CoreX forms ( plus paired repeat-initializer expressions so `[a, b]` 2-element literals never collide with repeat syntax!).
   - Prove `LL(k)` lookahead bounds, zero backtracking (`>= 2.0 GB/s`), `TokenKind` delta (`<= 128`, targeting `0` new tokens), and `RuleMask64` (`<= 64` rules) compliance.

## Required Deliverables
1. **Scored Comparative Evaluation Matrices & Formal ADRs (`ADR-34A` & `ADR-34B`)** ranking all existing and novel designs with concrete multi-line `.cx` before/after code showcases (`core/`, `stdlib/cx/cli.cx`, `stdlib/cx/crypto.cx`, `compiler/`).
2. **Complete Formal EBNF Grammar Diff, `LL(1)`/`LL(2)` Disjointness Proofs & Corner-Case Torture Matrix** (covering `f"{foo(x=)=}"`, nested callable/pointer/generic element types in fixed arrays, `bit_field` `u8[7]`, `@soa`, `with` blocks, and `F2` rename expansion/contraction).
3. **Exact Pre-`Phase 12` Stage-0 Implementation, `corex fmt`, `corex lsp`, `docs/llm_guide.md` (`<= 4,096 B` raw DEFLATE) & `vscode-ext-corex` TextMate Synchronization Blueprint** (adhering strictly to `AGENTS.md` §2's `0`-`UR-*` pre-`v0.0.1` direct-update rule).

## Output Formatting Requirement (CRITICAL)
Output your entire completed specification report wrapped inside **one single outer 4-backtick ````markdown … ```` code block** (using standard 3-backtick ``` fences for any inner code blocks or diagrams, monochrome Unicode glyphs `╭`, `│`, `╰`, `├`, `─`, `▸`, `•`, `✓`, `✗`, `⚠` with zero colored emojis, Unicode ellipsis `…` in prose, and en dashes ` – ` instead of em dashes) so the entire report can be copied and pasted directly into `docs/research/DR-34.md`.
`````
