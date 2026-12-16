# Master Engineering Roadmap: CoreX (`0.0` → `0.0.1` Self-Hosted → `0.x` → `1.0` Stable)

> *Build reliable software effortlessly at systems-level speed.*

This document is the canonical engineering roadmap and architectural Single Source of Truth (SSOT) for taking **CoreX** (`corex-lang/corex`, `.cx`) from Phase 0 to its 100% self-hosted rewrite (`Phase 12.1a`–`12.7b`), through the exhaustive pre-release per-file and end-to-end audit gate (`Phase 12.8`) for **`v0.0.1`**, **post-`v0.0.1` (`0.x`)** capabilities (`Phase 13+`), and ultimately to a battle-tested **`v1.0.0`** first stable release.

---

## 1. Architectural Overview & Research Decision Gates (`RDG`)

To guarantee that no compiler or standard library subsystem prematurely hardcodes algorithms or syntax choices that belong to `Deep research`, the repository is architected around strict **representation boundaries**, **32 Compiler Research Decision Gates (`RDG-01`–`RDG-32`)**, and **8 Standard Library Research Specifications (`STD-01`–`STD-08`)**. Compiler gates map 1-to-1 to [docs/research/PROMPTS.md](docs/research/PROMPTS.md) (`docs/research/DR-XX.md`), while standard library modules map to [docs/research/stdlib/PROMPTS.md](docs/research/stdlib/PROMPTS.md) (`docs/research/stdlib/STD-XX.md`).

```mermaid
flowchart TD
    SRC[".cx Source Files & Lockfile"] --> LEX["Lexer & SourceMap (UTF-8, Span Arena)"]
    LEX -->|"TokenBuffer (SoA)"| CST["Fault-Tolerant Incremental Parser (Lossless CST)"]
    CST -->|"RDG-03 / RDG-21..24 / RDG-26 / RDG-29..32: Syntax & Ergonomics\nRDG-12: Incremental CST"| AST["Typed AST Lowering & Comptime Expander"]
    AST -->|"RDG-02: Paradigm\nRDG-04: Type System\nRDG-05: Comptime"| HIR["High-Level IR (HIR) & Name/Trait Resolution"]
    HIR -->|"RDG-07: Error Model\nRDG-08: Concurrency"| MIR["Mid-Level SSA IR (MIR) & CFG"]
    MIR -->|"RDG-06: Ownership, Auto-Cleanup & SAST Verifier\nRDG-13: IR Optimization Pipeline"| BACKEND{"Dual-Mode Backend Router\n(RDG-09)"}
    BACKEND -->|"corex run / build --dev"| DEV["Instant Dev Backend (Sub-Second Codegen/JIT)"]
    BACKEND -->|"corex build --release"| PROD["Optimizing Production AOT Backend"]
    DEV --> LINK["Cross-Target Linker & ABI Emitter (RDG-10)"]
    PROD --> LINK
    LINK --> OUT["Native Static/Dynamic Binary (Linux, macOS, Windows) or .wasm"]
    CST --> TOOLING["Unified Tooling Engine: corex fmt, corex check (RDG-25), corex doc (RDG-27 / RDG-28), corex upgrade (RDG-14), corex lsp (RDG-12)"]
```

| Gate ID      | Research Specification Report                      | Blocking Phase           | Modular Boundary / Interface Governed                                                                             |
| ------------ | -------------------------------------------------- | ------------------------ | ----------------------------------------------------------------------------------------------------------------- |
| **`RDG-01`** | [`docs/research/DR-01.md`](docs/research/DR-01.md) | Phase 0 / 12.1–12.7      | Bootstrap implementation language, build scripts, arena allocator primitives, self-hosting seed strategy          |
| **`RDG-02`** | [`docs/research/DR-02.md`](docs/research/DR-02.md) | Phase 2                  | Programming paradigm, expression vs. statement semantics, mutability defaults, data composition model             |
| **`RDG-03`** | [`docs/research/DR-03.md`](docs/research/DR-03.md) | Phase 1 / 2              | Ergonomic syntax, `TokenKind` table, block/generic delimiters, grammar production rules, casing rules             |
| **`RDG-04`** | [`docs/research/DR-04.md`](docs/research/DR-04.md) | Phase 4                  | `TypeArena`, bidirectional constraint solver, constrained type groups (`Number`), variance rules                  |
| **`RDG-05`** | [`docs/research/DR-05.md`](docs/research/DR-05.md) | Phase 5                  | `MirInterpreter` / `comptime` evaluator, type-level evaluation, compile-time reflection hooks                     |
| **`RDG-06`** | [`docs/research/DR-06.md`](docs/research/DR-06.md) | Phase 6                  | Zero-GC automatic scope cleanup, interprocedural escape/alias inference, manual allocators, `MIR` SAST engine     |
| **`RDG-07`** | [`docs/research/DR-07.md`](docs/research/DR-07.md) | Phase 4 / 6 / 7          | Zero-overhead error union representation, `swiftcc` + `swifterror` ABI lowering, exhaustiveness diagnostics       |
| **`RDG-08`** | [`docs/research/DR-08.md`](docs/research/DR-08.md) | Phase 8 / 11.2 / 13.1    | Structured concurrency, coroutine/task lowering, data-race verification, OS I/O completion reactor                |
| **`RDG-09`** | [`docs/research/DR-09.md`](docs/research/DR-09.md) | Phase 7 / 12.6 / 13.0    | `CodegenBackend` trait, `--ofmt=c` & `--release` LLVM AOT (`Phase 7`), self-hosted Tier C `--dev` (`Phase 13.0`)  |
| **`RDG-10`** | [`docs/research/DR-10.md`](docs/research/DR-10.md) | Phase 8 / 12.6 / 13.3    | Cross-compilation target descriptors, standalone static/dynamic linking, C FFI ABI marshaler, `wasm32` emitter    |
| **`RDG-11`** | [`docs/research/DR-11.md`](docs/research/DR-11.md) | Phase 9 / 12.7           | Zero-friction URL/registry imports, content-addressable store (`~/.corex/cache`), `corex.lock` schema             |
| **`RDG-12`** | [`docs/research/DR-12.md`](docs/research/DR-12.md) | Phase 2 / 3 / 10 / 10.5  | Fault-tolerant lossless CST, incremental query database (`CompilerDb`), early-cutoff invalidation, `corex lsp`    |
| **`RDG-13`** | [`docs/research/DR-13.md`](docs/research/DR-13.md) | Phase 5                  | Desugared `HIR` nodes, basic-block SSA `MIR` with place projections, SROA/inlining/DCE/monomorphization           |
| **`RDG-14`** | [`docs/research/DR-14.md`](docs/research/DR-14.md) | Phase 3 / 10 / 10.5      | Canonical CST pretty-printer (`corex fmt`), zero-legacy automated spec migration engine (`corex upgrade`)         |
| **`RDG-15`** | [`docs/research/DR-15.md`](docs/research/DR-15.md) + [`STD-01`–`08`](docs/research/stdlib/PROMPTS.md) | Phase 11.1–11.4 / 13 | 5-Tier `cx.*` DAG (`DR-15`), pre-self-host `STD-01`–`04` & `08` (`11.1`–`11.4`), and `STD-05`–`07` (`13.1`–`13.4`) |
| **`RDG-16`** | [`docs/research/DR-16.md`](docs/research/DR-16.md) | Phase 9 (Seam) / 13.2    | Dependency-conflict solution synthesis, security-aware ranking, and lossless `corex.toml` interactive/LSP fix     |
| **`RDG-17`** | [`docs/research/DR-17.md`](docs/research/DR-17.md) | Phase 6 / 9 / 10         | Zero-annotation `MIR` call-graph capability inference, supply-chain sandboxing, and `@no_alloc` / `@no_panic`     |
| **`RDG-18`** | [`docs/research/DR-18.md`](docs/research/DR-18.md) | Phase 7 / 8 / 11.3       | Deterministic `Context` simulation testing (`corex test --sim`) and native coverage fuzzing (`corex test --fuzz`) |
| **`RDG-19`** | [`docs/research/DR-19.md`](docs/research/DR-19.md) | Phase 7 (Seam) / 13      | Stateful live hot-code reloading (`corex run --watch`), `@must_vectorize` SIMD contracts, and VOPR cluster sim    |
| **`RDG-20`** | [`docs/research/DR-20.md`](docs/research/DR-20.md) | Phases 6–13              | Holistic superpower catalog (`D-01`–`D-11`), soundness/ABI fixes (`Prune-01`–`07`), and `195-LOC` seam map        |
| **`RDG-21`** | [`docs/research/DR-21.md`](docs/research/DR-21.md) | Phase 7.5 / Phases 8–13  | `cx.*` standard namespace, unified `.` path separator (retiring `::`), and `SE-01`–`SE-08` surface elevations     |
| **`RDG-22`** | [`docs/research/DR-22.md`](docs/research/DR-22.md) | Phase 7.6 / Phases 8–13  | Canonical CoreX v1.0 surface lock (`ADR-22A`–`22F`), `120`-token table, and `SE-09`–`SE-23` zero-cost advantages  |
| **`RDG-23`** | [`docs/research/DR-23.md`](docs/research/DR-23.md) | Phase 10.6 / Phases 11–13 | Final pre-stdlib docstrings (`///`/`//!`), separate `impl`, `else if`, scalar casing, `_ =` discard & `:` lock    |
| **`RDG-24`** | [`docs/research/DR-24.md`](docs/research/DR-24.md) | Phase 11.1b / Phases 11–13 | `/#` & `/\|` docstrings, `\t` ban, `"<newline> … "` multiline & `f"…"`/`f#"…"#`, `@repr`/`@link`, `if cond => a else b` |
| **`RDG-25`** | [`docs/research/DR-25.md`](docs/research/DR-25.md) | Phase 11.1c / Phases 11–13 | Built-in 44-rule warning-only linter (`RuleMask64`), `disable`-only `[lint]`/`[fmt]`/`[lsp]` config & `@expect`/`@allow` |
| **`RDG-26`** | [`docs/research/DR-26.md`](docs/research/DR-26.md) | Phase 11.4a–b / Ph. 12–13 | Final CoreX v1.0 surface grammar (`=>`, `impl A \| B`, `+%=`), `@Type` reflection & MVS/SAST ergonomics lock |
| **`RDG-27`** | [`docs/research/DR-27.md`](docs/research/DR-27.md) | Phase 11.4c / Phases 12–13 | Structured type-free `/\|` parameter, return & `T!E` docstring micro-grammar, hover UX, `fmt` & `W0xxx` lints |
| **`RDG-28`** | [`docs/research/DR-28.md`](docs/research/DR-28.md) | Phase 11.4d / Phases 12–13 | AI-agent-native CLI, token-minimal JSON/NDJSON diagnostics, `< 5 ms` `corex doc` & embedded `--llm-guide` |
| **`RDG-29`** | [`docs/research/DR-29.md`](docs/research/DR-29.md) | Phase 11.4a / Phases 12–13 | Universal `:` return-type syntax (retiring `->`) & co-designed callable, closure, and `/\| =>` docstring grammar |
| **`RDG-30`** | [`docs/research/DR-30.md`](docs/research/DR-30.md) | Phase 11.4a / Phases 12–13 | Bijective `1 File = 1 Module` VFS discovery (retiring `mod`), `/`+`.` `use` imports, `./`/`../` & `internal/` jailing |
| **`RDG-31`** | [`docs/research/DR-31.md`](docs/research/DR-31.md) | Phase 11.4a–b / Ph. 12–13 | Modal casts (`as`/`as%`/`as\|`/`as?`), `&`/`\|` bounds, `@soa`, `bit_field` `Int[W]`, tuple newtypes & `&`/`&mut` `subscript` |
| **`RDG-32`** | [`docs/research/DR-32.md`](docs/research/DR-32.md) | Phase 11.4a / Phases 12–13 | Symmetric `^label` jumps, `x := Pat` sub-bindings, `Pat where c =>` guards, `[..&mid]` & `\|>`/`let…else` pruning |

---

## 2. Canonical Compiler Data Structures & Pipeline Interfaces

Regardless of the specific surface grammar (`RDG-03`) or backend (`RDG-09`) selected by research, the compiler's internal data structures are fixed around cache-friendly, arena-allocated Structure-of-Arrays (SoA) tables indexed by strongly typed 32-bit handles:

1.  **Compact Handle Primitives (`u32` Non-Exhaustive Enums with `0xFFFFFFFF` `none` Sentinel):**
    -   `FileId(u32)` – Indexes into `VfsSourceMap.files` (`DR-11` §2.4).
    -   `Span { file_id: FileId, start_byte: u32, end_byte: u32 }` – 12-byte (`extern struct`) exact byte range within `file_id`; line/column coordinates (`{ line: u32, col_utf8: u32, col_utf16: u32 }`) are resolved lazily via binary search over `LineIndex` (`line_starts: []const u32`) only when rendering diagnostics or LSP responses (`DR-01` §4.1, `DR-11` §2.4, `DR-12` §1.4 & §4.2).
    -   `SymbolId(u32)` (aliased as `StringId` in `DR-01`/`DR-04`/`DR-11`/`DR-12`) – Interned UTF-8 identifier/string handle via a shard-locked `StringInterner` backed by a contiguous `BumpArena` byte slab and an open-addressed hash table keyed by `Wyhash(0)` 64-bit hashes.
    -   `TokenId(u32)` (aliased as `TokenIndex` in `DR-01`/`DR-12`/`DR-14`), `CstNodeId(u32)` (aliased as `CstNodeIndex` in `DR-12`/`DR-14`), `AstNodeId(u32)` (aliased as `NodeIndex` in `DR-01`/`DR-04`/`DR-12`/`DR-13`), `HirId(u32)` (aliased as `HirIndex` in `DR-13`), `MirBlockId(u32)`, `MirValueId(u32)`, `TypeId(u32)`, `ScopeId(u32)`, `RegionId(u32)`, `DiagId(u32)`.
2.  **`SourceMap` & Virtual File System (`VfsSourceMap`):**
    -   Maps `FileId` to contiguous UTF-8 byte buffers (supporting memory-mapped disk files for CLI builds and in-memory overlay buffers for `corex lsp` and `corex fmt`).
    -   Precomputes `LineIndex` (`line_starts: Vec<u32>`) using SIMD newline scanning (`\n`, handling both `LF` and `CRLF`) during file load.
3.  **`TokenBuffer` (SoA Layout):**
    -   Stores parallel contiguous arrays: `kinds: Vec<TokenKind>`, `byte_offsets: Vec<u32>`, `byte_lengths: Vec<u16>`, `flags: Vec<TokenFlags>` (indicating preceding trivia/newline presence and lexical recovery status for the formatter and parser).
    -   Guarantees `O(1)` random token access and fits 64K tokens in `< 512 KB` of L2 cache.
4.  **`LosslessCstArena` & `AstArena`:**
    -   **Lossless Concrete Syntax Tree (CST):** Preserves 100% of source bytes – including comments, whitespace trivia, and malformed error recovery tokens – so `corex fmt`, `corex upgrade`, and `corex lsp` can round-trip any `.cx` file without losing a single byte.
    -   **Typed Abstract Syntax Tree (AST):** Compact, trivia-stripped view lowered from CST nodes into flat arena arrays for fast semantic analysis.
    -   Every syntax construct includes dedicated hole/error variants (`invalid_parse_subtree`, `item_hole`, `stmt_hole`, `expr_hole`, `type_hole`, `pattern_hole`) so syntax errors in one statement never abort type checking or LSP completion in adjacent functions.
5.  **`DiagnosticSink`, Canonical Code Prefix Registry & Monochrome Terminal Renderer:**
    -   Every diagnostic (`Diagnostic`) carries:
        -   `code: DiagnosticCode` – Strongly typed code governed by a non-overlapping prefix registry across all compiler subsystems:
            *   `E00xx` / `W00xx`: CLI, Workspace, Manifest (`corex.toml`), Lockfile (`corex.lock`), Lint Config, `corex doc`, and VFS I/O (`DR-11`, `DR-16` `E0010`–`E0012`, `DR-25` `E0017`–`E0020`/`W0002`–`W0004`, `DR-28` `E0021`–`E0022`, `DR-30` `E0023`–`E0025`).
            *   `E01xx` / `W01xx`: Lexical Scanning, UTF-8 Validation, and Literal Diagnostics (`DR-03`, `DR-12`, `DR-21` `E0112`, `DR-22` `E0113`–`E0117`, `DR-23` `E0118`, `DR-24` `E0114`–`E0118`/`W0119`–`W0120`, `DR-25` `W0102`–`W0104`/`W0121`–`W0123`).
            *   `E02xx` / `W02xx`: Syntax Parsing, Delimiter Recovery, Lexical Casing, Docstring Syntax, and Style Linter Diagnostics (`DR-03`, `DR-12`, `DR-14`, `DR-21` `E0214`–`E0218`, `DR-22` `E0219`–`E0228`, `DR-23` `E0229`–`E0236`, `DR-24` `E0237`–`E0239`/`W0202`, `DR-25` `E0240`/`W0201`–`W0210`, `DR-26` `E0241`–`E0243`/`W0211`–`W0212`, `DR-27` `W0213`–`W0215`, `DR-29` `E0244`–`E0246`, `DR-30` `E0250`–`E0254`/`W0216`–`W0217`, `DR-31` `E0255`–`E0259`/`W0218`, `DR-32` `E0260`–`E0264`/`W0220`–`W0221`).
            *   `E03xx` / `W03xx`: MIR SAST Memory, Exclusivity, Region Escape, Bounds, Concurrency, FFI, Capabilities, Contracts, and `--sim` Determinism Diagnostics (`DR-06` `E0301`–`E0307`/`W0308`/`E0313`/`W0314`, `DR-08` `E0309`, `DR-10` `E0308`/`E0310`–`E0312`, `DR-20`/`DR-17` `E0315`–`W0330`, `DR-18` `E0331`/`W0332`, `DR-24` `W0333`, `DR-25` `W0334`–`W0335`, `DR-26` `W0336`).
            *   `E04xx` / `W04xx`: Type System, Bidirectional Inference, Trait Conformance, Generic Constraint, Error Exhaustiveness, Docstring Binding, and Typed Hygiene Diagnostics (`DR-04` §3.1 `E0400`–`E0415`, `DR-07`, `DR-21` `E0416`–`E0419`, `DR-22` `E0420`–`E0437`, `DR-08` `E0438`, `DR-23` `E0439`, `DR-24` `E0440`–`E0441`, `DR-25` `W0401`–`W0414`, `DR-26` `E0442`–`E0450`, `DR-27` `W0415`–`W0421`, `DR-31` `E0451`–`E0455`/`W0422`, `DR-32` `E0456`–`E0459`).
            *   `E05xx` / `W05xx`: `comptime` Virtual Machine (`MirVm`), Step-Limit/Fuel, Reflection, MIR Lowering, Inlining, and `@must_vectorize` Loop Contract Diagnostics (`DR-05`, `DR-13`, `DR-19` `E0520`–`E0522`, `DR-25` `W0501`, `DR-26` `E0523`).
        -   `severity: Severity` (`Error`, `Warning`, `Note`, `Help`),
        -   `primary_span: Span`,
        -   `secondary_labels: []const LabeledSpan` (arena-allocated slice of secondary spans with explanatory messages),
        -   `suggestions: []const SuggestedFix` (machine-applicable `TextEdit` byte replacements with `FixApplicability` per `DR-14` §2.5 for `corex fix`, `corex upgrade`, and LSP quick-fixes).
    -   `DiagnosticSink` enforces an explicit upper bound on emitted errors (`max_errors: u32 = 100`) per `AGENTS.md` Section 2 before halting emission with a summary note.
    -   Renders exclusively through the centralized terminal renderer (`.agents/skills/docs/SKILL.md` §4 and `DR-15.md` §2.1.2) using ANSI escape sequences and monochrome Unicode box-drawing characters (`╭`, `│`, `╰`, `├`, `─`, `▸`, `•`, `✓`, `✗`, `⚠`), respecting `NO_COLOR`, `--color=always|auto|never`, and terminal width detection.
6.  **Canonical Cross-Report Specification Invariants (`DR-01`–`DR-32`, `STD-01`–`STD-04`, `STD-08`):**
    -   **Unified Binary Name:** The compiler and toolchain binary is always **`corex`** (`build/stage0/corex`, `build/stage1/corex`, `build/stage2/corex`, `build/stage3/corex`).
    -   **Error Handling Model & ABI (`DR-03`, `DR-07`, `DR-20` `Fix-07` / `Prune-03`–`04`, `DR-21` `SE-03`, `DR-22` `ADR-22C`):** CoreX uses payload-first algebraic **`T!E`** (`Result[T, E]`) and **`T?`** (`Option[T]`) with postfix **`expr?`** propagation, infix **`expr catch |err| { … }`** (for `T!E`), infix **`expr orelse fallback`** (for `T?`, retiring `Option.unwrap` and `Option.unwrap_or`), `@derive(From)` nominal error upcasting (`SE-10`), and lexical **`defer` / `errdefer`**. On unmodified LLVM 20–23 (`corex_llvm.cpp`), `cx_result_cc` lowers onto `swiftcc` + `swifterror` (`R12` on `x86_64`, `X21` on `AArch64`, `X19` on `Arm64EC`, plus 4 payload GPRs) with zero C++ LSDA personality bloat and mandatory minimal `.pdata`/`.xdata` frame unwind descriptors on Windows.
    -   **Parameter Modes & Surface Borrowing (`DR-02`, `DR-03`, `DR-06`, `DR-15`, `DR-20` `Fix-06B`, `DR-22` `ADR-22B`):** Surface `.cx` syntax uses **`[var] x: T`** (`Copy` by-value, `var` mutates callee copy only), **`x: &T`** (shared immutable borrow), **`x: &mut T`** (exclusive mutable borrow), **`[var] x: own T`** (consuming move transfer requiring active call-site `own` on named `~Copy` values), and **`x: &out T`** (uninitialized out-parameter, retiring `ref`, `inout`, `sink`, `set`, and `let mut`), lowering 1-to-1 into `HIR`/`MIR` parameter modes **`let`**, **`inout`**, **`sink`**, and **`set`**, with post-`yield` `subscript` writebacks lowered onto all normal and `?` exit edges (`DR-20` `Fix-06B`, `DR-22` `SE-21`).
    -   **Square-Bracket Generics (`DR-03`, `DR-22` `SE-09`–`SE-10`, `DR-31` `ADR-31B`):** Generic parameters and arguments always use square brackets **`[T]`** (`Vec[T]`, `SlotMap[K, V]`, symmetric `&`/`|` bounds `[K: Equatable & Hash]`, `[Data: str | &[u8]]`, bracket-local associated constraints `[I: Iterator[Item = T]]` & `[Self: Clone]`, and type/const defaults `[H: Hasher = WyHasher]`).
    -   **Unified `TokenKind` Table (`DR-03`, `DR-04`, `DR-05`, `DR-07`, `DR-12`, `DR-21`, `DR-22`, `DR-24`, `DR-26`, `DR-29`–`DR-32`):** **`123` contiguous `enum(u8)` tokens (`0..122` from `Phase 11.4a` onward**, expanding from `120` in `Phase 11.1` and `121` in `Phase 11.1b` via `TokenKind.fmt_string_lit` plus `6` atomic overflow compound assignments `+%=`, `-%=`, `*%=`, `+|=`, `-|=`, `*|=`, while retiring `TokenKind.arrow` `->` per `DR-29`, `TokenKind.kw_mod` `mod` per `DR-30`, `TokenKind.hash_soa` `#soa` → `@soa` per `DR-31`, and `TokenKind.pipe_gt` `|>` per `DR-32` so **`5` spare bits `123..127`** remain inside `16 B` register-pair `TokenSet128`), comprising **`49` hard keywords** (`0..48`, including `kw_where` retained exclusively for `DR-32` `Pat where CondExpr =>` match arm guards, with `dyn`/`soa`/`pkg`/`super`/`out`/`raw`/`test`/`bench` parsed as contextual `.ident` modifiers), `.prim_type` (`20` primitives including `opaque` → `69` `KEYWORD_OR_PRIM_MAP` entries), `.byte_lit` (`b'x'`), `.byte_string_lit` (`b"…"`), `.fmt_string_lit` (`f"…"` / `f#"…"#`), `.dotdotdot` (`...`), `:=` (`colon_eq`), `$` (`dollar`), wrapping `+%`/`-%`/`*%` + `+%=`/`-%=`/`*%=`, saturating `+|`/`-|`/`*|` + `+|=`/`-|=`/`*|=`, and `~` (with `::`, `ref`, `&&`, `->`, `mod`, `#soa`, `distinct`, `any`, and `|>` retired per `DR-21`, `DR-22`, and `DR-29`–`DR-32`).
    -   **`DR-20` Pre-`v0.0.1` Soundness & Scope Amendments (`Prune-01`–`07`, `Reject-01`):** Whenever an earlier `DR-01`–`DR-19` baseline conflicts with [`docs/research/DR-20.md`](docs/research/DR-20.md) (`Bucket A`, `Bucket B`, `Bucket C`, and the `195-LOC` Seam Reservation Checklist), **`DR-20.md` takes precedence** – specifically demand-sliced Pentagon `Sub` (`MAX_SUB_VARS = 256`), `UnlinkAndReplace` Mach-O emission on macOS, target-ABI byte-array C bitfields, zero `libclang` C++ embedding, and building Tier C native codegen, `DR-16` MaxSAT, `HTTP/2` + `TLS 1.3`, `cx.tui`, and `cx.ui` **1x in `.cx`** across `Phase 13.0`–`13.4` after `v0.0.1` self-hosting.
    -   **`DR-21` Surface Syntax, `cx.*` Namespace & Ergonomic Elevation Precedence (`ADR-21A`–`21C`, `SE-01`–`SE-08`):** Whenever any `DR-01`–`DR-20` snippet or table references `std::`, `::`, `if let` / `while let`, `Option.unwrap` / `Option.unwrap_or`, or `mem.with_arena`, [`docs/research/DR-21.md`](docs/research/DR-21.md) **takes precedence**: public standard modules live under **`cx.*`** (with Stage-1 `core` gated behind `--internal-core`), **`.`** is the sole unified path/member separator (retiring `::` with `E0112`), and CoreX adopts `SE-01` flow-sensitive `is` / `is not` + `and` chains (retiring `if let`/`while let`), `SE-02` parenthesized `(x := expr)` condition bindings, `SE-03` `orelse`, `SE-04` `$` slice length indexing, `SE-05` `for item, i in …`, `SE-06` `T?` labeled value-break loops, `SE-07` `= expr;` functions + named/default call arguments, and `SE-08` lexical `with context.<slot> = expr { … }` blocks.
    -   **`DR-22` Definitive Surface Canonicalization & `SE-09`–`SE-23` Precedence (`ADR-22A`–`22F`, `SE-09`–`SE-23`):** Whenever any `DR-01`–`DR-21` snippet or table uses `&&` / infix `||` / prefix `!x`, `let mut` / `ref` / `inout` / `sink` / `set` / `mut x: T`, user-facing `Result[T, E]` / `Option[T]`, `@attr(k = v)`, `;` struct fields, bare slice `.len` / `.ptr`, `Numeric`, `@noalloc`, `*const T`, `c_void` 0-byte structs, prefix `*ptr`, or `@test fn`, [`docs/research/DR-22.md`](docs/research/DR-22.md) **takes precedence**: locking `and`/`or`/`not` + `~x` (`ADR-22A`), `let`/`var` + `&T`/`&mut T`/`own T`/`&out T` (`ADR-22B`), `T!E` + `T?` (`ADR-22C`), `@attr(k: v)` + `bit_field Name: uN` + `enum Name: Int` + `.len()` + `Number` + `@no_alloc` (`ADR-22D`), `pub(super)` / `pub(pkg)` (`ADR-22E`), `*T` / `*mut T` / `*opaque` + `&raw [mut]` + postfix `ptr.*` (`ADR-22F`), and `SE-09`–`SE-23` (inline `[Data: str | &[u8]]` bounds, generic defaults + `@derive(From)`, `/` & `*` parameter zones, `{x=}` + format specs + zero-alloc `FmtArgs`, `"""…"""` + `b'x'`/`b"…"` + `_u64`, mandatory struct init + `..[own] base`, `(a, b) = (b, a);` parallel swap, prose `test`/`bench` + fuzz params, `@caller_location()`, typed `@cfg(expr)`, 3-tier closures, `cx.async.task_group`, `subscript`/`yield`, `@constructor` + `@builder` UI blocks, and labeled `match` `continue :fsm`).
    -   **`DR-23` Final Pre-Stdlib Surface Audit Precedence (`ADR-23A`–`23F`):** Whenever any `DR-01`–`DR-22` or `STD-01`–`STD-07` snippet uses `/** … */` / `/*! … */` block doc comments, mid-file `//!`, `pub impl`, inline methods inside `struct`/`enum`/`bit_field`/`union`, `elif`, `PascalCase` scalar primitives (`U32`/`UInt32`/`Bool`), or non-binding `let _ = expr;` / `var _ = expr;` discards, [`docs/research/DR-23.md`](docs/research/DR-23.md) **takes precedence**: locking strict line-only `///` + top-of-file-only `//!` (`ADR-23A`, `E0118`, `E0229`, `E0230`), separate `impl` blocks without `pub impl` (`ADR-23B`, `E0231`, `E0232`), two-token `else if` (`ADR-23C`, `E0233`), 20 lowercase `PRIM_TYPE` scalars with O(1) `E0403` foreign-scalar hints (`ADR-23D`), bare `_ = expr;` as the sole statement-level discard (`ADR-23E`, `E0234`, `E0235`, `E0439`), and postfix colon `x: T` type annotations (`ADR-23F`, `E0236`) at `0` `TokenKind` delta (`120 / 128`).
    -   **`DR-24` First-Principles Surface Syntax Polish Precedence (`ADR-24A`–`24D`, `Phase 11.1b` onward):** From `Phase 11.1b` onward, [`docs/research/DR-24.md`](docs/research/DR-24.md) **takes precedence** over earlier comment, string, attribute, and inline-conditional forms across `DR-01`–`DR-23` and `STD-01`–`STD-07`: locking **`/#`** (top-of-file module docstrings), **`/|`** (outer item/field/variant docstrings), **`//`** (code comments), **`0` block comments** (`/* … */`, `///`, `//!` retired via `E0118`), and **4-space indentation with hard `\t` tabs banned (`E0116`)** (`ADR-24A`); retiring triple-quoted `"""` (`E0115`) and implicit unprefixed `"…"` interpolation in favor of **100% plain `"…"`** (literal `{`/`}`, `W0120` when coerced to `FmtArgs` with an in-scope `{ident}`), **`f"…"` / `f#"…"#`** interpolated strings (`W0119` auto-fixing 0-hole `f"…"` → `"…"`, `+1` `TokenKind.fmt_string_lit = 60` → `121 / 128`), and **`"<newline> … "`** closing-quote-dedented multiline strings across `"…"`, `f"…"`, `f#"…"#`, `r#"…"#`, and `b"…"` (`ADR-24B`); consolidating layout/symbol attributes onto **`@repr(C | transparent, packed: true | N, align: N | .CacheLine, zero_pad: true)`** and **`@link(name: "…", section: "…")`** (`E0239`, `E0440`, `E0441`), `<= 100`-col horizontal `corex fmt` `@attr` packing, and **`W0333`** redundant private `@inline`/`@no_alloc`/`@no_panic` stripping (`ADR-24C`); and adding **`if cond => a else b`** inline conditional expressions (`E0237`, `E0238`, `ADR-24D`) with a non-oscillating 3-tier `W0202` conditional/`match` hierarchy (`>= 3`-arm single-scrutinee `if` → `match scrut { … }`, `1..4`-condition compact value `if { a } else { b }` → `if cond => a else b`, `>= 5`-condition or multi-line-arm `=>` → braced `if { … }`) and `UR-24-00`–`UR-24-06` corpus migration.
    -   **`DR-25` Built-In 44-Rule Style Linter & 4-Scope Suppression Precedence (`ADR-25A`–`25C`, `Phase 11.1c` onward):** From `Phase 11.1c` onward, [`docs/research/DR-25.md`](docs/research/DR-25.md) **takes precedence** for style, naming, and suppression governance across `corex check` and `corex lsp`: enforcing a strict **`E0xxx` = Error (breaking) / `W0xxx` = Warning (lint, never editor error)** split across `44` built-in rules (`RuleId 0..43` inside `RuleMask64`, **100% enabled by default**, `W0002`–`W0004`, `W0101`–`W0104`, `W0119`–`W0501`, `E0017`–`E0020`), unified `[lint]` (`disable = ["…"]` + `exclude = ["…"]` only – rejecting per-rule `true`/`false` or severity maps via `E0018`), `[fmt]`, and `[lsp]` sections in `corex.toml`, and 4-scope `disable` globs + `// corex check: file-expect(…)`/`file-allow(…)` + AST `@expect(…, reason: "…")` / `@allow(…, reason: "…")` + trailing `// corex check: expect(…)`/`allow(…)` suppressions (`W0002` unfulfilled `@expect`, refusing `E0xxx` safety suppressions).
    -   **`STD-01`–`STD-04` & `STD-08` Unified Standard Library & Compiler Seam Invariants:** Across [`docs/research/stdlib/STD-01.md`](docs/research/stdlib/STD-01.md)–[`STD-04.md`](docs/research/stdlib/STD-04.md) and [`STD-08.md`](docs/research/stdlib/STD-08.md), five cross-module design choices are canonically locked: (1) **`cx.io.Reader` and `cx.io.Writer` are concrete `16 B` (`8 B` on `wasm32`) vtable-erased `Copy` structs** (`&mut Reader`, `&mut Writer`, non-generic `BufReader`/`BufWriter` per `STD-02`, with `Writer.print(FmtArgs)` bridged via `cx.FmtWriter` – never generic `[R: Reader, W: Writer]` traits, preserving zero monomorphization bloat and dyn-safe `Serialize`); (2) **`Equatable` and `Comparable` are the sole canonical equality/ordering names** across Constrained Type Groups, traits, and `@derive(Copy, Equatable, Comparable, Hash, Debug)` (retiring duplicate `Eq` / `Ord` aliases); (3) **raw-pointer stepping inside `unsafe` uses explicit `.add(usize)`, `.sub(usize)`, and `.offset(isize)` methods** (plus `&raw [mut] ptr[idx]`) on `*T` / `*mut T` rather than C-style `ptr + int` arithmetic; (4) **runtime `Context` follows Stage 0's 10-slot (`80 B` / `40 B` `_cx_tls_ctx`) ABI** (`0: allocator`, `1: scratch`, `2: rng_seed`, `3: trace_sink`, `4: temp_allocator`, `5: logger`, `6: diagnostics`, `7: cancel_token`, `8: reactor`, `9: reactor_ctx`) while `FmtSpec` follows `lexer.FmtSpec`'s exact `8 B` packed layout (`sign: u2`, `is_debug_eq` bit 31, `0xFFFF` sentinels); and (5) **terminal color/styling follows `STD-08`'s acyclic `cx.color` (`4 B` `Color`, Oklab/APCA/Redmean) → `cx.ansi` (`16 B` `Copy` `Style` shared with `Phase 13.3` `16 B` `cx.tui.Cell`, `S` + `Styled[T]`, 8-frame `132 B` inline `StyleStack`) → `cx.cli` v2 DAG** at `0` `TokenKind` delta (dispatching `style(value)` via nominal `call` and `s1 | s2` via nominal `.pipe` → `merge`, keeping `corex` diagnostics strictly monochrome per `AGENTS.md` §5 and `argv`-only `wasm32` `< 10 KB`).
    -   **`DR-26`–`DR-32` Final Pre-Self-Hosting Grammar, Universal `:` Return Types, `1 File = 1 Module` VFS, Modal Casts, Symmetric `^label`s, Structured `/|` Docstrings & AI-Agent Toolchain Precedence (`Phase 11.4` onward):** From `Phase 11.4` onward, [`docs/research/DR-26.md`](docs/research/DR-26.md)–[`DR-32.md`](docs/research/DR-32.md) **take precedence** over earlier `DR-01`–`DR-25` and `STD-01`–`STD-04` forms: locking **`123 / 128` `TokenKind`s** (`5` spare bits `123..127`) and **14 Pratt tiers (`2..28`)**; **universal postfix `: ReturnType`** across declarations, callable types (`fn(A): B`, `[own] |A|: B`), and typed closures (`|x: A|: B => expr`, parenthesized outer `(CallableType)?`/`!E`, retiring `->` via `E0244`–`E0246`, `UR-29-00`–`UR-29-02`); **bijective `1 File == 1 Module` discovery** (`src/a/b.cx` ↔ `a/b`, `src/lib.cx` ↔ `pkg`, import-driven `O(1)` `VfsSourceMap` lookup, file-top `@cfg(expr);` Early Cutoff, retiring `mod` via `E0250`, banning `mod.cx`/`index.cx` `E0023`), **dual-axis header-only `use`** (`/` module paths `cx/fs`, `pkg/a`, `./sib`, `../up`, `"url@ver[/sub]"` + `.` symbol projection `use cx/fs as fs.{File};`, retiring `{self}` `E0253`, `*` globs `E0251`, and all-dot module paths `E0254`), and `**/internal/**` jailing (`E0025`, `W0216`–`W0217`, `UR-30-00`–`UR-30-05`); **modal casts** (`x as T` portable lossless widening only `E0451`, `x as% T` bit-trunc/lossy-round, `x as| T` clamp/sat, `x as? T` checked `T?` incl. `Int as? BackedEnum`, `W0218`) + provenance-preserving **`ptr.cast[U]()`/`cast_mut()`/`addr()`/`with_addr()`/`from_addr()`** & **`@bit_cast[T](x)`** (`E0452`), **symmetric `&`/`|` bounds** + inline `[I: Iterator[Item = T]]`/`[Self: Clone]` (retiring decl `where` & `Type is Pat` `E0256`) + `&dyn Trait` (`any` retired `E0454`), **`@soa`** (`#soa` retired `E0257`), auto-width **`bit_field`** `Int[W]` + `_: W = 0` (`E0453`, `W0422`), **`@repr(transparent) struct Id(vis T);`** `.0` newtypes (`distinct`/`~id`/`~T` retired `E0258`), and MVS **`subscript { & => …, &mut => … }`** + **`extern "C" { let a: T; var b: T; }`** (`E0259`, `E0455`, `UR-31-02`); **symmetric `^label`** jumps (`^find for`, `break ^find v`, `^fsm match`, `E0260`, `E0456`), **`[var | & | &mut] x := SinglePat`** (`@` pat retired `E0261`), **`Pat where CondExpr =>`** guards (`if` guard retired `E0262`, `W0221`), **`[h, ..&mid, t]`** + `W0220` (`E0458`), **`let…else` & `|>` retirement** (`E0263`, `E0264`), `catch |[var | &]e|` / read-only `errdefer |e|` / `for Pat in [own] iter` (`E0459`), and braceless `defer SimpleCleanupStmt;` (`UR-32-00`–`UR-32-05`); **`fn sig: T => expr;`** (`E0241`–`E0243`, `W0211`), `@cfg(k != v)`, **`impl [Trait for] T1 | T2`** (`E0442`–`E0443`), **`+%=`..`*|=`**, **`@Type(const MetaTypeId)`** (`E0444`) + **`@variant_{tag,init,field,extract}`** (`E0523`), `@attribute_schema` `T → .Some(val)` (`W0212`), `comptime` `ComptimeStrBuilder` (`E0445`), `.data.rel.ro` vtables, `match &Enum` (`E0446`), split-edge `errdefer` `@linear` CFG (`E0447`, `W0336`), `T?.take`/`replace`, `[.None; N]`, 5-variant `MemoryOrder` (`E0448`), `[T].get*`/`chunk_at[N]`/`&[]`, `[u8].read_{le,be}_u*`/`write_*`, `.null` (`E0449`), `@simd_store_unaligned` (`E0450`), pointee `&T` `==` (`@ptr_eq`), `arr[a..b]` + `b"…"` `==`, explicit `return expr;` in braced `{ … }` non-`unit` `fn`/method bodies (`SW-033`), unified strict left-to-right bounded `:=` scoping across `f"…"`, positive `and` chains, `match` headers, and call/initializer lists (`SW-035`), and `UR-26-00`–`UR-26-03`; **`DR-27` + `DR-29` `ADR-29C`** `/|` docstrings (`: name:`, `=>`, `! Variant:`, `?`, `unsafe:`, `[SymbolPath]`, `DocAst`, `RuleId 47..56` + `W0124` `RuleId 63` → **`64 / 64` total built-in warning lints** in `RuleMask64`); and **`DR-28`** `--format=ndjson`/`json` (`E0022`), `< 5 ms` **`corex doc`** (`E0021`), and raw-DEFLATE **`corex doc --llm-guide`**.

---

## 3. Step-by-Step Engineering Phases (`Phase 0` → `Phase 12` `v0.0.1` Self-Hosted + `Phase 13` Post-`v0.0.1`)

### Phase 0: Bootstrap Foundation, Terminal Renderer & Verification Harness

-   **Prerequisite Gate:** **`RDG-01`** ([`docs/research/DR-01.md`](docs/research/DR-01.md) – Bootstrap Implementation Language & Build System).
-   **Deliverables:**
    1.  Initialize the Stage 0 compiler workspace in the chosen bootstrap systems language with maximum static analysis and `-Werror` enforcement.
    2.  Implement core foundational arenas: `BumpArena`, `StringInterner`, `SourceMap`, `Vfs`, and `Span` line/column lookup.
    3.  Implement the centralized CLI & Diagnostic Rendering Engine (`cli::style`, `cli::box_draw`, `diag::renderer`):
        -   Monochrome Unicode glyph registry (`╭`, `│`, `╰`, `├`, `─`, `▸`, `•`, `✓`, `✗`, `⚠`).
        -   Multi-line and single-line source snippet renderer with Unicode underline carets and inline fix diff previews.
        -   CLI command router (`corex build`, `corex run`, `corex check`, `corex test`, `corex fmt`, `corex upgrade`, `corex lsp`, `corex bench`).
    4.  Implement the automated test runner (`tests/unit`, `tests/snapshots`, `tests/compile_fail`, `tests/run_pass`, `tests/fuzz`) and benchmark harness (`bench/`).
-   **Verification Gate:**
    -   100% unit test coverage on `BumpArena`, `StringInterner`, `SourceMap` (both `LF` and `CRLF` files, multi-byte UTF-8 boundaries), and golden snapshot tests for single-span, multi-span, and cross-file diagnostic rendering.
    -   Drift guard test confirming zero colored emojis exist anywhere in the repository.

### Phase 1: High-Speed Lexer & Token Stream Architecture

-   **Prerequisite Gate:** **`RDG-03`** ([`docs/research/DR-03.md`](docs/research/DR-03.md) – Lexical Token Specification & Literal Formats).
-   **Deliverables:**
    1.  Implement the zero-allocation deterministic lexer scanning UTF-8 byte buffers into `TokenBuffer`.
    2.  Support all identifier classes, numeric literals (integers, floats, explicit bit-width suffixes if specified by `RDG-03`, hex/binary/octal, visual `_` separators), UTF-8 string/character literals, raw strings, string interpolation tokens, comments (line, block, doc comments), and block delimiters.
    3.  Implement lexical error recovery: invalid UTF-8 sequences, unterminated string literals, or invalid numeric suffixes emit a structured diagnostic into `DiagnosticSink` and produce a `TokenKind::Error` token so lexing always completes in a single linear pass.
-   **Verification Gate:**
    -   Golden token snapshot suite covering all valid and malformed lexical constructs.
    -   Fuzzing gate: 10,000,000 random and mutated byte inputs fed into the lexer with zero crashes, zero hangs, and throughput `>= 2 GB/sec` per core.

### Phase 2: Fault-Tolerant Incremental Parser & Lossless CST/AST

-   **Prerequisite Gates:** **`RDG-02`** ([`docs/research/DR-02.md`](docs/research/DR-02.md) – Paradigm), **`RDG-03`** ([`docs/research/DR-03.md`](docs/research/DR-03.md) – Grammar & Delimiters), **`RDG-12`** ([`docs/research/DR-12.md`](docs/research/DR-12.md) – Lossless CST & Incremental Reparsing).
-   **Deliverables:**
    1.  Implement the recursive-descent + Pratt precedence parser producing the `LosslessCstArena` and lowering to `AstArena`.
    2.  Enforce explicit block delimiter synchronization sets (recovery anchors on block delimiters and top-level declaration keywords) so a syntax error inside an expression or block recovers at the next statement or delimiter without cascading false errors.
    3.  Enforce hard recursion depth caps (`MAX_PARSE_DEPTH = 512`) to prevent stack overflow on pathological nested inputs.
    4.  Implement incremental re-parsing: given an edit byte range `(start_byte, old_end_byte, new_end_byte)`, re-lex and re-parse only the invalidated syntax subtree.
-   **Verification Gate:**
    -   Lossless round-trip invariant test: for every `.cx` file in the test and fuzz corpus, concatenating the leaf tokens/trivia of the CST reproduces the exact input byte buffer bit-for-bit.
    -   Incremental equivalence test: random text edits applied incrementally produce the exact same CST as a full scratch parse.

### Phase 3: Early Formatter (`corex fmt`) & Incremental Query Engine Skeleton

-   **Prerequisite Gates:** **`RDG-12`** ([`docs/research/DR-12.md`](docs/research/DR-12.md) – Query Engine), **`RDG-14`** ([`docs/research/DR-14.md`](docs/research/DR-14.md) – Formatter Algorithm).
-   **Deliverables:**
    1.  Implement the demand-driven incremental query database (`CompilerDb`) tracking fine-grained dependencies (`parse_cst(FileId)` → `lower_ast(FileId)` → `resolve_symbols(ModuleId)` → `typecheck_item(DefId)`).
    2.  Implement `corex fmt` on top of the `LosslessCstArena` so every `.cx` test fixture and stdlib file written from Phase 3 onward is formatted canonically from day one.
-   **Verification Gate:**
    -   Idempotency property test: `fmt(fmt(source)) == fmt(source)` across 100,000 generated and mutated CSTs, preserving 100% of comments.

### Phase 4: Name Resolution, Type System, Constrained Type Groups & Error Semantics

-   **Prerequisite Gates:** **`RDG-04`** ([`docs/research/DR-04.md`](docs/research/DR-04.md) – Type System & Constrained Type Groups), **`RDG-07`** ([`docs/research/DR-07.md`](docs/research/DR-07.md) – Error Handling Model).
-   **Deliverables:**
    1.  Implement module-level and lexical scope resolution (`SymbolTable`, hygiene/visibility checking, unused binding detection, and typo Levenshtein/Jaro-Winkler suggestions).
    2.  Implement the `TypeArena` and bidirectional / local constraint type inference engine:
        -   Primitive types, composite types (structs/records, tuples, tagged enums/unions, slices, fixed arrays, pointers/references, function types).
        -   **Constrained Type Groups** (e.g., `Number`, `Integer`, `Float`, `Signed`, `Comparable`, `Hashable`, plus user-defined type groups) that provide clean, concise function signatures while resolving and monomorphizing to exact concrete machine types at compile time with zero vtable/boxing overhead.
    3.  Implement the error handling type checking and propagation rules defined by `RDG-07` (exhaustiveness checking, zero-cost error propagation, unhandled error compile-fail diagnostics).
-   **Verification Gate:**
    -   Comprehensive `compile_fail` suite verifying exact type mismatch diagnostics, constrained type group violation messages, and exhaustiveness checks.
    -   Zero-allocation hot-path benchmarks on type inference over 100K-line synthetic `.cx` modules.

### Phase 5: High-Level IR (`HIR`), Compile-Time Execution (`comptime`) & Mid-Level SSA IR (`MIR`)

-   **Prerequisite Gates:** **`RDG-05`** ([`docs/research/DR-05.md`](docs/research/DR-05.md) – Compile-Time Execution & Metaprogramming), **`RDG-13`** ([`docs/research/DR-13.md`](docs/research/DR-13.md) – HIR & SSA MIR Architecture).
-   **Deliverables:**
    1.  Implement `AST` → `HIR` lowering: desugaring syntactic sugar, resolving overloaded operators and type groups, and normalizing control flow.
    2.  Implement `HIR` → `MIR` lowering: constructing explicit Control Flow Graphs (CFGs) in Static Single Assignment (SSA) form with explicit place projections, dominance frontiers, and scope termination edges.
    3.  Implement the deterministic `MIR` Compile-Time Evaluator (`comptime` engine per `RDG-05`):
        -   Sandboxed, deterministic execution of `.cx` functions and type-level computations at compile time.
        -   Strict step-count budget (`--comptime-limit`) and deterministic virtual memory model to catch infinite loops or compile-time out-of-bounds reads with full stack-trace diagnostics.
    4.  Implement monomorphization and `MIR` optimization passes (constant propagation, dead-block elimination, Scalar Replacement of Aggregates (SROA), inlining).
-   **Verification Gate:**
    -   `MIR` well-formedness verifier run after every single pass (dominance invariant, SSA single-definition invariant, type consistency).
    -   Snapshot and execution tests for `comptime` evaluation, generic specialization, and compile-time reflection/code generation.

### Phase 6: Zero-GC Memory Management & Static Vulnerability Analysis (`SAST`) Engine

-   **Prerequisite Gates:** **`RDG-06`** ([`docs/research/DR-06.md`](docs/research/DR-06.md) – Zero-GC Memory Model & Static Vulnerability Verifier), **`RDG-17`** ([`docs/research/DR-17.md`](docs/research/DR-17.md) – Call-Graph Capability Inference & `@no_alloc` / `@no_panic` Contracts), **`RDG-20`** ([`docs/research/DR-20.md`](docs/research/DR-20.md) – `D-01`, `D-02`, `D-04`, `D-11`, `Fix-06A/B`, `Fix-17` & `Phase 6` Seams).
-   **Deliverables:**
    1.  Implement the **Automatic Compile-Time Memory Manager** on `MIR`:
        -   Automatic deterministic scope-based deallocation, move/copy elision, and region/escape inference across `Copy`, `AutoDrop`, and `@linear` tiers (`RDG-06`).
        -   Automatic insertion of deterministic cleanup/drop calls along all normal and early-return/error CFG edges, including post-`yield` `subscript` writeback `defer` blocks and un-refilled non-`Copy` projection panic guards (`DR-20` `Fix-06B`).
    2.  Implement **Manual Memory Control, Zero-Unsafe Wire Transmute & Scratch-Arena Exclusivity**:
        -   Explicit `Arena`, `Pool`, `FixedBuffer`, and `unsafe` raw pointer/layout primitives (`RDG-06`).
        -   Zero-`unsafe` layout-verified wire transmutation (`FromBytes` / `IntoBytes` `InternPool` Type Group bits and `@zero_pad` padding zero-fill per `DR-20` `D-01`), plus static 2-slot `Context.scratch[0..2]` ping-pong aliasing verification (`DR-20` `D-04`).
    3.  Implement the **Built-In Static Vulnerability Analysis (SAST) & Lifetime Verifier** on `MIR`:
        -   Path-sensitive dataflow analysis detecting Use-After-Free (`UAF`), double-free, memory/`@linear` leaks, uninitialized reads, MVS exclusivity hazards, and static out-of-bounds indexing via `O(V)` `Intv`-first filtering + Sparse ABCD demand-sliced Pentagon (`MAX_SUB_VARS = 256`, lazy 1-hop join closure per `DR-20` `Fix-06A` / `Prune-05`) and range-proven `.narrow()` integer narrowing (`DR-20` `D-11`).
        -   Zero lifetime-annotation burden on everyday code: lifetimes and alias summaries are inferred interprocedurally and modularly by the compiler.
    4.  Implement **Zero-Annotation Call-Graph Capabilities, `@no_alloc`/`@no_panic`, `@max_stack(N)` & `Phase 6` Seams** (`RDG-17`, `RDG-20`):
        -   Propagate a compact `EffectCapabilityMask` (`fs`, `net`, `env`, `process`, `ffi`, `unsafe`, `alloc`, `may_panic`) and 8-byte stack/frame size summary (`own_frame_bytes`, `max_subtree_bytes` per `DR-20` `D-02`) bottom-up alongside `FnRegionSummary` – enforcing `@no_alloc`, `@no_panic`, `@max_stack(N)`, hermetic `MirVm`, `extern`/`@export`/`@link_name`/`@link_section`/`asm` `ffi|unsafe` tainting, and callback effect propagation (`DR-20` `Fix-17`).
        -   Reserve the `35-LOC` Phase 6 seams (`DR-20` Seam Checklist #1–#2): `TypeFlags.is_secret` (`1 bit` on `distinct` types + `@secret` attribute parse for `Phase 13.1` `D-05`) and a nullable `Context.trace_sink` ring pointer (`Phase 13.2` `D-06B`).
-   **Verification Gate:**
    -   Extensive `compile_fail/memory/` suite covering every CWE memory vulnerability class (`UAF`, double-free, leak, stack-return escape, iterator invalidation, out-of-bounds slice access, scratch-arena rewind conflict, `yield`-projection panic hazard, `@no_alloc`/`@no_panic`/`@max_stack` violations, and `FromBytes`/`IntoBytes` layout rejections) with zero false negatives, zero false positives on idiomatic `.cx`, and `< 2 MB` Pentagon RAM on 4K-SSA functions.

### Phase 7: Stage-0 Bootstrap Backends (`--ofmt=c` & LLVM `--release`), Differential Oracle & Stage 1 `core`

-   **Prerequisite Gates:** **`RDG-09`** ([`docs/research/DR-09.md`](docs/research/DR-09.md) – Backend Architecture), **`RDG-18`** ([`docs/research/DR-18.md`](docs/research/DR-18.md) – `--fuzz` Coverage Counter Hook), **`RDG-19`** ([`docs/research/DR-19.md`](docs/research/DR-19.md) – `Phase 7` Hot-Reload & SIMD Seams), **`RDG-20`** ([`docs/research/DR-20.md`](docs/research/DR-20.md) – `Prune-01`–`04`, `Fix-07`, `D-03`, `D-06A`, `D-07A`, `D-10A`).
-   **Deliverables:**
    1.  Define the unified `CodegenBackend` interface consuming verified `MIR` and implement **Tier A (`--ofmt=c` Deterministic C99 Emitter)** (`RDG-01`, `RDG-09`, `DR-20` `Prune-01` – omitting the disposable Stage-0 Zig copy of Tier C native codegen so Tier C is built `1x` in `.cx` in `Phase 13.0`).
    2.  Implement **Tier B (`corex_llvm.cpp` Static Bridge + Zero-Setup `.ll` → `zig cc` LLVM 20–23 AOT Backend)**, **`--fuzz` Hook & `Phase 7` Seams**:
        -   Full AOT optimizing pipeline emitting MVS `noalias`, Pentagon `!range`, and `#soa` vectorization metadata, lowering `cx_result_cc` onto unmodified LLVM `swiftcc` + `swifterror` (`R12` / `X21` / `X19` + 4 payload GPRs per `DR-20` `Fix-07`), and exposing `SanitizerCoverage` `inline-8bit-counters` in `--fuzz` mode (`RDG-18`) – wired with both the C++20 `corex_llvm.h` / `corex_llvm.cpp` static bridge (gated behind `build.zig` `-Dllvm-prefix=<path>`) and an equivalent in-tree LLVM 20–23 `.ll` emitter compiled via `zig cc` (`Clang` / `LLD`) whenever `-Dllvm-prefix` is unset for zero-setup native compilation.
        -   Implement `O(1)` `MirConst::RawBlob` `@embed_bytes` (`DR-20` `D-03`), mandatory minimal Windows x64/ARM64 `.pdata`/`.xdata` unwind descriptors + non-resident zstd `.debug_line` + 16-slot `--dev` `ErrorReturnTrace` (`DR-20` `D-06A`), target-aware `@cache_aligned` (`64B` x86 / `128B` `aarch64-macos` per `DR-20` `D-10A`), and macOS `UnlinkAndReplace` (`cs_mtime` `SIGKILL`-safe per `DR-20` `Prune-02`).
        -   Reserve the `50-LOC` Phase 7 seams (`DR-20` Seam Checklist #3–#4): `--dev` `GOT` fn-ptr/vtable indirection + `{TypeId, LayoutShapeKey, FieldHash64}` + no-op `cx.runtime.poll_reload()` (`35 LOC`) and `LoopContractMask` on `MIR` loop headers (`15 LOC`).
    3.  Implement **Stage 1 Minimal `core` Intrinsics**:
        -   Primitive types (`i8`–`i128`, `u8`–`u128`, `isize`, `usize`, `f32`, `f64`, `bool`, `char`, `str`, slices, raw pointers), atomic intrinsics, SIMD vector intrinsics, panic/abort handler, and thin OS syscall wrappers (`sys.linux`, `sys.macos`, `sys.windows`, `sys.wasi`).
-   **Verification Gate:**
    -   Differential `MirVm` vs. backend oracle (`corex test --diff-backends` per `DR-20` `D-07A`): every `run_pass` and randomly generated `.cx` program is verified across pre-opt `MirVm`, post-opt `MirVm`, Tier A (`--ofmt=c`), and Tier B (`LLVM`) for identical output and exit status.
    -   Benchmark gate (`bench` skill): verify runtime parity (`<= 1.00x`) against C (`clang -O3`) and Rust (`rustc -O`) on micro-benchmarks.

### Phase 7.5: Surface Syntax, Standard Namespace (`cx.*`) & Zero-Cost Ergonomic Elevation

-   **Prerequisite Gate:** **`RDG-21`** ([`docs/research/DR-21.md`](docs/research/DR-21.md) – `cx.*` Standard Namespace, Unified `.` Paths & `SE-01`–`SE-08` Ergonomic Elevations).
-   **Deliverables:**
    1.  **Lexical & Surface Path Unification (`ADR-21A`–`21C`):** Retire `::` (`.coloncolon`, emitting `E0112` with `SuggestedFix` `"::"` → `"."`); expand `TokenKind` to `117` contiguous `enum(u8)` variants (`< 128` inside `TokenSet128`, adding `.kw_orelse`, `.kw_with`, `.kw_context`, `.kw_unreachable`, `.colon_eq`, and `.dollar`) with `prev_sig_kind != .dot` tuple-projection lexing (`tup.0.1`); implement stateless `isTypeStart` / `isStaticPath` unified `.` parsing across `use` trees, nominal/associated types, static items, and member chains; and route public `cx.*` imports to Stage-1 `core` while gating direct user `use core.*` behind `--internal-core` (`E0218`).
    2.  **Zero-Cost Surface Elevations (`SE-01`–`SE-08`) & `MIR`/Pentagon Integration:** Implement flow-sensitive `is` / `is not` + `and` pattern chains with pre-`else` LIFO `ConditionScope` drops (retiring `if let` and `while let` with `E0216`), parenthesized statically typed `(x := expr)` condition bindings (`E0214`/`E0215`), right-associative `orelse` `(9, 8)` with `|>` elevated to `(10, 11)` (retiring `Option.unwrap` and `Option.unwrap_or`), Pentagon-proven `$` slice/array length indexing (`E0416`) + open ranges (`..b`, `a..`, `..`), `for item, i in …` indexed loops, `T?`-yielding labeled `for`/`while` value-`break` loops, `= expr;` single-expression functions + left-to-right sequenced named/default call arguments (`E0419`), and `.await`-transparent `with context.<slot> = expr { … }` blocks with Pass-3 `Depth(rho_ctx)` escape verification (`E0306`).
    3.  **Canonical Formatter (`corex fmt`) & Stage-0/Stage-1 Corpus Migration:** Update `stage0/src/fmt_engine.zig` for all `DR-21` constructs and migrate all 11 `core/**/*.cx` files, `tests/drift/drift_guard_test.zig`, and all Phase 0–7 `.cx` test/snapshot/benchmark suites cleanly to `DR-21` syntax.
-   **Verification Gate:**
    -   100% green `zig build test`, bit-for-bit lossless CST round-tripping, `fmt(fmt(src)) == fmt(src)` idempotency, `>= 2 GB/sec` lexer throughput, and 4-tier differential backend parity (`pre-opt MirVm`, `post-opt MirVm`, `--ofmt=c`, and `LLVM`) across all migrated and new `DR-21` suites before opening Phase 7.6.

### Phase 7.6: Definitive Surface Syntax Canonicalization & Zero-Cost Language Advantages

-   **Prerequisite Gate:** **`RDG-22`** ([`docs/research/DR-22.md`](docs/research/DR-22.md) – Definitive Surface Syntax Canonicalization, `ADR-22A`–`ADR-22F` & `SE-09`–`SE-23` Zero-Cost Language Advantages).
-   **Deliverables:**
    1.  **One Canonical Way Surface Deduplication (`ADR-22A`–`ADR-22F`):** Retire `.kw_ref` and `.ampamp` while adding `.kw_subscript`, `.kw_yield`, `.byte_lit`, `.byte_string_lit`, and `.dotdotdot` (`120` contiguous `TokenKind`s `0..119`, `70` `KEYWORD_OR_PRIM_MAP` entries with `opaque` at `TypeId 22`); lock word-based `and` / `or` / `not` and integer `~x` (`E0113`, `E0219`, `E0220`), `let`/`var` + `&T`/`&mut T`/`own T`/`&out T` MVS modes with callee-local `var x: T` (`E0221`, `E0420`–`E0422`), payload-first `T!E` + 4-tier `Type` precedence (`E0222`), `@attr(key: val)` (`E0223`), `bit_field Name: uN` + `enum Name: Int` + `as Int` / `bool as Int` casts (`E0224`, `E0423`), `.len()` methods (`E0424`), `Number` + `@no_alloc` (`E0225`), 4-tier `private` < `pub(super)` < `pub(pkg)` < `pub` visibility, and `*T` / `*mut T` / `*opaque` + safe `&raw [mut]` + postfix `ptr.*` (`E0226`, `E0227`, `E0425`).
    2.  **Zero-Cost Surface Elevations (`SE-09`–`SE-23`) & `MIR`/SAST Integration:** Implement PEP 695 inline union bounds `[Data: str | &[u8]]` (`SE-09`), generic type/const defaults + `@derive(From)` (`SE-10`, `E0426`–`E0427`), PEP 570 `/` and PEP 3102 `*` parameter zones (`SE-11`, `E0228`, `E0428`–`E0430`), compile-time `FormatSpec` + `{x=}` + `{{`/`}}` + zero-alloc stack `FmtArgs` (`SE-12`, `E0114`, `E0306`, `E0431`), indent-stripped `"""…"""` + `b'x'`/`b"…"` + `_u64` suffixes (`SE-13`, `E0115`–`E0117`), mandatory struct field init + defaults + MVS-sound `..base` / `..own base` (`SE-14`, `E0304`, `E0432`–`E0433`), struct pattern renaming + 3-phase `(a, b) = (b, a);` parallel swap (`SE-15`, `E0305`, `E0434`), O(1)-skippable `test "…"` / `bench "…"` + fuzz inputs (`SE-16`), 8-byte `.rodata` `@caller_location()` defaults (`SE-17`), native boolean `@cfg(expr)` (`SE-18`, `E0435`), 3-tier closures + `async |g|` `task_group` seams (`SE-19`–`SE-20`), `subscript`/`yield` + multi-index `a[r, c]` (`SE-21`), `@constructor` + `@builder` `PascalCase` UI scopes (`SE-22`, `E0436`), and labeled `match` `continue :fsm` dispatch (`SE-23`, `E0437`).
    3.  **Canonical Formatter (`corex fmt`), `UR-22-00`–`UR-22-06` Registration & Stage-1 Migration:** Update `stage0/src/fmt_engine.zig` (`T!E`/`T?`, `-> unit` omission, inline marker attributes, `42_u64` suffixes, delta-preserving `"""…"""`) and migrate all 12 `core/**/*.cx` files, `tests/drift/drift_guard_test.zig`, and all Phase 0–7.5 `.cx` test/snapshot/benchmark suites cleanly to `DR-22` v1.0 syntax.
-   **Verification Gate:**
    -   100% green `zig build test`, bit-for-bit lossless CST round-tripping, `fmt(fmt(src)) == fmt(src)` idempotency (including nested `"""…"""`), `>= 2 GB/sec` lexer throughput, `< 128` `TokenSet128` assertion, and 4-tier differential backend parity (`pre-opt MirVm`, `post-opt MirVm`, `--ofmt=c`, and `LLVM`) across all migrated and new `DR-22` suites before opening Phase 8.

### Phase 8: Cross-Compilation, Standalone Linking, Declaration C FFI & WebAssembly (`wasm32`)

-   **Prerequisite Gates:** **`RDG-08`** ([`docs/research/DR-08.md`](docs/research/DR-08.md) – Coroutine Lowering & `TaskGroup`), **`RDG-10`** ([`docs/research/DR-10.md`](docs/research/DR-10.md) – Cross-Compilation, Linker, C FFI & Wasm), **`RDG-18`** ([`docs/research/DR-18.md`](docs/research/DR-18.md) – `Context` Simulation Seam), **`RDG-20`** ([`docs/research/DR-20.md`](docs/research/DR-20.md) – `D-02`, `D-11`, `Fix-08B`, `Prune-06` & `Phase 8` Seams), **`RDG-21`** ([`docs/research/DR-21.md`](docs/research/DR-21.md) – `Phase 7.5` Elevated Surface Syntax), **`RDG-22`** ([`docs/research/DR-22.md`](docs/research/DR-22.md) – `Phase 7.6` Canonical v1.0 Surface Lock).
-   **Deliverables:**
    1.  Integrate the zero-dependency cross-compilation and embedded `lld` linking pipeline (`-ffunction-sections -fdata-sections`, `.llvm_addrsig`, `lld --gc-sections --icf=safe` per `DR-20` `D-11`) supporting static (`--link=static`) and dynamic (`--link=dynamic`) builds from any host OS to:
        -   `x86_64-linux-gnu` / `musl` and `aarch64-linux-gnu` / `musl`,
        -   `x86_64-apple-darwin` and `aarch64-apple-darwin` (using `UnlinkAndReplace` + ad-hoc `LC_CODE_SIGNATURE`),
        -   `x86_64-windows-msvc` / `gnu` and `aarch64-windows-msvc`,
        -   `wasm32-unknown-wasi` and `wasm32-unknown-freestanding`.
    2.  Implement **Stackless Coroutine Lowering** (`RDG-08`) with static `16 KiB` caller-inline `async` frame caps (`DR-20` `D-02`), `@linear` `CompletionReaper` socket/handle cleanup on canceled completions (`DR-20` `Fix-08B`), and the `25-LOC` `Context.reactor: *ReactorVTable` (`monotonic_ns`, `wall_epoch_ns`, `fill_rng`, `submit_io`, …) seam (`DR-20` Seam Checklist #5).
    3.  Implement zero-overhead **C11/C23 Declaration FFI** (`RDG-10`, `DR-20` `Prune-06`, `Reject-01`):
        -   Exact C ABI struct layout, calling conventions (`SysV64`, `Win64`, `AAPCS64`, `wasm32`), variadic C calls, FFI SAST pointer contracts (`@SliceLen`, `@null_terminated`, `@consumes`), and zero-`libclang` in-tree C11/C23 **declaration** ingestion (`typedef`, `enum`, `struct`/`union`, `extern fn`, literal `#define`s) lowering C bitfields into target-ABI byte arrays + `subscript` masks and reserving the `20-LOC` C body AST stub hook (`DR-20` Seam Checklist #6) for `Phase 13.3`.
-   **Verification Gate:**
    -   Cross-target binary verification suite inspecting generated ELF, Mach-O, PE32+ (`.pdata`/`.xdata`), and `.wasm` headers, verifying `SysV` vs. `MSVC` C bitfield ABI parity, `16 KiB` `async` frame diagnostics, and executing cross-compiled binaries under native/QEMU/Wasmtime runners.

### Phase 9: Zero-Friction Package Manager, Content-Addressable Global Cache & Supply-Chain Sandboxing

-   **Prerequisite Gates:** **`RDG-11`** ([`docs/research/DR-11.md`](docs/research/DR-11.md) – Package Registry, Global Cache & PubGrub Resolution), **`RDG-17`** ([`docs/research/DR-17.md`](docs/research/DR-17.md) – Lockfile Supply-Chain Capability Sandboxing), **`RDG-20`** ([`docs/research/DR-20.md`](docs/research/DR-20.md) – `Fix-17`, `Prune-07` & `Phase 9` Seams; plus `RDG-16` 35-LOC Seam).
-   **Deliverables:**
    1.  Implement direct URL and registry package imports in `.cx` source files and `corex.toml` manifests with automatic on-demand fetching and manifest synchronization during `corex run` / `corex build`.
    2.  Implement the **Content-Addressable Global Cache** (`~/.corex/cache/blake3/<hash>/`) with cryptographic BLAKE3 Merkle deduplication and zero-copy hardlink/reflink materialization.
    3.  Implement deterministic **Bounded-MVS + PubGrub** dependency resolution, `corex.lock` generation, cryptographic integrity verification, and hermetic `--offline` / `--locked` / `--frozen` modes (`RDG-11`).
    4.  Implement **Compile-Time Supply-Chain Capability Sandboxing** (`RDG-17`, `DR-20` `Fix-17`) and reserve the `65-LOC` **Phase 9 Seams** (`DR-20` Seam Checklist #7):
        -   Record compiler-inferred package `EffectCapabilityMask` bitmasks (including package-root-jailed `@embed_bytes` and `extern`/`@export`/`@link_name`/`@link_section`/`asm` `ffi|unsafe` taint) in `corex.lock` and enforce `corex.toml` capability policies at compile time.
        -   Export structured PubGrub `Incompatibility` proof DAGs + lossless `corex.toml` CST byte spans (`35 LOC` for `Phase 13.2` `DR-16` MCS/MaxSAT synthesis) and serialize the canonical `.cxi` public API + `EffectCapabilityMask` BLAKE3 digest (`30 LOC` for `Phase 13.1` `D-08` `corex semver-check`).
-   **Verification Gate:**
    -   Integration tests using local mock registries and Git repositories verifying Bounded-MVS + PubGrub proof-tree diagnostics, supply-chain capability escalation rejection, `.cxi` digest determinism, corrupt-hash rejection, cache deduplication, and bit-for-bit reproducible builds from `corex.lock`.

### Phase 10: Built-In Tooling Suite (`corex lsp`, `corex check`, `corex fmt`, `corex upgrade`)

-   **Prerequisite Gates:** **`RDG-12`** ([`docs/research/DR-12.md`](docs/research/DR-12.md) – LSP Architecture), **`RDG-14`** ([`docs/research/DR-14.md`](docs/research/DR-14.md) – Zero-Legacy Migration Engine), **`RDG-17`** ([`docs/research/DR-17.md`](docs/research/DR-17.md) – Capability & Contract Diagnostics/Hover), **`RDG-20`** ([`docs/research/DR-20.md`](docs/research/DR-20.md)), **`RDG-21`** ([`docs/research/DR-21.md`](docs/research/DR-21.md) – `UR-21-00`–`UR-21-07` Upgrade Rules), **`RDG-22`** ([`docs/research/DR-22.md`](docs/research/DR-22.md) – `UR-22-00`–`UR-22-06` Upgrade Rules).
-   **Deliverables:**
    1.  **Language Server (`corex lsp`):**
        -   Built directly into the `corex` binary over JSON-RPC stdio, powered by the Phase 3 incremental query database (`CompilerDb`).
        -   Supports instant semantic tokens, hover documentation & inferred types/capabilities/stack-bounds, go-to-definition, find-references, workspace symbols, signature help, inlay hints (inferred types, elided memory scopes), rename refactoring, and inline code actions from `DiagnosticSink::suggestions`.
    2.  **Static Linter & Capability Auditor (`corex check` / `corex lint`):**
        -   Instant type checking, SAST memory verification, `@no_alloc` / `@no_panic` / `@max_stack` contract verification, package capability auditing (`RDG-17`), and style/idiom lints without running machine code generation.
    3.  **Zero-Legacy Migration Command (`corex upgrade` / `corex fix`):**
        -   Rule-driven CST/AST transformation engine that automatically rewrites `.cx` source files and `corex.toml` manifests from prior specification revisions to the current specification while preserving comments and formatting.
-   **Verification Gate:**
    -   LSP replay benchmark asserting `< 10 ms` P99 keystroke-to-diagnostic and completion latency on a 100,000-LOC workspace.
    -   Migration round-trip tests verifying automated `.cx` upgrades across synthetic specification changes.

### Phase 10.5: Local IDE Support – Official VS Code Extension (`vscode-ext-corex` `v1.0.0`)

-   **Prerequisite Gates:** **`Phase 10`** (`corex lsp` & `corex fmt` live in `build/stage0/corex`), **`RDG-12`** ([`docs/research/DR-12.md`](docs/research/DR-12.md) – LSP Protocol & Semantic Tokens), **`RDG-14`** ([`docs/research/DR-14.md`](docs/research/DR-14.md) – `corex fmt` Integration), **`RDG-21`** ([`docs/research/DR-21.md`](docs/research/DR-21.md)), **`RDG-22`** ([`docs/research/DR-22.md`](docs/research/DR-22.md) – `120` `TokenKind`s & `70` Keywords/Primitives).
-   **Target Workspace, Gold-Standard Reference Repos & Rationale:** Implemented in the dedicated sibling repository **`corex-lang/vscode-ext-corex`** (cloned locally alongside `corex` at `../vscode-ext-corex`, keeping `corex-lang/corex` 100% free of Node/TypeScript extension packaging artifacts per [`docs/LAUNCH.md`](docs/LAUNCH.md) §1), using **`xulbux/vscode-theme-isolux`** (`../vscode-theme-isolux`) and **`xulbux/vscode-ext-color-tracr`** (`../vscode-ext-color-tracr`) as canonical gold-standard reference repositories for directory layout, `README.md` / `CHANGELOG.md` / asset structure, TypeScript/bundler/linter configuration (`pnpm`, `esbuild`, `vitest`, `.oxfmtrc.json`, `.oxlintrc.json`, `.markdownlint.json`), and code style (`"publisher": "corex-lang"`, `"name": "corex"`, `"displayName": "CoreX"`, `"version": "1.0.0"`, `"author": { "name": "XulbuX", "email": "hi@xul.is" }`, `"icon": "assets/icon.png"`). Building and locally dogfooding the extension immediately after `Phase 10` provides full IDE syntax highlighting, live `corex lsp` diagnostics/hover/navigation, and format-on-save (`corex fmt`) *before* authoring `stdlib/cx/` (`Phase 11.1`–`11.3`) and `compiler/` (`Phase 12.1`–`12.7`).
-   **Deliverables:**
    1.  **Agent Rules, Skills & Tooling Bootstrap (Mandatory First Step):**
        -   Before writing any extension code or documentation, inspect `../vscode-theme-isolux` and `../vscode-ext-color-tracr` (`xulbux/vscode-theme-isolux` & `xulbux/vscode-ext-color-tracr`), synthesize and copy their `.agents/AGENTS.md` policies and `.agents/skills/*` workflows (plus `.oxfmtrc.json`, `.oxlintrc.json`, `.markdownlint.json`, and `tsconfig.json` baselines) into `../vscode-ext-corex/.agents/` (preserving the existing `LICENSE` and `assets/icon.png`), and enforce those rules strictly from the very first file onward.
    2.  **Complete CoreX v1.0 TextMate Grammar (`syntaxes/corex.tmLanguage.json`, root scope `source.corex`):**
        -   Cover all `120` `TokenKind`s and `70` keywords/primitives locked in `DR-22`: control, declaration, MVS ownership, and boolean keywords (`fn`, `struct`, `enum`, `bit_field`, `trait`, `impl`, `subscript`, `yield`, `use`, `pub`, `own`, `with`, `context`, `orelse`, `is`, `and`, `or`, `not`, `async`, `await`, `test`, `bench`, `unsafe`, `comptime`), all `20` built-in primitives (`i8`–`i128`, `u8`–`u128`, `isize`, `usize`, `f32`, `f64`, `bool`, `char`, `str`, `unit`, `never`, `opaque`), built-in Constrained Type Groups (`Number`, `Integer`, `Signed`, `Unsigned`, `Float`, `Scalar`, `Bytes`, `Comparable`, `Equatable`, `Copy`, `FromBytes`, `IntoBytes`), `PascalCase` nominal types/variants, `SCREAMING_SNAKE_CASE` constants, `@attr(k: v)` annotations, `:label` / `label:` loop and `match` labels, single-line `"…"`, indent-stripped multiline `"""…"""`, raw `r#"…"#` / `r#"""…"""#`, byte `b'x'` / `b"…"` / `br#"…"#`, nested `{expr=:#06x}` interpolation holes, `{{` / `}}` escapes, and `_`-separated numeric suffixes (`0x4358_u32`, `0.5_f32`).
        -   Assign standard TextMate scope names (`keyword.control.corex`, `storage.type.primitive.corex`, `entity.name.function.corex`, `entity.name.type.corex`, `storage.type.annotation.corex`, etc.) aligned with both `vscode-theme-isolux` and GitHub PrettyLights (`github-linguist/linguist`).
    3.  **Language Configuration (`language-configuration.json`) & Explorer File Icon:**
        -   Configure `//`, `///`, and `//!` line comments, nested `/* … */` block comments, bracket matching and auto-closing pairs (`{}`, `[]`, `()`, `""`, `"""…"""`), smart block indentation, syntax folding markers, built-in `.cx` file-explorer icons (`contributes.languages[0].icon`), and the 5 custom `corex lsp` semantic token modifiers (`mutable`, `consumedMove`, `unsafe`, `attribute`, `linearResource`).
    4.  **Zero-Dependency `corex lsp` & `corex fmt` Client (`src/extension.ts`):**
        -   Ultra-lightweight zero-runtime-dependency JSON-RPC 2.0 `stdio` client (`< 25 KB` `dist/extension.js`, matching `color-tracr`'s minimal-footprint design) spawning `corex lsp`, auto-enabling `--internal-core` (`corex.internalCore: "auto"`) when the CoreX compiler/stdlib workspace is open, wiring in-memory document/range formatting and format-on-save (`corex fmt` CLI fallback if LSP is disabled), and resolving the `corex` binary via `corex.executablePath` or workspace auto-discovery (`build/stage0/corex` during `Phase 11`–`12.5` and self-hosted `corex` from `Phase 12.6` onward).
    5.  **Local-Only `.vsix` Packaging & Dogfooding Install (No Public Release Before `CoreX v0.0.1`):**
        -   Package and install `vscode-ext-corex` **locally only** (`code --install-extension`) for `Phase 11`–`12` development – strictly holding public Visual Studio Marketplace and OpenVSX publishing until *after* `CoreX v0.0.1` ships in [`docs/LAUNCH.md`](docs/LAUNCH.md) Stage `L1`.
-   **Verification Gate:**
    -   Automated TextMate grammar snapshot suite across all `core/**/*.cx` files and [`docs/COMPARISONS.md`](docs/COMPARISONS.md) showcases asserting zero un-scoped syntax tokens, paired with headless LSP client smoke tests (`diagnostics`, `hover`, `definition`, `formatting`) against `build/stage0/corex lsp`.

### Phase 10.6: Pre-Stdlib Final Surface Lock (`DR-23`: `ADR-23A`–`23F` & `UR-23-00`–`UR-23-06`)

-   **Prerequisite Gate:** **`RDG-23`** ([`docs/research/DR-23.md`](docs/research/DR-23.md) – Pre-Stdlib Docstrings, Method Attachment, Conditionals, Scalar Casing, Discard Statements & Type Annotations).
-   **Deliverables:**
    1.  **Doc-Comment & Recovery Diagnostics (`E0118`, `E0229`–`E0236`, `E0439`, `0` `TokenKind` Delta):** Enforce line-only `///(?!/)` (`TriviaKind.doc_comment`) and file-top-only `//!` (`TriviaKind.module_doc_comment`), banning `/**`/`/*!` block doc comments (`E0118`), mid-file `//!` (`E0229`), and unattached `///` (`E0230`), while adding single-token recovery diagnostics for `pub impl` (`E0231`), inline type-body `fn`/`subscript` (`E0232`), `elif`/`elsif`/`elseif` (`E0233`), missing `:` before `Type` (`E0236`), and O(1) `E0403` foreign-scalar hints (`U32`/`UInt32`/`Bool` → `u32`/`bool`).
    2.  **Single Canonical Discard (`_ = expr;`) & `core/` + `tests/` Sweep:** Enforce `bound_ident_count >= 1` on `let`/`var` (`E0234`), `place_leaf_count >= 1` on compound assignments (`E0235`), and `E0439` on `unit` or already-used local discards (`_ = expr;` suppresses `@must_use` `E0413`, preserves `T!E` `E0414` and `@linear` `E0304`), migrating all lingering `let _ = …;` statements across `core/` and `tests/` to `_ = …;`.
    3.  **Formatter, Upgrader & VS Code Grammar Synchronization:** Normalize `/// ` / `//! ` spacing in `corex fmt`, register `UR-23-00`–`UR-23-06` in `corex upgrade`, and synchronize `../vscode-ext-corex/syntaxes/corex.tmLanguage.json` (`invalid.illegal.block-doc-comment.corex` & exact `///(?!/)` scopes).
-   **Verification Gate:**
    -   100% green `zig build test`, `corex fmt --check`, `drift_guard_test` (`TokenKind` == `120`), and `vscode-ext-corex` TextMate grammar tests prior to opening `Phase 11.1`.

### Phase 11: Bootstrap `cx.*` Standard Library & Verification Harnesses (`--sim` & `--fuzz`)

-   **Prerequisite Gates:** **`RDG-08`** ([`docs/research/DR-08.md`](docs/research/DR-08.md)), **`RDG-15`** ([`docs/research/DR-15.md`](docs/research/DR-15.md)), **`RDG-18`** ([`docs/research/DR-18.md`](docs/research/DR-18.md)), **`RDG-20`** ([`docs/research/DR-20.md`](docs/research/DR-20.md) `Prune-07`), **`RDG-21`** ([`docs/research/DR-21.md`](docs/research/DR-21.md)), **`RDG-22`** ([`docs/research/DR-22.md`](docs/research/DR-22.md)), **`RDG-23`** ([`docs/research/DR-23.md`](docs/research/DR-23.md)), **`RDG-24`** ([`docs/research/DR-24.md`](docs/research/DR-24.md)), **`RDG-25`** ([`docs/research/DR-25.md`](docs/research/DR-25.md)), plus the four dedicated module-level **`Deep research` specifications (`STD-01`–`STD-04`)** in [`docs/research/stdlib/PROMPTS.md`](docs/research/stdlib/PROMPTS.md) (`docs/research/stdlib/STD-01.md`–`STD-04.md`).
-   **Bootstrap Scope Boundary (`DR-20` `Prune-07`):** Implement the tree-shakeable bootstrap `cx.*` standard modules in `.cx` (`stdlib/cx/*.cx`) and first-principles syntax/linter gates (`Phase 11.1b`–`11.1c`) required to write and verify `compiler/*.cx`, `corex lsp`, `corex fmt`, `corex check`, `corex upgrade`, and `corex` package management across six independently gated sub-phases (`Phase 11.1`, `11.1b`, `11.1c`, `11.2a`, `11.2b`, `11.3`), while deferring non-bootstrap application megaprojects (`HTTP/2`, `TLS 1.3`, `cx.tui`, and `cx.ui`, governed by `STD-05`–`STD-07`) to `Phase 13.1`–`13.4` so they are engineered once on the self-hosted toolchain.

#### Phase 11.1: Core Memory, Collections, Strings & Math (`cx` Prelude, `cx.mem`, `cx.col`, `cx.str`, `cx.math`)

-   **Prerequisite Gate:** **`STD-01`** ([`docs/research/stdlib/STD-01.md`](docs/research/stdlib/STD-01.md) via [`docs/research/stdlib/PROMPTS.md`](docs/research/stdlib/PROMPTS.md)).
-   **Deliverables:**
    1.  **`cx` Prelude & `cx.mem` (`stdlib/cx/{mod,mem}.cx`):** `Allocator` trait, LSB-tagged `AllocatorHandle` (`context.allocator` implicit path vs. explicit `&mut Arena` override with static `TrivialDrop` destructor elision), `@linear` 64 KiB page-slab `Arena` (`BumpArena`), `Pool`, `FixedBuffer`, `System`, 2-slot `Context.scratch[0..2]` ping-pong helpers (`D-04`), `Span16`, and zero-`unsafe` layout-verified `view_bytes` / `as_bytes` (`FromBytes` / `IntoBytes`, `D-01`).
    2.  **`cx.col` (`stdlib/cx/col.cx`):** 24-byte `AutoDrop` `Vec[T]`, `#soa Vec[T]`, `SmallVec[T, N]`, `Deque[T]`, generational `SlotMap[K, V]`, `Context.rng`-seeded SIMD/SWAR SwissTable `Map[K, V]` & `Set[T]` (`DR-20` `Fix-18A`) engineered for Pointer-Shape ICF deduplication, and `pdqsort` / binary-search slice algorithms.
    3.  **`cx.str` & `cx.math` (`stdlib/cx/{str,math}.cx`):** 24-byte SSO `String`, SIMD/SWAR UTF-8 validation, `comptime`-frozen `.rodata` Unicode width (`wcwidth`) and grapheme (`UAX #29`) lookup tables (zero pre-`main` runtime initializers), zero-`libc` `Dragonbox`/`Schubfach` float formatting & `Eisel–Lemire` float parsing, zero-allocation `FmtArgs` / `FmtSpec` formatters (`SE-12`), and core scalar/float utilities.
-   **Verification Gate (`11.1`):**
    -   100% `corex test` coverage, `corex check --sast-strict` cleanliness, and 4-tier `--diff-backends` (`Pre-Opt MirVm`, `Post-Opt MirVm`, `--ofmt=c`, `LLVM`) parity across Linux, macOS, Windows, and `wasm32`, verifying zero-instruction `Arena` `TrivialDrop` elision.

#### Phase 11.1b: First-Principles Surface Syntax Polish & Automated Corpus Migration (`RDG-24`)

-   **Prerequisite Gate:** **`RDG-24`** ([`docs/research/DR-24.md`](docs/research/DR-24.md) – `/#` & `/|` Docstrings, `"<newline> … "` Multiline & `f"…"`/`f#"…"#` Interpolation, Consolidated `@repr`/`@link` + Horizontal `@attr` Packing, `if cond => a else b` & `UR-24-00`–`UR-24-06`).
-   **Deliverables:**
    1.  **Docstrings, Tabs & Unified Multiline/`f"…"` Lexer (`ADR-24A`–`24B`, `121` `TokenKind`s):** Replace `//!`/`///` and `/* … */` with top-of-file **`/#`**, outer item **`/|`**, and **`//`** comments (`E0118`, `E0229`, `E0230`), ban `\t` indentation/whitespace outside raw strings and script frontmatter (`E0116`), make unprefixed `"…"` 100% plain `str` (literal `{`/`}`, `W0120` when coerced to `FmtArgs` with an in-scope `{ident}`), introduce **`f"…"` / `f#"…"#`** interpolation (`TokenKind.fmt_string_lit = 60`, `W0119` on 0-hole `f"…"`), and retire `"""` (`E0115`) in favor of `"<newline> … "` closing-quote-dedented multiline strings across `"…"`, `f"…"`, `f#"…"#`, `r#"…"#`, and `b"…"`.
    2.  **Consolidated `@repr`/`@link`, Horizontal `@attr` Packing & `if cond => a else b` (`ADR-24C`–`24D`):** Unify `@repr_c`/`@align`/`@packed`/`@cache_aligned`/`@zero_pad` into `@repr(...)` and `@link_name`/`@link_section` into `@link(...)` (`E0239`, `E0440`, `E0441`), pack marker/compact attributes horizontally (`<= 100` cols) in `corex fmt`, emit `W0333` on redundant private/generic/`= expr;` `@inline`/`@no_alloc`/`@no_panic`, support `if cond => then_expr else else_expr` inline conditionals (`E0237`, `E0238`, forbidding nested `if` inside `=>` via `E0201` auto-fix to `{ … }`), and enforce the non-oscillating 3-tier `W0202` conditional/`match` idiom (`>= 3`-arm single-scrutinee `if` → `match`, `1..4`-condition compact value `if` → `=>`, `>= 5`-condition or multi-line-arm `=>` → braced `if`).
    3.  **`UR-24-00`–`UR-24-06` Corpus Migration, `f"…"` LSP Holes & VS Code Highlighting/Decorations:** Register `UpgradeWave.dr24_phase111b` (`UR-24-00`–`UR-24-06`) in `upgrade_engine.zig`, migrate `core/**/*.cx`, `stdlib/cx/*.cx`, `tests/`, snapshots, and `docs/COMPARISONS.md` showcases, wire full `corex lsp` IntelliSense (`semanticTokens`, `hover`, `definition`, `references`, `rename`, diagnostics) inside `f"…"` / `f#"…"#` `{expr}` holes, and update `../vscode-ext-corex` (`/#` & `/|` grammar + `language-configuration.json`, operator-red `{placeholder}` spans in plain `"…"` strings vs. nested bracket-pair `{expr}` scopes in `f"…"`/`f#"…"#`, the `1px` `TextEditorDecorationType` vertical strip-margin guide at closing-quote column `C`, and `0.58` opacity fading on `_ = ident;` discards and `_unused` bindings).
-   **Verification Gate (`11.1b`):**
    -   100% green `zig build test`, `corex fmt --check` & `corex upgrade --check` across `core/` and `stdlib/cx/`, `TokenKind` == `121` (`< 128`) drift guard, 4-tier `--diff-backends` parity, and `pnpm run check` in `../vscode-ext-corex` prior to opening `Phase 11.1c`.

#### Phase 11.1c: Built-In 44-Rule Warning-Only Style Linter, `corex.toml` Config & 4-Scope Suppressions (`RDG-25`)

-   **Prerequisite Gate:** **`RDG-25`** ([`docs/research/DR-25.md`](docs/research/DR-25.md) – Built-In 100%-On-By-Default Warning-Only Style Linter, `disable`-Only `[lint]`/`[fmt]`/`[lsp]` Configuration & `@expect`/`@allow` Hygiene).
-   **Deliverables:**
    1.  **Unified `[lint]`, `[fmt]` & `[lsp]` `corex.toml` Schema & 4-Scope Suppressions (`ADR-25B`–`25C`):** Parse and validate `[lint]` (`disable = ["…"]`, `exclude = ["…"]`, `[lint.settings]`, and `[[lint.overrides]]` with `files` + `disable` – rejecting per-rule `true`/`false` or severity maps via `E0018`), `[fmt]`, and `[lsp]` in `pkg_manifest.zig` (`E0017`–`E0020`, `W0002`–`W0004`, `CompilerDb` `lint_semantic_settings` / `lint_disabled_matrix` Early Cutoff), and implement Scope 1 (`corex.toml` `disable`), Scope 2 (`// corex check: file-expect(…)` / `file-allow(…)`), Scope 3 (`@expect(…, reason: "…")` / `@allow(…, reason: "…")`), and Scope 4 (trailing `// corex check: expect(…)` / `allow(…)`) suppressions with `W0002` unfulfilled-`@expect` auto-fix pruning.
    2.  **Single-Pass 44-Rule Warning-Only Style, Naming & Hygiene Engine (`ADR-25A`, `RuleId 0..43` in `RuleMask64`):** Implement all `44` on-by-default `W0xxx` warning rules (`W0002`–`W0004`, `W0101`–`W0104`, `W0119`–`W0123`, `W0201`–`W0210`, `W0308`, `W0329`–`W0330`, `W0332`–`W0335`, `W0401`–`W0414`, `W0501` – strictly `Severity.warning`, never editor errors; `--deny-warnings` for CI exit status), streaming identical diagnostics and quick-fixes into `corex check` (`--disable`, `--only`, `--fix`, `--fix-unsafe`) and `corex lsp` (`< 2 ms`).
    3.  **Zero-Warning Repository Audit (`core/` & `stdlib/cx/`):** Run `corex check --sast-strict --deny-warnings` across every `.cx` module in `core/`, `stdlib/cx/`, and `docs/COMPARISONS.md`, fixing any flagged style/hygiene findings so all subsequent `Phase 11.2a`–`12.8` `.cx` code is verified automatically on every build and save.
-   **Verification Gate (`11.1c`):**
    -   100% positive/negative unit & `--fix` convergence coverage across all `44` rules (`RuleId 0..43`), zero warnings across `core/` and `stdlib/cx/` under `corex check --sast-strict --deny-warnings`, and `< 2 ms` incremental `corex lsp` lint latency prior to opening `Phase 11.2a`.

#### Phase 11.2a: Zero-Copy I/O, Paths, Filesystem, Clocks, Env & Process (`cx.io`, `cx.path`, `cx.fs`, `cx.time`, `cx.env`, `cx.process`)

-   **Prerequisite Gate:** **`STD-02`** ([`docs/research/stdlib/STD-02.md`](docs/research/stdlib/STD-02.md) via [`docs/research/stdlib/PROMPTS.md`](docs/research/stdlib/PROMPTS.md)).
-   **Deliverables:**
    1.  **`cx.io` (`stdlib/cx/io.cx`):** Zero-copy `Reader`/`Writer`, `BufReader`/`BufWriter`, `LimitReader`, vectored I/O, zero-alloc `FmtArgs` streaming, and locked buffered `stdin`/`stdout`/`stderr`.
    2.  **`cx.path` & `cx.fs` (`stdlib/cx/{path,fs}.cx`):** Cross-OS `Path` / `PathBuf` (Windows `\\?\`, UNC, stack WTF-8 ↔ UTF-16, POSIX, WASI), `@linear` `File` / `Dir` / `Mmap` (`< 16 KiB` arena read vs. `>= 16 KiB` read-only `mmap`), `resolve_path` and `resolve_or_create_path`, `UnlinkAndReplace` atomic file publishing (`Prune-02`), 3-tier reflink/hardlink/copy materialization, file locking, and filesystem change watching.
    3.  **`cx.time`, `cx.env` & `cx.process` (`stdlib/cx/{time,env,process}.cx`):** Overflow-free monotonic `Instant`/`Duration` and `SystemTime` routed through `Context`, XDG/macOS/Windows environment & standard directory resolution, and injection-safe `@linear` child process spawning.
-   **Verification Gate (`11.2a`):**
    -   100% cross-platform `corex test` coverage across Windows (`\\?\`, UNC, CRLF, atomic replace), POSIX, and `wasm32-wasi` VFS paths, plus `DR-17` capability-boundary and `--sim` virtual-clock/VFS verification.

#### Phase 11.2b: Cryptography, Structured Async, Sync & Bootstrap Networking (`cx.crypto`, `cx.async`, `cx.sync`, `cx.net`, `cx.http`)

-   **Prerequisite Gate:** **`STD-03`** ([`docs/research/stdlib/STD-03.md`](docs/research/stdlib/STD-03.md) via [`docs/research/stdlib/PROMPTS.md`](docs/research/stdlib/PROMPTS.md)).
-   **Deliverables:**
    1.  **`cx.crypto` (`stdlib/cx/crypto.cx`):** SIMD-accelerated `blake3` (including keyed `.cxi` and `.obao` Bao chunk-tree verification), `sha256`, constant-time `ed25519_verify` + RFC 6962 Merkle proofs, `Wyhash`, and OS `Csprng` (`Context.rng`).
    2.  **`cx.async` & `cx.sync` (`stdlib/cx/{async,sync}.cx`):** Deterministic `TaskGroup[E]` / `@linear` `TaskHandle[T]` runner + `CompletionReaper` validating Phase 8 `RDG-08` lowering, bounded `Channel[T]`, and OS-futex `Mutex` / `RwLock` / `Condvar` / `Once` (`@std_cap_boundary(blocking_sync)`).
    3.  **Bootstrap `cx.net` & `cx.http` (`stdlib/cx/{net,http}.cx`):** Zero-alloc `IpAddr` / `SocketAddr`, non-blocking `@linear` TCP/UDP sockets, zero-`libssl` HTTPS TLS client handshake, and `Span16` HTTP/1.1 client required for self-hosted package downloads (`Prune-07`).
-   **Verification Gate (`11.2b`):**
    -   Official NIST/BLAKE3/Bao/Ed25519/Wycheproof test vectors, structured cancellation/reaper leak verification (`E0304`), `@no_block` (`E0322`) sync verification, and loopback TCP/TLS/HTTP-1.1 fetch tests.

#### Phase 11.3: CLI Renderer, JSON/TOML Codecs & Verification Harnesses (`cx.cli`, `cx.serde`, `cx.test`, `cx.bench`)

-   **Prerequisite Gate:** **`STD-04`** ([`docs/research/stdlib/STD-04.md`](docs/research/stdlib/STD-04.md) via [`docs/research/stdlib/PROMPTS.md`](docs/research/stdlib/PROMPTS.md)).
-   **Deliverables:**
    1.  **`cx.cli` (`stdlib/cx/cli.cx`):** Declarative `comptime`-validated zero-allocation `argv` subcommand/flag parser and the canonical monochrome Unicode + ANSI terminal rendering engine (`╭`, `│`, `╰`, `├`, `─`, `▸`, `•`, `✓`, `✗`, `⚠`, multi-span source snippets, `TextEdit` diff previews, tables, and progress indicators).
    2.  **`cx.serde` (`stdlib/cx/serde.cx`):** Two-stage `simdjson`-style 64-bit `JsonTape` + `comptime` struct serde (powering self-hosted `corex lsp` JSON-RPC) and lossless CST-backed `corex.toml` / `corex.lock` parser and surgical patcher.
    3.  **`cx.test` & `cx.bench` (`stdlib/cx/{test,bench}.cx`):** Unit and golden-snapshot assertions, **single-process deterministic virtual-time/scheduler/`OOM` simulation (`corex test --sim --seed`, `RDG-18`, enforcing `W0332` / `Fix-18A` determinism guards)**, **zero-config coverage-guided native fuzzing & input shrinking (`corex test --fuzz`, `RDG-18`)**, `MirVm` differential oracle integration, and MAD-filtered monotonic wall-clock micro-benchmarking.
-   **Verification Gate (`11.3`) & Pre-`Phase 12` Syntax Checkpoint:**
    -   100% test coverage across all `Phase 11.1`–`11.3` `stdlib/cx/*.cx` modules, bit-exact `--sim --seed` deterministic replay verification, `--fuzz` crash-discovery & shrinking tests, and tree-shaking verification confirming a minimal `cx.cli` hello-world binary links only referenced symbols (`< 1.5 ms` cold-start, `< 10 KB` freestanding `.wasm`).
    -   **Pre-`Phase 12` Dogfooding & Syntax Review Checkpoint (`.agents/SYNTAX_WISHLIST.md`):** Promoted into **`Phase 11.4`** (`RDG-26`–`RDG-32` & `STD-08`) so all approved final grammar, `:` return-type, module/import, cast/bound/layout, pattern/label, reflection, `/|` docstring, agent-CLI, and `XulbuX`-grade terminal/CLI upgrades land across Stage 0, `core/`, and `stdlib/cx/` prior to writing `compiler/*.cx`.

#### Phase 11.4: Pre-Self-Hosting Grammar Lock, `1 File = 1 Module` VFS, Modal Casts, Structured `/|` Docstrings, Agent-Native CLI & `XulbuX` Terminal/CLI v2 (`Phase 11.4a`–`11.4e`)

To maintain maximum rigor and bounded session complexity prior to `Phase 12.1`, `Phase 11.4` executes in **five sequential, verification-gated sub-phases**:

1.  **`Phase 11.4a` – Final `123`-Token Surface Grammar, Universal `:` Return Types, `1 File = 1 Module` VFS Discovery, Symmetric `^label`s & Pattern/Control-Flow Lock (`RDG-26` `ADR-26A`–`26B` + `RDG-29` + `RDG-30` + `RDG-31` `@soa` + `RDG-32` → [`docs/research/DR-26.md`](docs/research/DR-26.md), [`DR-29.md`](docs/research/DR-29.md)–[`DR-32.md`](docs/research/DR-32.md)):**
    -   Lock the final **`123`-token `TokenKind` table (`0..122`, `5` spare bits `123..127` in `TokenSet128`, `69` `KEYWORD_OR_PRIM_MAP` entries)** in one shift (adding `+%=`..`*|=`, retiring `.arrow` `->`, `.kw_mod` `mod`, `.hash_soa` `#soa` → `@soa`, and `.pipe_gt` `|>`, and compacting Pratt parsing to **14 contiguous tiers `2..28`**).
    -   Implement universal postfix `: ReturnType` across declarations, callable types, and typed closures (`|x: A|: B => expr` vs. `|x| expr`, `(CallableType)?`, `: (CallableType)` grouping, `E0244`–`E0246`), `fn sig: T => expr;` (`E0241`, `E0242`, `W0211`), statement-terminated braced control flow (`E0243`), `@cfg(k != v)`, multi-slot `with` `StructLit` lookahead, `@linear` `..` rest patterns, and closed multi-target `impl [Trait for] T1 | T2 | …` (`E0442`, `E0443`).
    -   Implement `DR-30`'s `1 File == 1 Module` filesystem discovery (`lib.cx` ↔ `pkg`, file-top `@cfg(expr);` Early Cutoff, `O(1)` `UseItem`-driven `VfsSourceMap` mounting, `E0023`–`E0025`, `E0250`), dual-axis header-only `use` (`/` module paths + `./`/`../`/`pkg/` + `.` symbol/variant projection, `as fs.{…}`, retiring `{self}` & `*` globs, `E0251`–`E0254`, `W0216`–`W0217` at `RuleId 57..58`), `**/internal/**` directory jailing, and 4-tier `corex fmt` import sorting.
    -   Implement `DR-32`'s symmetric `^label` jumps (`E0260`, `E0456`), `[var | & | &mut] x := SinglePat` sub-bindings (`E0261`), `Pat where CondExpr =>` guards (`E0262`, `E0457`, `W0221` at `RuleId 62`), `[h, ..&mid, t]` slice sub-captures + `W0220` (`RuleId 61`, `E0458`), `let…else` & `|>` retirement (`E0263`, `E0264`), `catch |[var | &]e|` / read-only `errdefer |e|` / `for Pat in [own] iter` (`E0459`), and braceless `defer SimpleCleanupStmt;`.
    -   Widen `upgrade_engine.zig` `rule_mask` to `u64` and `LINT_SLUG_HASH_TABLE` to `[128]u8`, execute `UR-29-00`–`UR-29-02`, `UR-30-00`–`UR-30-05`, `UR-31-02` (`@soa`), `UR-32-00`–`UR-32-05`, and `UR-26-00`–`UR-26-03` across `core/`, `stdlib/cx/`, `tests/`, and `docs/COMPARISONS.md`, and synchronize `corex fmt`, `corex lsp`, and `../vscode-ext-corex`.
2.  **`Phase 11.4b` – Modal Type Casts (`as`/`as%`/`as|`/`as?`), Symmetric `&`/`|` Bounds, `bit_field` `Int[W]`, Tuple Newtypes, `@Type` Reflection & MVS/SAST Polish (`RDG-31` + `RDG-26` `ADR-26C`–`26F` → [`docs/research/DR-31.md`](docs/research/DR-31.md), [`DR-26.md`](docs/research/DR-26.md)):**
    -   Implement `ADR-31A`–`31D`: portable lossless `x as T`, modular `x as% T`, clamping `x as| T`, and checked `x as? T` (including `Int as? BackedEnum`) + `W0218` (`RuleId 59`), provenance-preserving `ptr.cast[U]()`/`cast_mut()`/`cast_const()`/`addr()`/`with_addr()`/`from_addr()` & `@bit_cast[T](x)` (`E0255`, `E0451`, `E0452`), symmetric `&`/`|` bounds + inline `[I: Iterator[Item = T]]`/`[Self: Clone]` (retiring declaration `where` & `Type is Pat` `E0256`) + `&dyn Trait` (`E0454`), auto-width `bit_field` `Int[W]` + `_: W = 0` (`E0257`, `E0453`, `W0422` at `RuleId 60`), `@repr(transparent) struct Id(vis T);` `.0` newtypes (`E0258`), and MVS `subscript { & => …, &mut => … }` + `extern "C" { let a: T; var b: T; }` (`E0259`, `E0455`).
    -   Implement `ADR-26C`–`26F`, explicit braced-`fn` `return` (`SW-033`), & unified left-to-right bounded `:=` scoping (`SW-035`): body-scoped `@Type(const MetaTypeId)` (`E0444`) + `@variant_{tag,init,field,extract}` (`E0523`), `@attribute_schema` `T → .Some(val)` lifting (`W0212`), `comptime` `lhs = f"…"` `: str` propagation (`E0445`) + `ComptimeStrBuilder`, `.data.rel.ro` vtables + `(extern "C" fn(…): i32)?` `ReactorVTable` slots, `match &Enum` explicit `&x`/`&mut x` borrows (`E0446`), split-edge `errdefer` Pass-2 `@linear` verification (`E0447`, `W0336`), `T?.take`/`replace`, `[.None; N]` & `for x in own arr`, pointer-free `E` provenance stripping, 5-variant `MemoryOrder` (`Consume` removed, `E0448`), `@no_panic` `[T].get*`/`chunk_at[N]`/`&[]`, `[u8].read_{le,be}_u*`/`write_*`, `.null` (`E0449`), `@simd_store_unaligned` (`E0450`), pointee `&T` `==` (`@ptr_eq`), `arr[a..b]` + `b"…"` `==`, nominal `expr.call(args)` + `.pipe → merge` seams, mandatory explicit `return expr;` in all braced `{ … }` non-`unit` `fn`/method bodies (`MachineApplicable` `return …;` quick-fix on bare tail expressions, retiring `W0209` Case B while preserving `fn sig: T => expr;` for 1-liners and value blocks in `if`/`else`, `match` arms, and `let x = { … };`), and strict written-order left-to-right bounded `:=` scoping (zero outer-scope leakage, reverse-LIFO `AutoDrop` at construct exit, `@linear` `E0304` rejection, `W0402` unused checks) across `f"…"` holes (bare `{[var] x [: T] := expr[:spec]}` at top level + `{(x := expr)}` nested), standalone positive `and` chains, `match (x := expr) { … }` headers, and call/struct/tuple/array argument & initializer lists.
    -   Migrate `core/`, `stdlib/cx/`, and `tests/` directly in-repository (all `as` cast sites, explicit `return expr;` in `{ … }` value functions, and replacing `~1,150+` LOC of raw enum reflection in `cli.cx`, `serde.cx`, and `test.cx` – authoring **zero** new pre-`v0.0.1` `UR-*` upgrade rules per `.agents/AGENTS.md` §2), update `.agents/SYNTAX_WISHLIST.md` §3, and synchronize `corex fmt`, `corex lsp`, and `../vscode-ext-corex`.
3.  **`Phase 11.4c` – Structured `/|` Docstring Micro-Grammar, `DocAst`, Formatter Sorting, `W0xxx` Lints & LSP Hover/Rename (`RDG-27` + `RDG-29` `ADR-29C` → [`docs/research/DR-27.md`](docs/research/DR-27.md), [`DR-29.md`](docs/research/DR-29.md)):**
    -   Implement the zero-copy `DocAst` `@soa` trivia sub-scanner (`: name:`, `=>` [with legacy `->` recovered and auto-fixed by `W0215`], `! Variant:` / `! A.B:`, `?`, `unsafe:`, and `[SymbolPath]` links) with Barrier-1 Early Cutoff, `corex fmt` section ordering + CST parameter auto-sorting + `<= 150`-col `+4`-space hanging indents, and all `10` docstring lint rules (`RuleId 47..56` → **`64 / 64` total rules** in `RuleMask64`: `W0213`–`W0215`, `W0415`–`W0421`).
    -   Implement `corex lsp` tight bulleted hover cards, bit-8 `documentation` semantic tokens, `: `/`=> `/`! ` snippet completion, and bidirectional atomic `F2` rename across code and `/|`, synchronize `../vscode-ext-corex` TextMate `/|` scopes and `.agents/skills/docs/SKILL.md`, and verify zero warnings across `core/` and `stdlib/cx/`.
4.  **`Phase 11.4d` – AI-Agent-Native CLI, Token-Minimal NDJSON Diagnostics, `< 5 ms` `corex doc` & `--llm-guide` (`RDG-28` + `RDG-29`–`RDG-32` → [`docs/research/DR-28.md`](docs/research/DR-28.md)):**
    -   Implement streaming `--format=pretty|ndjson|json|sarif`, `--fix-code`, `--max-errors`, `--explain <code>`, and `test --fuzz-input=<hex>` across `check`, `build`, `test`, and `upgrade` (`E0022`).
    -   Implement `< 5 ms` `corex doc` (`SubcommandId.doc`: accepting `cx/fs.File.open` slash+dot paths, `.cxi`+`.cxd` `mmap` & CST `subtree_size` body-skip, 1-turn inline `T!E` error-variant expansion, `FnRegionSummary` contract footer, `--signatures`, `--search`, `--format=md|json`, `--internal-core`, `E0021`) and raw-DEFLATE `.rodata` `corex doc --llm-guide` (`docs/llm_guide.md` in final post-`DR-32` syntax, `<= 4,096 B` DEFLATE, enforced by all 5 `drift_guard_test` compilation/table gates).
5.  **`Phase 11.4e` – `XulbuX`-Grade `cx.color`, `cx.ansi`, `cx.cli` v2, LSP Color Swatches & Civil `cx.time` (`STD-08` → [`docs/research/stdlib/STD-08.md`](docs/research/stdlib/STD-08.md)):**
    -   Author `stdlib/cx/color.cx` (`4 B` `Color`, Oklab/Oklch, APCA `0.0.98G-4g` + WCAG 2.1 auto-contrast, `0 B` `.rodata` Redmean quantizer) and `stdlib/cx/ansi.cx` (`16 B` `Style` shared with `Phase 13.3` `cx.tui.Cell`, `S` + `Styled[T]`, `132 B` 8-frame `StyleStack`, ANSI-preserving `UAX #29` `wrap`/truncate, `@linear` `Term` guards) in final post-`DR-26`–`DR-32` CoreX syntax.
    -   Upgrade `stdlib/cx/cli.cx` in place (`write_banner` `▄`/`▀`, `write_box` `{hr}`, `write_log`, `Context`/`cx.io`-routed `DECSET 2026` `40 Hz` stdout-intercepting `@linear ProgressBarGuard` & `ThrobberGuard`, POSIX `termios`/`poll` + Win32 `ReadConsoleInputW` `read_key` & prompts, `@cli_command` v2 `comptime` `{cmd}` highlighter + counted `-vvv` + optional-value `NUM?` + cluster-collision-checked `-ng` multi-char short aliases, `< 10 KB` `wasm32` `argv`-only gate), land `cx.str.plural(count: usize, singular: str, /, plural_form: str = ""): PluralDisplay` + optional/keyword-parameter stdlib API consolidations (`SW-034`: `cx.serde.json.to_string(…, *, pretty: bool = false)`, `cx.fs.File.open(…, *, options: OpenOptions = …)`, `cx.test.sim.run(…, *, config: SimConfig = …)`, and `cx.str` `*, ignore_ascii_case: bool = false` helpers), land Neri–Schneider EAF civil calendars + `TZif`/Win32 local offsets + unified RFC 3339/9557/`cx.serde.toml` validation in `stdlib/cx/time.cx`, and add `textDocument/documentColor` & `colorPresentation` to `corex lsp`.
-   **Verification Gate (`11.4a`–`11.4e`):**
    -   100% `zig build test` (`ReleaseSafe`), `corex fmt --check`, `corex check --internal-core --sast-strict --deny-warnings`, 4-tier `--diff-backends` parity, `< 10 KB` freestanding `wasm32` tree-shaking, and `vscode-ext-corex` test/bundle verification at the end of every sub-phase prior to opening `Phase 12.1`.

### Phase 12: Modular Self-Hosting Compiler Rewrite (`compiler/**/*.cx`) & 3-Stage Fixed-Point Bootstrap (`Phase 12.1a`–`12.7b`)

-   **Prerequisite Gate:** All prior phases (`Phase 0`–`Phase 11.4e`, including local IDE support in `Phase 10.5`, surface locks in `Phase 10.6`, `Phase 11.1b`, and `Phase 11.4a`–`11.4e`, and the warning-only style linter in `Phase 11.1c`), `RDG-01`–`RDG-15`, `RDG-17`, `RDG-18`, `RDG-20`–`RDG-32`, `STD-01`–`STD-04`, `STD-08`, and all seven `Pre-v0.0.1` seams (`195 LOC` per [`docs/research/DR-20.md`](docs/research/DR-20.md)) complete.
-   **Zero-Breakage Side-by-Side Rewrite & Modular Decomposition Strategy (`19` Sub-Phases):**
    -   Throughout `Phase 12.1a`–`12.6b`, the verified Stage-0 Zig compiler (`stage0/` → `build/stage0/corex`) remains **100% intact on `main`** side-by-side with the new self-hosted `compiler/**/*.cx` tree, so an in-progress `.cx` compiler change can never break the host toolchain.
    -   To uphold maximum architectural quality and zero rushed shortcuts across ~372K LOC of Stage-0 compiler/tooling logic, `Phase 12` executes across **`19` tightly scoped, independently differential-gated sub-phases** (`~10K–22K` Stage-0 LOC equivalent each), decomposing Stage-0's large files (`type_system.zig`, `mir_sast.zig`, `hir.zig`, `codegen_llvm.zig`, `lsp_server.zig`) into focused `1,000`–`3,500`-LOC `compiler/<subsystem>/*.cx` modules (`1 File = 1 Module` per `DR-30`, maximizing `CompilerDb` `.cxi` Early-Cutoff caching).
    -   `build/stage0/corex` acts simultaneously as the stable host compiler building `compiler/**/*.cx` (`build/stage1/corex`) and as an **automated differential reference oracle** verifying byte-for-byte behavioral parity at the end of every single sub-phase before advancing.
    -   **First-Principles `.cx` Port + Synchronized Oracle Rule (CRITICAL):**
        -   **Behavior-Preserving Optimizations & Cleanups (Direct in `.cx`):** Never transliterate Stage-0 Zig line-by-line into `.cx`. Author every `compiler/**/*.cx` module from first principles using idiomatic CoreX (`@soa`, `bit_field` `Int[W]`, modal casts, `SwissTable`/`SlotMap`, `stdlib/cx/*` reuse, $O(1)$ bitsets/lookup tables, cache-line struct packing, tight scratch-arena `checkpoint`/`restore` lifetimes, and zero retired-syntax shims) whenever observable compiler outputs (`TokenBuffer`, CST/AST, `fmt`, `.cxi`, `TypeLayout`, `MirVm`, diagnostics, and codegen) stay identical.
        -   **Bugs & Soundness Flaws Found in Stage 0 (Fix in Both `stage0` & `stage1`):** Whenever porting uncovers an actual bug, soundness flaw, integer/UTF-8 edge case, or crash in `stage0/*.zig`, **never copy the bug into `.cx` and never silently diverge from the `stage0` oracle** – patch `stage0/*.zig` and implement the fixed logic in `compiler/**/*.cx` together with a deterministic regression test (pausing to ask the user per `.agents/ORCHESTRATION.md` Tier 2/3 if a fix affects language semantics), keeping `stage0 === stage1` parity 100% strict (`0` excused diffs).
    -   The existing C++20 LLVM 20–23 / `lld` static bridge (`corex_llvm.h` / `corex_llvm.cpp`) is linked directly by `compiler/**/*.cx` via Phase 8 `extern "C"` FFI with **zero C++ rewrite**.
    -   Completing self-hosting prior to `Phase 12.8` and `v0.0.1` eliminates maintaining dual Zig + `.cx` compiler codebases across `0.x` releases (`Phase 13.0`–`13.4` are written `1x` in `.cx`), while `Phase 12.7b` commits the portable C99 + `corex1.wasm.zst` bootstrap seed and archives `stage0` before retiring `stage0/`.

#### Phase 12.1a: Foundation Arenas, String Interner, VFS & Diagnostic Engine (`compiler/{mem,vfs,diag}/`)

-   **Deliverables:**
    1.  Author `compiler/mem/` (`BumpArena`, shard-locked `Wyhash(0)` `StringInterner`, and strongly typed 32-bit entity handles `FileId`, `Span`, `SymbolId`, `TokenId`, `CstNodeId`, `AstNodeId`, `HirId`, `MirBlockId`, `MirValueId`, `TypeId`, `ScopeId`, `RegionId`, `DiagId`) and `compiler/vfs/` (`< 16 KiB` arena buffers, `>= 16 KiB` read-only `mmap`, `.cxtree` virtual mounts, and SIMD `LineIndex`).
    2.  Author `compiler/diag/` (`DIAGNOSTIC_CATALOG`, `RuleId` / `RuleMask64`, `--max-errors`-bounded `DiagnosticSink`, `TransactionalPatcher`, and monochrome Unicode + streaming NDJSON/JSON/SARIF `DiagnosticRenderer` powered by `cx.cli` and `cx.ansi`).
-   **Differential Gate (`12.1a`):**
    -   100% byte-for-byte `LineIndex`, `TransactionalPatcher` conflict resolution, and rendered `pretty`/`ndjson`/`json`/`sarif` diagnostic parity between `stage0` and `stage1`.

#### Phase 12.1b: High-Speed `123`-Token DFA Lexer, Trivia & Unicode Tables (`compiler/lexer/`)

-   **Deliverables:**
    1.  Author `compiler/lexer/` (`123`-token non-backtracking DFA `Lexer`, `TokenBuffer` `@soa` storage, lossless `TriviaPiece` streams, closing-quote-dedented multiline strings, nested `f"…"` / `f#"…"#` hole scanning, and `.rodata` UTS #39 confusable + Trojan Source lookup tables).
    2.  Port token-stage diagnostics and style lints (`E01xx`, `W0101`–`W0104`, `W0119`–`W0124`).
-   **Differential Gate (`12.1b`):**
    -   100% byte-for-byte `TokenBuffer`, `TriviaPiece`, and `E01xx`/`W01xx` diagnostic parity between `stage0` and `stage1` across `core/`, `stdlib/cx/`, `tests/`, and 1,000,000 fuzzed inputs (`>= 2 GB/sec` single-core throughput).

#### Phase 12.2a: Lossless CST/AST Arenas & Incremental Pratt/Recursive-Descent Parser (`compiler/{syntax,parser}/`)

-   **Deliverables:**
    1.  Author `compiler/syntax/` (`LosslessCstArena`, `13 B` zero-padding `@soa` `AstArena` + `extra_data`, and lossless source reconstruction).
    2.  Author `compiler/parser/` (fault-tolerant recursive-descent item/type/pattern parser + 14-tier Pratt expression parser, `TokenSet128` recovery anchors, `MAX_PARSE_DEPTH = 512`, semantic holes, and item-boundary `reparseIncremental`, targeting strictly the final `v0.0.1` CoreX grammar with zero Stage-0 retired-syntax baggage).
-   **Differential Gate (`12.2a`):**
    -   Bit-for-bit CST lossless round-tripping, identical `AstArena` trees, and `E02xx` recovery parity between `stage0` and `stage1` across `core/`, `stdlib/cx/`, `tests/`, and Phase 2 fuzz corpora.

#### Phase 12.2b: Structured `DocAst` `/|` Scanner, Formatter (`fmt`) & Clean `0`-Rule `upgrade` Engine (`compiler/{doc_ast,fmt,upgrade}/`)

-   **Deliverables:**
    1.  Author `compiler/doc_ast/` (zero-copy `@soa` `/|` structured docstring sub-scanner and `W0213`–`W0215` CST docstring checks).
    2.  Author `compiler/fmt/` (steerable Wadler–Lindig `DocArena` formatter, 4-tier `use` sorting, horizontal `@attr` packing, and `<= 150`-col `/|` hanging-indent normalization) and `compiler/upgrade.cx` (rule-driven CST/semantic `TransactionalPatcher` framework shipping in `v0.0.1` with a clean `0`-rule baseline ready strictly for post-`v0.0.1` release-to-release evolutions).
-   **Differential Gate (`12.2b`):**
    -   **100% byte-for-byte `corex fmt` output identity** (`stage0 fmt` === `stage1 fmt`), `fmt(fmt(src)) == fmt(src)` idempotency, and clean `0`-rule `stage1 upgrade --check` across `core/`, `stdlib/cx/`, and `compiler/`.

#### Phase 12.3a: Demand-Driven Incremental `CompilerDb`, Fingerprints & `lint_filter` (`compiler/{query_db,lint}/`)

-   **Deliverables:**
    1.  Author `compiler/query_db/` (`Fingerprint128`, 3-tier `Durability`, green/red Early-Cutoff backdating, `ItemTree` signature/body firewall projections, deterministic query-cycle detection, and cooperative LSP cancellation).
    2.  Author `compiler/lint/` (`RuleMask64`, 4-scope Laminar AST + Disjoint Line `SuppressionTable`, `CompiledGlob64` `[[lint.overrides]]`, and `W0002`–`W0004` fulfillment tracking).
-   **Differential Gate (`12.3a`):**
    -   Identical `ItemTree` firewall hashes, Early-Cutoff invalidation traces, and 4-scope `@expect`/`@allow` fulfillment behavior between `stage0` and `stage1`.

#### Phase 12.3b: `1 File = 1 Module` Graph, `use` Resolution & 4-Tier Visibility (`compiler/resolve/`)

-   **Deliverables:**
    1.  Author `compiler/resolve/` (`DR-30` `1 File == 1 Module` VFS discovery, file-top `@cfg(expr);` Early Cutoff, `**/internal/**` directory jailing, dual-axis `/`+`.` `use` resolution, `ScopeArena` / `SymbolTable`, 4-tier `private` < `pub(super)` < `pub(pkg)` < `pub` visibility, and OSA typo suggestions).
    2.  Port resolution-stage lints (`W0103`, `W0204`, `W0216`, `W0217`, `W0404`, `W0406`) and their `TransactionalPatcher` auto-fixes.
-   **Differential Gate (`12.3b`):**
    -   100% identical resolved `DefId` bindings, module graphs, and `E04xx`/`W0216`/`W0217`/`W0404`/`W0406` diagnostics + `--fix` edits between `stage0` and `stage1`.

#### Phase 12.3c: `TypePool`, Target Layout Engine, Generics & `&`/`|` Trait Solver (`compiler/types/{pool,layout,traits}.cx`)

-   **Deliverables:**
    1.  Author `compiler/types/pool.cx` (`14 B` `@soa` `TypeArena` interner, nominal `struct`/`enum`/`bit_field`/`union`/tuple-newtype representations, and `.cxi` `cxi_blake3` interface digests) and `compiler/types/layout.cx` (11-target `TypeLayoutResolver`, niche/tag layout, `@repr`, `@soa`, and auto-width `bit_field` `Int[W]`).
    2.  Author `compiler/types/traits.cx` (Constrained Type Groups, symmetric `&` intersection and `|` union generic bounds, inline associated-type/receiver bounds, multi-target `impl A | B`, `&dyn Trait` vtable validation, and `@derive` synthesis).
-   **Differential Gate (`12.3c`):**
    -   Bit-exact `TypeLayout` sizes, alignments, field/niche offsets, and `.cxi` BLAKE3 digests across all 11 `TargetSpec` triples between `stage0` and `stage1`.

#### Phase 12.3d: Bidirectional Expression, Coercion & Pattern/Exhaustiveness Checker (`compiler/types/{expr,pat}.cx`)

-   **Deliverables:**
    1.  Author `compiler/types/expr.cx` (bidirectional expression type inference, modal casts `as`/`as%`/`as|`/`as?`, MVS parameter modes `&`/`&mut`/`own`/`&out`, `/` & `*` parameter zones, `T!E` `?`/`catch` & `T?` `orelse`, closures, `with context`, `@attribute_schema` validation, and body-scoped `@Type` reflection signatures).
    2.  Author `compiler/types/pat.cx` (Maranget decision-matrix exhaustiveness and usefulness checking, `x := Pat` sub-bindings, `Pat where CondExpr =>` guards, `[h, ..&mid, t]` slice sub-captures, `match &Enum`, and left-to-right bounded `:=` scoping across `f"…"`, `and`, `match`, and argument/initializer lists).
-   **Differential Gate (`12.3d`):**
    -   100% identical inferred expression `TypeId` tables and `E04xx` type/exhaustiveness diagnostics between `stage0` and `stage1` across the entire `compile_fail` and `run_pass` suites.

#### Phase 12.3e: Semantic Idiom & Structured Docstring Lint Engine (`compiler/check/`)

-   **Deliverables:**
    1.  Author `compiler/check/` (all CST, semantic, and `/|` docstring lint rules `W0201`–`W0221`, `W0401`–`W0422` → full `64 / 64` `RuleMask64` catalog parity, plus `<= 2`-pass `apply_check_fixes` convergence).
-   **Differential Gate (`12.3e`):**
    -   100% diagnostic, span, applicability (`Auto` vs. `Unsafe`), and `--fix` convergence parity across all `64` `RuleMask64` rules between `stage0` and `stage1`.

#### Phase 12.4a: `AST → HIR` Canonical Desugaring (`compiler/hir/`)

-   **Deliverables:**
    1.  Author `compiler/hir/` (`18 B` `@soa` `HirNode` store, lowering `f"…"` `FmtArgs`, `?`/`orelse`/`catch`, `is` + `and` pattern chains, bounded `:=` lifetimes, `for` iterators, `subscript`/`yield`, `@constructor`/`@builder`, and operator trait dispatch into canonical `HIR`).
-   **Differential Gate (`12.4a`):**
    -   Structural `HIR` dump and span-mapping parity between `stage0` and `stage1` across `core/`, `stdlib/cx/`, and `compiler/`.

#### Phase 12.4b: Forward Block-Arg SSA `MIR`, `MirVerifier` & `mir_async` Coroutines (`compiler/mir/`)

-   **Deliverables:**
    1.  Author `compiler/mir/` (Braun single-pass forward Block-Argument SSA `MIR` builder, `16 B` `MirInst`, `32 B` `MirBasicBlock`, place projections, `switch_int` decision trees, LIFO `defer`/split-edge `errdefer`, Ghost borrow/storage ops, and mandatory `MirVerifier` `V1`–`V6`).
    2.  Author `compiler/mir/async_lower.cx` (stackless coroutine state-machine and `TaskGroup` nursery lowering, `<= 16 KiB` inline frame enforcement, and `sim_seam` hooks).
-   **Differential Gate (`12.4b`):**
    -   100% `MirVerifier` `V1`–`V6` cleanliness and structural SSA `MIR` parity between `stage0` and `stage1`.

#### Phase 12.4c: Hermetic `MirVm` `comptime` Interpreter, Reflection & OS Shims (`compiler/mir_vm/`)

-   **Deliverables:**
    1.  Author `compiler/mir_vm/` (`64`-bit `RegSlot` interpreter, spatial/temporal `SymbolicPtr` provenance, `--comptime-limit` deterministic fuel, `@type_info`/`@Type`/`@variant_*` reflection intrinsics, `ComptimeStrBuilder`, `RodataPool`, `PureCallMemoCache`, and hermetic `MirVm` stdlib/OS evaluation shims).
-   **Differential Gate (`12.4c`):**
    -   Bit-identical `MirVm` `comptime` evaluation outputs, frozen `.rodata` blobs, and `E05xx` diagnostics between `stage0` and `stage1`.

#### Phase 12.4d: Dual-Mode `MIR` Optimizer (`D1`–`D5`, `R1`–`R6`) & Monomorphizer (`compiler/mir_opt/`)

-   **Deliverables:**
    1.  Author `compiler/mir_opt/` (`--dev` `D1`–`D5` local folding/DCE, `--release` `R1`–`R6` SROA, inlining + `W0501`, GVN, CFG simplification, and `LayoutShapeKey` pointer-shape ICF monomorphizer).
-   **Differential Gate (`12.4d`):**
    -   100% post-optimization `MirVerifier` cleanliness and bit-identical `Pre-Opt MirVm` vs. `Post-Opt MirVm` execution parity across `--dev` and `--release`.

#### Phase 12.5a: Zero-GC Drop Elaboration & RPO Ownership / Backward NLL Verifier (`compiler/sast/{drops,borrow}.cx`)

-   **Deliverables:**
    1.  Author `compiler/sast/drops.cx` (`ElaborateDrops` for `Copy`, `AutoDrop`, `@linear`, `AllocatorHandle` arena destructor elision, `subscript` `yield` vacate guards + `W0329`, `FromBytes`/`IntoBytes`/`@zero_pad`, and 2-slot `Context.scratch[0..2]` exclusivity).
    2.  Author `compiler/sast/borrow.cx` (Pass-2 `MovePathNode` RPO typestate + split-edge `errdefer` `@linear` verification + backward NLL loan tightening: `E0301`–`E0305`, `E0313`, `E0447`, `W0308`, `W0334`–`W0336`).
-   **Differential Gate (`12.5a`):**
    -   Zero false positives and zero false negatives vs. `stage0` across all `compile_fail/memory/` ownership, `@linear`, and borrow-checking suites.

#### Phase 12.5b: Tarjan SCC Escape/Effects/FFI Verifier, Pentagon BCE & Self-SAST Gate (`compiler/sast/{escape,bce}.cx`)

-   **Deliverables:**
    1.  Author `compiler/sast/escape.cx` (Pass-3 Tarjan $O(V + E)$ SCC region/escape analysis, pointer-free `E` provenance stripping, `EffectCapabilityMask` inference + `W0330`/`W0332`/`W0333`, `@max_stack(N)`, `@no_alloc`/`@no_panic`/`@no_block`, FFI `@null_terminated`/`@slice_len`/`@consumes` contracts, and Phase 6 `is_secret`/`trace_sink` seams).
    2.  Author `compiler/sast/bce.cx` (Pass-4 `Intv` + Demand-Sliced Sparse ABCD Pentagon `MAX_SUB_VARS = 256` bounds-check elimination, `E0307`, `W0314`, and `W0413`).
-   **Differential Gate (`12.5b`):**
    -   100% `E03xx`/`W03xx` SAST parity vs. `stage0`, **plus `stage1` SAST-verifies `core/`, `stdlib/cx/`, and its own `compiler/**/*.cx` tree (`corex check --internal-core --sast-strict --deny-warnings compiler/`) with zero errors and zero warnings**.

#### Phase 12.6a: 11-Target `AbiClassifier`, Tier A ISO C99 Emitter (`--ofmt=c`) & Zero-`libclang` C-FFI (`compiler/{codegen_abi,codegen_c,c_ffi}/`)

-   **Deliverables:**
    1.  Author `compiler/codegen_abi/` (all 11 `TargetSpec` triples + `swiftcc`/`swifterror` `cx_result_cc` marshaling) and `compiler/codegen_c/` (deterministic zero-`void*` ISO C99 emitter, `@soa` column lowering, `--dev` GOT + `codegen_dev_seam`, and C compiler driver).
    2.  Author `compiler/c_ffi/` (zero-`libclang` C11/C23 preprocessor/parser `c_frontend.cx` and `c_translate.cx` powering `@c_import` and `corex translate-c`).
-   **Differential Gate (`12.6a`):**
    -   Deterministic C99 emission (`Run 1 == Run 2`), `corex translate-c` output parity, and 100% Tier-A `--ofmt=c` execution parity vs. `stage0` across `core/`, `stdlib/cx/`, and `tests/`.

#### Phase 12.6b: Tier B LLVM 20–23 Backend, Per-Module `.o` Cache, `lld` Linker & 3-Stage Fixed-Point Bootstrap (`compiler/{codegen_llvm,codegen_link}/`)

-   **Deliverables:**
    1.  Author `compiler/codegen_llvm/` (LLVM 20–23 IR emission + direct `extern "C"` linkage to `corex_llvm.{h,cpp}`, MVS `noalias`/Pentagon `!range` metadata, `.data.rel.ro` vtables, `--fuzz` `SanitizerCoverage`, and dual-bounded content-addressed per-module `.cxi` + `.o` object caching in `.corex/cache/obj/` keyed by `(TargetSpec, OptMode, ModuleMirBlake3)` with strict entry-count and byte-size LRU eviction so single-file edits recompile **only** the modified `.cx` module) and `compiler/codegen_link/` (in-process `lld` ELF/Mach-O/COFF/MinGW/Wasm drivers, archive & PE `.def`→`.lib` synthesis, and `UnlinkAndReplace`, yielding `< 1s` warm single-file `corex build`/`test`/`bench -q` turnaround).
    2.  Execute the **3-Stage Self-Hosting Fixed-Point Pipeline** (`build` skill):
        -   `Stage 0` (`build/stage0/corex`, Zig) compiles `compiler/**/*.cx` → produces `build/stage1/corex`.
        -   `Stage 1` (`build/stage1/corex`, CoreX) compiles `compiler/**/*.cx` → produces `build/stage2/corex`.
        -   `Stage 2` (`build/stage2/corex`, CoreX) compiles `compiler/**/*.cx` → produces `build/stage3/corex`.
-   **Verification Gate (`12.6b`):**
    -   **Byte-for-byte SHA-256 identity between `build/stage2/corex` and `build/stage3/corex`** across Linux, macOS, Windows, and `wasm32`, `< 1s` warm single-file incremental `corex test <file.cx>` turnaround via `.corex/cache/obj/` + in-process `lld`, and 100% 4-tier `diff_oracle` parity across the entire repository test corpus.

#### Phase 12.7a: Self-Hosted Package Manager, `< 5 ms` `corex doc` & Unified CLI Router (`compiler/{pkg,doc,cli}/`)

-   **Deliverables:**
    1.  Author `compiler/pkg/` (`manifest.cx`, global CAS `cache.cx`, Bounded-MVS + PubGrub `resolver.cx`, `pkg_conflict_seam`, `pkg_cxi_seam`, `corex.lock` supply-chain capability sandboxing, and automatic non-overwriting `.gitignore` `*` + `CACHEDIR.TAG` stamping across `.corex/`, `build/`, and `target/` directories).
    2.  Author `compiler/doc/` (`< 5 ms` `.cxi`/`.cxd` `mmap` + CST body-skip documentation & embedded raw-DEFLATE `--llm-guide` engine) and `compiler/main.cx` (unified `@cli_command` v2 router across `bench`, `build`, `check`, `doc`, `fmt`, `lsp`, `run`, `test`, `translate-c`, and `upgrade`, strictly enforcing `-x` / `--lower-kebab-case` CLI flags).
-   **Differential Gate (`12.7a`):**
    -   100% CLI flag/output-format parity, `Bounded-MVS` resolution parity, and `< 5 ms` `corex doc` / `corex check --caps` parity between `stage0` and `stage2`.

#### Phase 12.7b: Self-Hosted `corex lsp`, `vscode-ext-corex` Switchover, `corex1.wasm.zst` Seed & `stage0/` Retirement (`compiler/lsp/` & `bootstrap.c`)

-   **Deliverables:**
    1.  Author `compiler/lsp/` (`< 10 ms` P99 incremental LSP 3.17 server over `cx.serde.json`, `semanticTokens/full/delta`, `f"…"` hole & `/|` `DocAst` IntelliSense, bidirectional `F2` rename, `source.fixAll.corex`, and `documentColor` swatches) and switch `../vscode-ext-corex` default discovery to self-hosted `corex`.
    2.  Relocate `corex_llvm.{h,cpp}` into `compiler/llvm_bridge/` and generate the permanent zero-Zig C99 bootstrap seed (`bootstrap.c`, `stage1/wasm2c.c`, `stage1/wasi.c`, `stage1/compiler_rt.c`, and compressed `stage1/corex1.wasm.zst` per [`docs/research/DR-01.md`](docs/research/DR-01.md) §5) so any fresh Linux, macOS, or Windows host with only a C99 compiler (`cc`, `clang`, `gcc`, or `cl.exe`) builds `corex1 → stage2 → stage3` offline with `stage2 === stage3` SHA-256 identity.
    3.  Archive the full pre-retirement Stage-0 Zig history into a local Git bundle (`../corex-stage0-zig-archive.bundle`, kept off the public squashed `main` history per [`docs/LAUNCH.md`](docs/LAUNCH.md) Stage `L4`) and retire `stage0/` + Zig-only build files so `corex-lang/corex` is 100% self-hosted in `.cx`.
-   **Verification Gate (`12.7b`):**
    -   Zero-Zig C99 cold bootstrap (`cc bootstrap.c` → `corex1` → `stage2 === stage3` SHA-256 match), 100% self-hosted `corex test` pass, and 100% green `../vscode-ext-corex` headless LSP test suite against self-hosted `corex lsp`.

### Phase 12.8: Dedicated Pre-`v0.0.1` Exhaustive Per-File `Carbon High` & End-to-End Release Audit (`v0.0.1` Gate)

-   **Prerequisite Gate:** **`Phase 12.7b`** (100% self-hosted `core/`, `stdlib/cx/`, and `compiler/**/*.cx` toolchain with `stage0/` retired and `.cxi` incremental caching live).
-   **Rationale & Sub-Minute Per-File Execution Discipline (`audit` Skill – Mode B):**
    -   Before tagging **`CoreX v0.0.1`**, every single production source file in the repository undergoes an unhurried, line-by-line deep audit with **zero skimming**, followed by cross-cutting system/CLI/bootstrap verification.
    -   **Fast Per-File Inner Loop (`< 5`–`30` seconds per task):** Because self-hosted `corex` caches upstream/downstream `.cxi` module interfaces via `CompilerDb` Early Cutoff, each per-file audit session validates edits in seconds using **only targeted per-file commands** (`corex fmt --check <file.cx>`, `corex check --internal-core --sast-strict --deny-warnings <file.cx>`, `corex test <file.cx>`, and `corex bench -q <file.cx>` when hot paths change) – reserving full 3-stage bootstrap rebuilds, multi-hour fuzz campaigns, and full 100-sample benchmark sweeps strictly for the Layer-B cross-cutting gates below.
-   **Two-Layer Audit Protocol:**
    1.  **Layer A – Per-File `Gemini 4 Carbon High` Deep Audit Ledger (`1` File per Session, Tracked in `.agents/RELEASE_AUDIT.md`):**
        -   Generate `.agents/RELEASE_AUDIT.md` enumerating every single file in topological dependency order across `core/**/*.cx`, `stdlib/cx/**/*.cx`, `compiler/**/*.cx`, `bootstrap.c` / `compiler/llvm_bridge/*`, and `../vscode-ext-corex/src/*` (enforced for 100% file coverage by a drift guard test).
        -   Execute **one dedicated `Gemini 4 Carbon High` session per file** (splitting any file `> 3,500` LOC by section across two sessions) auditing every line for:
            -   **Mathematical Soundness & Edge Cases:** Off-by-one/overflow bugs in span or index arithmetic, UTF-8/UTF-16/WTF-8 & CRLF boundaries, Windows `\\?\`/UNC vs. POSIX vs. `wasm32` paths, error-recovery tombstones, and hard upper bounds on every cache (count **and** byte size) and recursion/loop depth.
            -   **Performance, Compile/Runtime Memory & Binary Footprint:** Struct field alignment/padding packing, `@soa` layout opportunities, $O(1)$ bitsets/lookup tables over linear scans, zero redundant allocations/clones/intermediate slices, tight scratch-arena `checkpoint`/`restore` high-water marks, and dead/cold code removal.
            -   **Simplification & Rule Compliance:** Control-flow simplification, single-use temporary inlining, condition-scoped `:=` / `is` bindings, exact `AGENTS.md` + `docs` skill naming/docstring/comment/`<= 150`-col/divider compliance, and **100% branch + edge-case positive/negative unit test coverage** for every function and error variant in that file.
    2.  **Layer B – Cross-Cutting Unification, Full CLI Matrix & Release Gates (`Phase 12.8-X1`–`12.8-X3`):**
        -   **`Phase 12.8-X1` (Cross-Module De-Duplication, API Consistency & Footprint Trim):** Consolidate any cross-file duplicate helpers flagged during Layer A across `compiler/{fmt,check,upgrade,doc,lsp}/` and `stdlib/cx/*`, audit public `/` & `*` parameter zones and error enums across all `cx.*` modules, regenerate `stage1/corex1.wasm.zst`, and verify the `< 1 MB` compressed toolchain, `< 10 KB` freestanding `wasm32`, `< 1.5 ms` cold-start, and `< 150 MB` per `100K`-LOC peak RSS budgets.
        -   **`Phase 12.8-X2` (100% CLI Subcommand × Flag × Output-Format Matrix):** Exhaustively test every `corex` subcommand (`bench`, `build`, `check`, `doc`, `fmt`, `lsp`, `run`, `test`, `translate-c`, `upgrade`), every `-x` short and `--lower-kebab-case` long option (`--flag=val` and `--flag val`), every `--format` (`pretty`, `ndjson`, `json`, `sarif`, `md`, `table`, `csv`), interactive TTY vs. piped/`NO_COLOR` rendering, `--max-errors`, `--explain`, `--fix`/`--fix-unsafe`, exit codes, and malformed/untrusted input edge cases.
        -   **`Phase 12.8-X3` (Final 4-Tier Differential, Fuzz, Benchmark & Cold-Bootstrap `v0.0.1` Gate):** Execute full 4-tier `--diff-backends` parity (`Pre-Opt MirVm`, `Post-Opt MirVm`, `--ofmt=c`, `LLVM`), deterministic `--sim` seed sweeps, continuous `--fuzz` campaigns, full MAD-filtered C/Rust baseline benchmarks, clean-room C99 cold-bootstrap `stage2 === stage3` SHA-256 verification across Linux, macOS, Windows, and `wasm32`, and full `../vscode-ext-corex` E2E verification to certify **CoreX `v0.0.1`**.

### Phase 13: Post-`v0.0.1` (`0.x` → `v1.0.0` Stable) Self-Hosted Capabilities (Written `1x` in `.cx`)

-   **Prerequisite Gate:** **CoreX `v0.0.1`** self-hosted `.cx` toolchain (`Phase 12.8`), **`RDG-20`** ([`docs/research/DR-20.md`](docs/research/DR-20.md) `Bucket B`), **`RDG-16`** ([`docs/research/DR-16.md`](docs/research/DR-16.md)), **`RDG-19`** ([`docs/research/DR-19.md`](docs/research/DR-19.md)), and the application-layer stdlib specifications **`STD-05`–`STD-07`** ([`docs/research/stdlib/PROMPTS.md`](docs/research/stdlib/PROMPTS.md)) – plus on-demand `DR` specifications for `D-05`, `D-07B`, and `D-10B` as each `0.x` sub-milestone begins (with `corex upgrade` automating any `0.x` spec evolutions on the path to **`v1.0.0`**):
-   **Sub-Milestones (`Phase 13.0` → `Phase 13.4`):**
    1.  **`Phase 13.0` – Self-Hosted Tier C `--dev` Native Emitter & Stateful Live Hot-Reloading (`RDG-09`, `RDG-19`, `DR-20` Audit 3.1 & 3.7):**
        -   Implement the single-pass `x86_64` / `AArch64` native `--dev` backend (`>= 500K` LOC/s), ELF `MappedFile` in-place disk patching, `SIGKILL`-safe macOS `UnlinkAndReplace` Mach-O emission, and cross-OS stateful in-process `corex run --watch` hot-code reloading (preserving `AppState`/`Arena` memory across quiescent `poll_reload()` frames whenever `FieldHash64` is unchanged) **1x in `.cx`**.
    2.  **`Phase 13.1` – `@secret` Constant-Time Crypto, `corex semver-check` & Full Async/HTTP2/TLS 1.3 Stack (`RDG-08`, `RDG-15`, `STD-05`, `DR-20` `D-05` & `D-08`):**
        -   Implement `@secret` branch/cache-index/div taint rejection + LLVM 21+ `llvm.ct.select.*` barriers + volatile `AutoDrop` zeroization (`D-05`), `< 5 ms` `.cxi`-backed `corex semver-check` & capability-escalation `publish` gating (`D-08`), and full multi-core thread-per-core `io_uring` / `IOCP` / `kqueue` `cx.async` reactors, HTTP/2 + HPACK, WebSocket, and pure-`.cx` `@secret`-verified TLS 1.3 (`STD-05`).
    3.  **`Phase 13.2` – MaxSAT Conflict Quick-Apply, `FlightRecorder`, `@fbip` Fusion & `@must_vectorize` (`RDG-16`, `RDG-19`, `DR-20` `D-06B` & `D-09`):**
        -   Implement `DR-16` counterfactual MCS/MaxSAT conflict-solution synthesis & comment-preserving `corex.toml` TTY/CLI/LSP quick-apply, `< 5 ns` lock-free `cx.FlightRecorder` + SFrame/Async Compact Unwind + hardware PMU `bench` (`D-06B`), static MVS `MIR` `R7` drop-allocation fusion (`@fbip`, `D-09`), and delayed-unroll `@must_vectorize` SIMD loop contracts.
    4.  **`Phase 13.3` – SMT IR Translation Validation, Full `translate-c`, 120fps `cx.tui` & VOPR Cluster Sim (`RDG-10`, `RDG-15`, `STD-06`, `RDG-19`, `DR-20` `D-07B`):**
        -   Implement `corex verify-ir` bounded SMT-LIB2 (`Z3`/`Bitwuzla`) validation for `MIR` passes (`D-07B`), full C function-body/macro `corex translate-c`, the 120fps `DECSET 2026` `cx.tui` engine (`STD-06`), and TigerBeetle VOPR-style two-phase (*Safety* → *Frozen-Liveness*) multi-node network/crash-consistency simulation.
    5.  **`Phase 13.4` – Direct `.cx` `@gpu_kernel` (`MIR → SPIR-V/WGSL`) & Cross-OS GPUI-Style `cx.ui` (`RDG-15`, `STD-07`, `DR-20` `D-10B`):**
        -   Compile MVS non-aliasing `#soa[]T` `@no_alloc @no_panic` kernels and SDF UI shaders directly from `MIR` to Vulkan `SPIR-V` and WebGPU `WGSL` with static uniformity verification (`D-10B`), powering the full hardware-accelerated desktop (`Metal` / `DirectX` / `Vulkan`) + `< 3 KB` `wasm32` `cx.ui` framework (`STD-07`) with native `AccessKit` accessibility.
-   **Verification Gate:**
    -   100% test, differential, SMT `verify-ir`, `--sim` VOPR liveness, and cross-platform `run --watch` stress verification across every `0.x` sub-milestone prior to freezing the **`CoreX v1.0.0`** stable specification.
