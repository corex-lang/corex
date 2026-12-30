# CoreX Advantages & Language Comparison Catalog

This document is the canonical Single Source of Truth (SSOT) cataloging **CoreX's concrete technical, safety, performance, tooling, and ergonomic advantages** over existing mainstream languages (**C**, **C++**, **Rust**, **Zig**, **Go**, and **Python**).

It serves two roles:

1.  **Engineering Source Pool for `corex-lang/website`:** Landing-page comparison tabs, interactive WASM playground presets, migration cheat sheets, and launch write-ups pull their strongest claims and side-by-side code directly from this catalog.
2.  **Living Capability Ledger:** Whenever a phase adds or upgrades a language feature, static analysis pass, CLI capability, or runtime guarantee, update this document (and flip milestone tags from `[Phase 8–12]` / `[Phase 13]` to `[Live]`) so website copy always reflects exact shipped behavior without exaggeration.

---

## 1. CoreX in One Sentence

**CoreX delivers C/Zig runtime speed and `< 1 MB` binary/toolchain minimalism, Rust-grade compile-time memory and bounds safety without `'a` lifetime annotations, and Python/Swift-grade readability and micro-ergonomics – in a single zero-GC, zero-legacy toolchain.**

---

## 2. Cross-Language Capability Matrix

Status legend inside CoreX cells: **`[Live]`** = implemented and verified in `stage0/` + `core/` + `stdlib/cx/` + `vscode-ext-corex` (`Phases 0–11.4h`); **`[v0.0.1]`** = scheduled in `Phase 12` prior to initial release; **`[0.x]`** = scheduled in `Phase 13.0–13.4` prior to `v1.0.0`.

| Dimension | CoreX | Rust | Zig | C23 / C++23 | Go | Python |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **Memory Safety Without GC** | **Yes** (`Copy` / `AutoDrop` / `@linear` MVS + MIR SAST) `[Live]` | **Yes** (Borrow checker) | Manual (debug checks only) | Manual / partial RAII (UB-prone) | GC-managed | GC + refcount |
| **Lifetime Annotation Burden** | **Zero** (interprocedural Tarjan SCC inference) `[Live]` | High (`'a`, `'b`, HRTB `for<'a>`, Pin) | None (unchecked pointers) | None (unchecked pointers/refs) | None (heap escape + GC) | None (GC) |
| **Compile-Time Bounds-Check Elimination** | **Built-in Pentagon + `Intv` proof engine (`E0307` on static OOB)** `[Live]` | Relies on LLVM optimizer; runtime panic otherwise | Runtime check in Safe modes; UB in Fast | Unchecked (silent OOB UB) | Partial; runtime panic otherwise | Runtime `IndexError` |
| **Must-Consume Linear Types (`@linear`)** | **Native** (`E0304` across all normal/error/`defer` paths) `[Live]` | Workarounds only (`#[must_use]` allows `let _ = x; drop`) | No | No | No | No |
| **Static `@no_alloc` / `@no_panic` / `@no_block` / `@max_stack(N)` Proofs** | **Built-in call-graph verifier + counterexample trace (`E0316`, `E0320`–`E0322`)** `[Live]` | External hacks (`no_std` / symbol linker tricks) | Partial / manual | No | No | No |
| **Supply-Chain Capability Sandboxing** | **Lockfile-enforced (`fs`, `net`, `process`, `env`, `ffi`, `unsafe_op` per pkg)** `[Live]` | None (`build.rs` / proc-macros run arbitrary code) | Build runner sandboxing partial | None | None | None (`setup.py` / arbitrary imports) |
| **Error Handling ABI** | **`T!E` zero-branch register return (`swiftcc` + `swifterror`)** `[Live]` | Stack/register `Result<T, E>` enum | Error union `E!T` | Exceptions (slow unwind) or `errno` | Multi-return `(T, error)` + `if err != nil` | Exceptions |
| **Zero-Alloc Formatted Panics & Strings** | **Plain `"…"` (`str`) + `f"{x=}"` / `f#"…"#` + stack `FmtArgs` (`0` heap allocs)** `[Live]` | `format_args!` (verbose macros, separate `{:?}`/`{}`) | `std.fmt` comptime format strings | `printf` (unsafe) / `std::format` (heavy) | `fmt.Sprintf` (heap/reflection) | `f"{x=}"` (heap-allocated) |
| **C Header Interop (`@c_import`)** | **Built-in zero-`libclang` C11/C23 translator + FFI SAST contracts** `[Live]` | External `bindgen` + `libclang` + `unsafe` everywhere | Built-in `@cImport` (bundles heavy `libclang`) | Native | `cgo` (high call overhead) | `ctypes` / `cffi` (runtime overhead) |
| **Zero-SDK Cross-Compilation & Wasm** | **11 targets + embedded `lld` + `.def`→`.lib` + `< 10 KB` `.wasm`** `[Live]` | Needs target linkers / MSVC SDK / `wasm-bindgen` | Built-in (`~45–50 MB` compiler archive) | Per-target cross-SDKs & sysroots | Built-in (`2–10 MB+` `.wasm` / binaries) | Interpreter / heavy bundlers |
| **Structured Concurrency & Frame Caps** | **`<= 16 KiB` stackless `async`/`await` + `@linear` `TaskGroup` (`E0309`, `E0317`)** `[Live]` | Unstructured `tokio::spawn` + `Pin<&mut Self>` + `'static` | Rebuilding `Io` interface (no `async`/`await`) | `std::coroutine` (heap HALO lottery, no race proofs) | Unstructured goroutines (GC + data races) | `asyncio` (slow, unverified cancellation) |
| **Compile-Time Execution (`comptime`)** | **Hermetic `MirVm` + body-scoped `@Type` & zero-`unsafe` `@variant_*` reflection** `[Live]` | Restricted `const fn` + slow proc-macros | Unrestricted `comptime` (no fuel/sandbox cap; `@Type` removed in 0.16) | `constexpr` / template metaprogramming | None (`go generate`) | Import-time execution |
| **Modal Casts & Pointer Provenance** | **Lossless `as` (`E0451`), modular `as%`, clamping `as\|`, checked `as?` + `.with_addr`/`.cast` & `@bit_cast`** `[Live]` | Monolithic `as` (silent `CWE-195`/`CWE-197` truncation & provenance loss) | Verbose `@as(T, @truncate(x))` + runtime `@intCast` traps | Unchecked `(T)x` / verbose `static_cast<T>(x)` | Unchecked `T(x)` (silent truncation & float UB) | Dynamic `int(x)` / `float(x)` |
| **Built-In Deterministic `--sim` & `--fuzz`** | **First-class `test` / `bench` + `--sim --seed` + `--fuzz` + internal shrinker** `[Live]` | External crates (`cargo-fuzz`, `loom`, `turmoil`) | `std.testing.fuzz` (no virtual-time sim) | External (`libFuzzer`, custom harnesses) | `go test -fuzz` (no deterministic sim) | `hypothesis` / `atheris` |
| **Installed Toolchain Footprint** | **`< 1 MB` self-hosted binary + tree-shaken `cx.*` stdlib** `[v0.0.1]` | `~800 MB–1.5 GB` (`rustup` + `rustc` + `cargo` + std rlibs) | `~45–50 MB` compressed (`libclang`/C++ headers) | `~500 MB–2 GB` (Clang/GCC/MSVC SDKs) | `~70–150 MB` | `~50–120 MB` |
| **Dev Rebuild & Stateful Hot-Reload** | **Incremental `CompilerDb` + `< 10 ms` `corex lsp` `[Live]` + `< 5 ms` `--watch` `[0.x]`** | Slow (`cargo check` / `rust-analyzer` RAM bloat) | Fast incremental builds under active work | Slow header reparsing / `clangd` index lag | Fast (`go build` / `gopls`) | Instant startup, slow runtime |
| **Module Discovery & Import Hygiene** | **Strict `1 File == 1 Module` (`0` `mod` files) + `/` module / `.` symbol / `& .` dual `use` (`0` `*` globs, `{…}` iff `>= 2`) + `internal/` jailing** `[Live]` | `mod foo;` double-bookkeeping + `mod.rs` + `*` globs | `@import("path.zig")` strings (no visibility jailing) | `#include` textual re-parsing / unfinished C++20 `module` | Flat multi-file dir packages (`readdir`, no sub-visibility) | Runtime `sys.path` + `__init__.py` + `import *` |
| **Columnar `@soa` Data Layout** | **First-class `@soa Vec[T]` & `&[mut] @soa [T]` slices (`0` macro boilerplate)** `[Live]` | External proc-macro crates (`soa_derive`) | `std.MultiArrayList(T)` (verbose field/slice APIs) | Manual parallel pointer arrays | Manual struct-of-slices | `numpy` / `polars` (FFI/heap boundary) |
| **Compiler-Integrated Linter & Hygiene** | **64 warning-only `W0xxx` rules (`40` `Auto` + `7` `Unsafe` fixes + verified `/\|` doc contracts + self-cleaning `@expect`)** `[Live]` | Separate `clippy` pass (`#[allow]` rots unless `#[expect]`) | Minimal compiler warnings (no built-in linter) | External `clang-tidy` (slow AST reparse, noisy `#pragma`s) | `go vet` + external `golangci-lint` | External `ruff` / `pylint` (`# noqa` drift) |
| **AI-Agent CLI, `< 5 ms` `corex doc` & `--llm-guide`** | **`150–400 B` NDJSON/SARIF (`wit` + `fixes` + `--fix-code`) + `--explain` + `< 5 ms` `corex doc` (inline `T!E` + contracts) + `< 4 KiB` `--llm-guide`** `[Live]` | Multi-KB `rustc --message-format=json`; HTML-only `cargo doc` | Plain stderr; local browser `zig std` server | Unstructured stderr; external `doxygen` / `clangd` | Plain `go doc` (no verified contracts or structured fixes) | Runtime `pydoc` (no static contracts or machine fixes) |
| **Legacy Syntax Baggage** | **Zero** (`corex fmt` + `corex upgrade` 4-tier layout/token/CST/type rewriter) `[Live]` | Editions accumulate (`2015`–`2024`, async/pin tech debt) | Pre-1.0 churn (manual upgrades) | 40+ years of legacy footguns | Minimal (`gofmt` / `go fix`) | Python 2→3 scars, typing legacy |

---

## 3. CoreX's Signature Innovations (What Sets CoreX Apart Globally)

### 3.1 Zero-Annotation Memory Safety + True `@linear` Obligations (`[Live]`)

-   **Three-Tier Ownership (`Copy`, `AutoDrop`, `@linear`) & Split-Edge `errdefer` (`ADR-26E`):** Values are `Copy` when bitwise trivial, `AutoDrop` when owning heap/OS resources with deterministic scope-exit cleanup, or `@linear` when silent dropping is itself a bug (e.g., uncommitted database transactions, active `TaskHandle[T]`s, capability tokens, hardware DMA leases). Split-edge `errdefer` CFG lowering discharges `@linear` obligations strictly along `.Err` / `.None` unwind edges while catching post-consumption double-frees (`E0302`) and unreachable `errdefer` blocks (`W0336`) statically with zero runtime drop flags.
-   **Ownership-Transparent Call Sites (`ADR-22B`):** Signatures and call sites agree visually without hidden C++ copies or Rust lifetime puzzles:
    -   `x: T` (requires `T: Copy`; callee-mutable via `var x: T`),
    -   `x: &T` / `x: &mut T` (shared or exclusive borrow; call sites pass `&x` / `&mut x`),
    -   `x: own T` (explicit ownership transfer; call sites write `own x`, emitting `E0420` with auto-fix if omitted on named variables),
    -   `x: &out T` (write-only uninitialized out-parameter verified definitely initialized before return via `E0422`, eliminating redundant zeroing of large buffers).
-   **Zero Lifetime Parameters:** Interprocedural region and escape summaries (`FnRegionSummary`, `40 B`) are inferred bottom-up across Tarjan strongly connected components. Users never write `'a`, `'b`, or `<'ctx>` on structs or functions.

### 3.2 Compile-Time Bounds Proofs & `$` End-Relative Indexing (`[Live]`)

-   CoreX runs a linear-time `Intv` interval pass paired with a Demand-Sliced Sparse ABCD **Pentagon** relational solver (`< 1.5 MB` scratch cap) directly on `MIR`.
-   Provably out-of-bounds accesses fail **at compile time** (`E0307`) rather than crashing in production, while provably in-bounds loops and backward slice indexing (`buf[$ - 1]`, `buf[1..$ - 1]`) have their runtime bounds checks **statically eliminated** and export LLVM `!range` metadata for auto-vectorization.

### 3.3 Call-Graph Capability Inference, Hard Real-Time Contracts & Supply-Chain Sandboxing (`[Live]`)

-   Every function automatically receives a compiler-inferred 16-bit `EffectCapabilityMask` (`fs`, `net`, `env`, `process`, `ffi`, `unsafe_op`, `alloc`, `may_panic`) and stack-frame summary (`own_frame_bytes`, `max_subtree_bytes`).
-   Annotating an audio callback, interrupt handler, kernel path, or parser hot loop with `@no_alloc`, `@no_panic`, `@no_block`, or `@max_stack(4096)` statically proves the entire transitive call graph obeys that contract – emitting the **shortest violating call-chain witness** (`E0316`, `E0320`–`E0322`) when violated.
-   `corex.toml` (`allow_caps`, `default_dep_policy = "zero_trust"`) and `corex.lock` (`max_caps`, `cxi_blake3`) enforce compile-time supply-chain sandboxing across every dependency, `impl Drop` destructor, inactive `@cfg` branch, and `.cxtree`-jailed `@embed_bytes` / `@c_import` asset (`E0324`, `E0326`, `E0327`, `W0330`) – rejecting capability escalation or transitive capability laundering **at compile time** before a single test runs.

### 3.4 Zero-Branch `T!E` Error Handling & `@derive(From)` (`[Live]`)

-   `T!E` (`Result[T, E]`) and `T?` (`Option[T]`) compose naturally via 4-tier right-recursive precedence (`*u8?` = optional pointer; `&[u8]!IoError` = fallible byte-slice borrow).
-   On native targets (`x86_64`, `aarch64`), `cx_result_cc` lowers `T!E` onto `swiftcc` + `swifterror` dedicated error registers (`R12` / `X21`), turning the happy path of `expr?` into a single register test with zero stack-spill overhead and zero C++ DWARF unwind tables.
-   `@derive(From)` on an error `enum` automatically synthesizes unambiguous `FromError` conversions for single-field variants (`E0427` on ambiguity), eliminating Rust's repetitive `impl From<IoError> for AppError` boilerplate.

### 3.5 Symmetric Generic Lattice Bounds, Modal Casts, Nominal Newtypes & Zero-`unsafe` Sum-Type Reflection (`[Live]`)

-   Instead of C++ template duck-typing walls or asymmetric Rust trait bounds + trailing `where` clauses, CoreX unifies generic constraints onto symmetric Boolean **`&`** (intersection) and **`|`** (union) operators with inline associated-type and receiver bounds (`[K: Equatable & Hash, D: str | &[u8], I: Iterator[Item = T]]`), provides 13 built-in $O(1)$ bitmask **Constrained Type Groups** (`Number`, `Integer`, `Signed`, `Unsigned`, `Float`, `Scalar`, `Bytes`, `Equatable`, `Comparable`, `Copy`, `FromBytes`, `IntoBytes`, `TrivialDrop`), and locks explicit **`&dyn Trait`** / **`OwnPtr[dyn (Read & Write)]`** as the sole existential syntax (`ADR-31B`, `E0256`, `E0454`).
-   **Modal Type Conversion Algebra & Pointer Provenance (`ADR-31A`):** Bare **`x as T`** is restricted strictly to compile-time-proven portable lossless widening across all 32/64-bit targets (`E0451` on any truncation, sign loss, float mantissa loss, or `wasm32` `usize` narrowing); **`x as% T`** marks explicit modular bit truncation, same-width sign reinterpretation, or lossy IEEE-754 float rounding (blocking narrow-signed → wider-unsigned `CWE-195` traps); **`x as| T`** performs branchless `[T.MIN, T.MAX]` clamping and `NaN -> 0` float-to-integer saturation; **`x as? T`** returns range- and discriminant-checked `T?` (including `Int as? BackedEnum`); and raw pointer retyping/address math uses provenance-preserving **`ptr.cast[U]()`**, **`ptr.cast_mut()`**, **`ptr.addr()`**, **`ptr.with_addr(u)`**, **`(*T).from_addr(u)`**, and **`@bit_cast[T](x)`** (`E0452`, `W0218`).
-   **Nominal Tuple-Struct Newtypes, Auto-Width `bit_field` `Int[W]` & Body-Scoped `@Type` Reflection (`ADR-31C`, `ADR-26C`):** `@repr(transparent) pub struct UserId(u64);` isolates units and IDs at zero runtime cost with `.0` projection and full 4-tier visibility encapsulation (paired with checked tuple-struct constructors, Pentagon Pass-4 interval tracking, and auto-width `bit_field` sub-width specifiers `u8[7]` + `_: 3 = 0` constant padding, `E0453`, `W0422`), `@secret` enforces volatile key zeroization and `Debug` redaction (`[Live]`, with constant-time taint discipline in `[0.x]`), and body-scoped **`@Type(const MetaTypeId)`** (`E0444` Signature Firewall) + **`@variant_{tag,init,field,extract}`** (`E0523`) enable 100% zero-`unsafe` sum-type reflection across niche-optimized, `@linear`, and `@repr(C)` enums.

### 3.6 Python-Grade Ergonomics With Zero Runtime Cost (`[Live]`)

CoreX systematically adopts the highest-leverage ergonomic wins from Python, Swift, and modern ML languages – redesigned to compile to 100% static, zero-allocation machine code:

-   **Flow-Sensitive `is` / `is not` & Strict Left-to-Right Bounded `:=` (`SE-01`, `SE-02`, `SW-035`):** `if (pkt := next_packet()) is .Some(header) and header.tag == 1 { … }` binds and narrows types in strict written left-to-right order across `if`/`while` conditions, standalone positive `and` chains, `match (x := expr) { … }` headers, `f"…"` holes (`{x := expr}`), and call/initializer lists – with zero outer-scope leakage and automatic reverse-LIFO `AutoDrop` cleanup (`E0304` on unconsumed `@linear`).
-   **Universal `: ReturnType`, `=>` Expression Functions, Explicit Braced `return`, `/` / `*` Parameter Zones & Compact `=` Call Punning (`SE-07`, `SE-11`, `DR-26`, `DR-29`, `DR-34`, `SW-033`):** Every declaration, callable type (`fn(A): B`, `|A|: B`), and typed closure (`|x: i32|: i32 => x + 1`) uses one uniform `: ReturnType` sigil (retiring `->`), single-expression value functions write `pub fn len(&self): usize => self.count;`, braced `{ … }` non-`unit` functions state explicit `return expr;`, and `pub fn open(path: str, /, *, read: bool = true, create: bool = false): File!IoError` pairs compact `=` keyword arguments with postfix `key=` same-name punning (`open("a.txt", read=true)`, `panic_at(msg, fatal=true, loc=)`; reserving `:` strictly for types and `{ field: val }` records while inferring `[T; _]` / `[0_u8; _]` fixed-array lengths locally).
-   **`1 File == 1 Module` Topology, Inline `[pub] mod Name { … }` Sub-Namespaces, Spaced `& .` Dual `use` & Universal Single-Symbol Unwrapping (`DR-30`, `DR-33`, `SW-047`):** Every `.cx` file is automatically a module (`0` out-of-line `mod foo;` files, `0` `mod.cx` / `index.cx` barrels, file-top `@cfg(expr);` Early-Cutoff OS pruning, and file-local `[pub] mod Name { … }` lexical sub-namespaces eliminating dummy ZST structs). Header-only `use` separates filesystem/package navigation (`/`, `./`, `../`, `pkg/`) from in-module symbol projection (`.`), supports selective `@attribute_schema` imports (`use cx/cli.{cli_command, arg, flag};`), binds both a module namespace and direct symbols in one statement via spaced `& .` (`use cx/fs & .{BufReader, File};`, `use ./fs as vfs & .FsError;`, retiring `as fs.{…}`, `{self}`, and `*` globs), wraps projections in `{…}` strictly when `arity >= 2` (`use cx/http.StatusCode.Ok;`), and enforces `**/internal/**` directory jailing (`E0025`, `E0252`–`E0254`, `W0202`, `W0216`–`W0217`, `W0404`).
-   **Plain `"…"` Literals, Explicit `f"{expr=}"` / `f#"…"#` Formatting & `"<newline> … "` Multiline Strings (`SE-12`, `SE-13`, `DR-24`):** Unprefixed `"…"` is 100% plain `Copy` `str` (so JSON, SQL, regexes, and C codegen need zero `{{`/`}}` escaping), while `f"state: {count=}, {mask=:#010x}"` and `#`-guarded `f#"…"#` compile format specs into 8-byte `FmtSpec` descriptors (`0` heap allocations when passed to `FmtArgs` sinks like `@panic(f"bad {code=:#06x}")` or `Writer.print`). Any string form spans multiple dedented lines simply by following its opening `"` with a newline (`"<newline> … "`), retiring `"""` clutter.
-   **Fat-Arrow `if cond => a else b`, Consolidated `@repr` / `@link` & Verified `/#` / `/|` Contract Docstrings (`DR-24`, `DR-27`, `DR-29`, `DR-34`):** Condition-first `if cond => a else b` supports full `SE-01` `is` and `SE-02` `:=` narrowing without `{ }` noise; `@repr(C, packed=true, align=64, zero_pad=true)` and `@link(name="…", section="…")` pack horizontally on one `<= 100`-column line while solving Rust's `packed` + `align` conflict (`E0587`); and `/#` (module) + `/|` (item) + `//` (comment) pair zero-copy `@soa` `DocAst` operator-mirrored contract sigils (`: name:`, `=`, `! Variant:`, `?`, `unsafe:`, `[SymbolPath]`, `+2`-space `/|   ` continuations) with `corex fmt` signature-order auto-sorting and `W0213`–`W0215` / `W0415`–`W0421` verification (`0` body/MIR rebuilds on doc edits via Barrier-1 Early Cutoff).
-   **Zero-Call MVS `subscript` Accessors & First-Class `@soa` Views (`SE-21`, `DR-31`):** `pub subscript(row: usize, col: usize): T { & => …, &mut => &mut … }` (plus braced `& { … yield …; }` / `&mut { … yield &mut …; }` virtual projections) compiles multi-dimensional indexing (`grid[r, c] += 1`) directly into inlined pointer projections with SAST post-`yield` writeback safety, while `@soa Vec[T]` and `&[mut] @soa [T]` transpose structs into contiguous SIMD-friendly columns with zero proc-macro boilerplate.
-   **`@constructor` & `@builder` Trailing Blocks (`SE-22`):** Enables SwiftUI/Kotlin-clean declarative DSLs (`Row(gap=8) { Button("Save"); }`) that desugar to flat sequential `&mut Scope` calls with zero vtables or temporary VDOM heap trees.
-   **Symmetric `^label` Jumps, `^fsm match` State Machines, Scoped `with` / `for … in own?` Context Managers & Unified Pattern Ergonomics (`SE-23`, `DR-32`, `SW-050`):** `^fsm match state { .Idle => continue ^fsm .Header, … }`, `with file := (root / "in.cx").open()?, mut out := stdout_locked() { … }`, and `for entry in own? root.rglob("*.cx")? { … }` pair symmetric byte-adjacent `^label` anchors with reverse-LIFO lexical `@linear` `Scoped` finalization (across normal exit, `break`, `return`, and `?`), multi-level nested Maranget `match` exhaustiveness, `whole := [0x43, ..&body, crc]` sub-pattern & borrowed slice-rest bindings, `Pat where cond =>` match guards, and braceless `defer handle.close();` cleanup.
-   **Simultaneous Tuple Swaps, Multi-Target `impl` & Explicit Overflow Assignments (`SE-14`, `SE-15`, `DR-26`):** `(left, right) = (right, left);` executes in 3 interference-free phases, `Config { port: 8080, ..base_cfg }` and `Packet { header: h, ..own prev_pkt }` enforce MVS partial-move and `@linear` leak laws statically, `impl Trait for u8 | u16 | u32 | u64` eliminates macro repetition, and `+%=` / `-%=` / `*%=` / `+|=` / `-|=` / `*|=` make wrapping and saturating updates explicit in place.
-   **Unified `pathlib`-Grade `Path` / `PathBuf` & Zero-LUT `PURE` Batteries (`STD-09`):** `@constructor Path` (`16 B` `Copy`, `8 B` on `wasm32`) and `24 B` inline-SSO `PathBuf` (`<= 23 B` inline with `0` heap allocations) unify cross-OS path construction onto sealed `Path("a") / "b"` (folding temporary rvalue chains in place) and `buf /= "c.cx"` (`E0405` quick-fix on `str / str`), split `100% PURE` Tier-2 `cx/path` (including `CWE-22` `join_beneath` and `64 B` 2-level Russ Cox `O(|P| + |S|)` non-backtracking `CompiledGlob`) from Tier-3 `FS`/`ENV` `cx/fs` (`16 B` `PathInfo` `walk`, `remove_tree`, `Path.which`, and `32 B` `@linear` `TempDir` / `TempFile`), and pair with `0 B`-LUT constant-time `cx/encoding` (`Hex` & `RFC 4648` §3.5 `Base64`), Histogram + Myers `cx/diff`, and `48 B` zero-copy `RFC 3986` / `8089` `cx/uri`.

### 3.7 Zero-`libclang` C11/C23 Interop, FFI SAST Contracts & 11-Target Cross-Compilation (`[Live]`)

-   **In-House C11/C23 Translator (`corex translate-c` & `@c_import`):** Preprocesses and translates C11/C23 headers directly into canonical `.cx` without bundling `libclang`, lowering `MSVC` vs. `SysV` / `AAPCS64` / `Wasm32` C bitfields into byte-exact `Prune-06` storage wrappers.
-   **Declarative FFI SAST Contracts & `static_mut_refs`-Safe Foreign Globals (`DR-10`, `ADR-31D`):** `@null_terminated` (`E0308`), `@owned_by_caller` / `@free_with` / `@consumes` (`E0310`), `@may_be_null` / `@non_null` (`E0311`), `@slice_len` / `@byte_len` (`E0312` / `E0307` Pentagon proofs), `@escapes` (`E0306`), and `extern "C" { [@trusted] let a: T; var b: T; }` (where mutable `extern var` bans `@trusted` and MVS `&`/`&mut` borrows via `E0455` to eliminate `static_mut_refs` aliasing UB) turn unsafe C boundaries into compile-time-verified contracts.
-   **SDK-Less 11-Target Linking & `< 10 KB` Freestanding `wasm32`:** Emits Linux (`gnu`/`musl`), macOS (`x86_64`/`aarch64`), Windows (`msvc`/`gnu` with programmatic PE/COFF `.def` → Short-Import `.lib` synthesis), `wasm32-unknown-wasi`, and `< 10 KB` `wasm32-unknown-freestanding` artifacts with deterministic `K_GNU`/`K_BSD`/`K_COFF` archives.

### 3.8 `Pin`-Free `16 KiB` Stackless `async`/`await`, `@linear` `TaskGroup`, `4 B` OS Futexes & Zero-`libssl` Verified HTTPS (`[Live]`)

-   **Zero-Heap-Per-Await State Machines (`E0317`):** `async fn` and `async` blocks lower into liveness-colored stackless frames with `FramePinned` interior-borrow stability (no `Pin<&mut Self>` boilerplate) and a static `<= 16 KiB` inline frame cap (`E0317`).
-   **Lexical `@linear` `cx.async.task_group` Nurseries & `Fix-08B` Quarantine Reaping (`E0309`, `E0322`):** Spawned `TaskHandle[T]` values are `@linear` obligations (`E0304` if forgotten on normal exit, automatically canceled and reaped across `64 B` `InFlightOpSlot` + `CompletionReaper` barriers on `?` error or `with_timeout`), SAST proves concurrent borrow exclusivity, `Send`/`Sync`/`@thread_local` safety (`E0309`), and `@no_block` freedom from `cx.sync` `4 B` `AtomicU32` OS-futex locks (`E0322`), and `SimReactor` executes deterministic virtual-clock replay with zero OS syscalls.
-   **Zero-`libssl` Pure-`.cx` TLS 1.3, `Span16` HTTP/1.1 & `<= 1,856 B` `BaoVerifier` (`STD-03`):** `cx.crypto`, `cx.net`, and `cx.http` deliver `Simd[u32, 4]`/`Simd[u32, 8]` (`@simd_shuffle` / `@simd_rotl` / `@simd_rotr`) `BLAKE3` (`48 B` `.rodata`), iterative `<= 1,856 B` (`1.77 KiB`) `.obao` `BaoVerifier`, strict FIPS 186-5 `Ed25519`, RFC 9162 `Merkle` proofs, `CompilerDb`-identical `Wyhash` v4.3 `Fingerprint128`, pure-`.cx` TLS 1.3 (`X25519` + `P-256` HRR, `ChaCha20-Poly1305` + `AES-128-GCM`, native OS root loader), and `Span16` HTTP/1.1 streaming `fetch_blake3_verified` / `fetch_bao_verified` across static Linux `musl`, macOS, and Windows.

### 3.9 Built-In `< 10 ms` Language Server, Capability Auditor & Zero-Legacy Migration Suite (`[Live]`)

-   **Sub-Millisecond `corex lsp` Over `CompilerDb` (`DR-12`, `DR-17`, `DR-27`, `DR-33`, `DR-34`, `STD-08`, `Phase 11.4h`):** Built directly into the single `corex` binary with zero external daemons, delivering `< 10 ms` P99 keystroke-to-diagnostic, full `@attribute(key=…)` schema-field & 63-built-in-attribute key/atom hover/definition/completion/`F2` rename, func-cyan semantic tokens across all 90 callable `@intrinsic`s and custom method-backed operators (`/`, `/=`, `|`, `|=`, `[]`), dual hover + sound `F2` rename expansion/contraction (`loc=` ↔ `loc=new_local` / `new_param=loc`) on `DR-34` call punning, `_ = N_usize` inferred-length hover on `[T; _]`, `DiagnosticTag.Unnecessary` + `unusedRanges` fading on `W0401` unreachable statements after `: never` calls / `return` / `break` / `continue`, context-aware `/|` contract snippet completion (`: `, `= `, `! `), semantic-token delta (with bit-8 `documentation` + MVS parameter/link overlays and quiet `use`/`=` punctuation), native `textDocument/documentColor` & `textDocument/colorPresentation` inline color swatches across all 13 `cx/color` + `cx/ansi` constructors (including inside `f"…"` holes), `use ./fs & .FsError;` auto-import merging, and structured ` · ` hover cards combining `**Type Parameters**` / `**Parameters**` / `**Returns**` / `**Errors**` / `**None**` / `**Safety**` sections above `DR-17` inferred capabilities (`[fs, net, unsafe_op]` or `none (pure)`), `@no_alloc`/`@no_panic` verification status, and exact `@max_stack(N)` frame byte budgets on 100,000-LOC workspaces.
-   **Compiler-Integrated Linter & Supply-Chain Capability Auditor (`corex check`, `DR-25`–`DR-34`):** Evaluates 64 zero-false-positive warning-only rules (`W00xx`–`W05xx`, filling `RuleMask64` `64 / 64` and bijectively mapped to `kebab-case` names, including `W0202` `k=k` → `k=` & `{ f: f }` → `{ f }` folding and `10` structured `/|` contract & `[SymbolPath]` intra-doc link rules `W0213`–`W0215` and `W0415`–`W0421`) in the single shared `CompilerDb` pass with `40` `Auto` (`--fix`) and `7` `Unsafe` (`--fix-unsafe`) transactional multi-pass rewrites, self-cleaning 4-scope `@expect(rule, reason="…")` (`W0002` when stale; `W0004` preferring `@expect` over unconditional `@allow`), `[lint]` `disable = […]` package opt-out, `--deny-warnings`, `corex check --caps` package capability matrices, and `corex check --explain-caps` shortest BFS call-chain witnesses (`[Live]`).
-   **4-Tier Zero-Legacy `corex upgrade` Engine (`DR-14`, `UR-21-00`–`UR-32-05`, `49` rules):** Automatically relocates retired `mod.cx` / `root.cx` hubs and extracts inline `mod` blocks (`Tier 0`), upgrades lexical tokens and docstrings (`Tier 1`), rewrites lossless CST surface constructs (`Tier 2`), and modernizes `TypeId`-resolved idioms, `@deprecated` / `@fix_inline` library calls, and `corex.toml` / `corex.lock` manifests (`Tier 3`, `--accept-caps` without ever overriding `deny_caps`) while preserving 100% of comments and rolling back atomically if syntax errors increase.
-   **Zero-Dependency `< 40 KB` Official VS Code & OpenVSX Extension (`vscode-ext-corex` `v1.0.0`):** Ships a non-backtracking CoreX v1.0 TextMate grammar (highlighting `/#` & `/|` structured `: name:` / `=` / `! Variant:` / `?` / `unsafe:` / `[SymbolPath]` contracts, func-cyan `@intrinsic`s, compact `@attr(key=val)` & `call(key=val, pun=)` arguments, `[T; _]` length holes, `/` + `.` + `& .` dual-axis `use` headers, `@soa`, symmetric `^label`s, bright-red `{placeholder}` spans in plain `"…"`, and nested `{expr}` scopes in `f"…"` / `f#"…"#`) paired with a zero-runtime-dependency `corex lsp` and `corex fmt` client featuring `SnippetString` docstring & `f"…"` hole IntelliSense, native inline color swatches & color-picker edits (`registerColorProvider`), Codicon `$(play)` `Run test` / `Run all tests` / `Run bench` / `Run all benchmarks` / `Run` & `trait` `N implementations` peek CodeLenses (`corex.codeLens.enable`), native `LogOutputChannel` diagnostics with Windows `NTSTATUS` exit decoding, `1px` multiline strip-margin guides, `0.58` opacity dimming on `_ = ident;` discards and `_unused` bindings, custom MVS/SAST + `*.documentation` semantic token modifiers, and Workspace Trust gating (`[Live]` locally; Marketplace release in Stage `L1`).

### 3.10 Perceptual Terminal UX, Zero-Allocation CLI v2, Civil Calendar, SIMD Codecs & Deterministic Verification (`[Live]`)

-   **Perceptual `4 B` `cx/color`, Compositional `16 B` `cx/ansi` & `XulbuX`-Grade `cx/cli` v2 (`STD-08`, `SW-034`):** Pairs `4 B` `@repr(C, align=4, zero_pad=true)` `Color` (`comptime` `Color.hex`, Björn Ottosson `Oklab`/`Oklch`, asymmetric `APCA-W3` + WCAG 2.1 contrast, and `0 B`-table Redmean ANSI-256/16 quantizers) with `16 B` `Style` + `132 B` 8-frame `StyleStack` (nested `SGR 22` restore transitions without `\x1b[0m` clobbering, TrueColor → 256 → 16 → `NO_COLOR` auto-downgrade, ANSI-preserving `UAX #29` `visible_width`/`truncate_in`/`wrap_ansi_streaming`, `OSC 8` hyperlinks, and `@linear` `DECSET 2026` `SyncUpdateGuard` / `RawModeGuard`), `XulbuX`-grade `write_banner` / `write_box` (`{hr}`) / `write_log`, `40 Hz` stdout/stderr-intercepting `@linear` `ProgressBarGuard` (`▏▎▍▌▋▊▉█`) & `ThrobberGuard`, cross-OS `read_key` & interactive prompts (`confirm`, `prompt_input`, `prompt_parsed`, `password`, `select`, `multi_select`), zero-heap `@cli_command` v2 (`comptime` `{cmd}` auto-colored help, counted `-vvv`, `--color[=WHEN]` `default_missing`, `choices`, cluster-collision-checked `-nt` `short_alias`, `195 B` OSA typo hints, 8-lane diagnostics, Myers diffs, and `< 10 KB` freestanding `.wasm`), and zero-alloc `cx/str.plural`.
-   **Sub-Nanosecond Neri–Schneider EAF Civil Calendar & Zero-`libc` Timezones (`cx/time`, `STD-08`, `SW-005`):** Implements Cassio Neri & Lorenz Schneider Euclidean Affine Functions (`EAF`) $O(1)$ division-minimized proleptic Gregorian conversions (`CivilDate` `4 B`, `CivilTime` `8 B`, `UtcOffset` `4 B`, `DateTime` `16 B`, `Weekday` `1 B`) across all `7,304,484` days in `-9999-01-01..=9999-12-31`, zero-`libc` POSIX `TZif` (`v1`–`v4`) + Win32 `GetDynamicTimeZoneInformation` local offsets (`UtcOffset.UTC` deterministic under `--sim`), and zero-allocation RFC 3339 / RFC 9557 (`[TimeZone]` / `[u-ca=…]`) parsing & formatting unified directly with `cx/serde/toml`.
-   **`simdjson`-Class 64-Byte Tape JSON, Lossless `@soa` TOML v1.1 & `@secret`-Safe `@derive` (`cx/serde`):** Unifies zero-copy `8 B` `TapeWord` JSON (`4 x Simd[u8, 16]` + borrow-free SWAR, `Schubfach` / `Eisel–Lemire` floats, bounded LSP `Content-Length` framing), lossless `@soa` `8 B` `TomlToken` + `16 B` `TomlCstNode` TOML v1.1 (`TomlEditor` surgical edits preserving every `#` comment), and OOM-DoS-capped LEB128/ZigZag binary wire encoding – while rejecting `@secret` serialization at compile time (`E0402`).
-   **FoundationDB-Style `--sim`, `SanCov` + `TORC8` `--fuzz` & `1.4826 * MAD` `corex bench` (`cx/test`, `cx/bench`):** Executes multi-seed deterministic virtual-clock, `SimVfs` crash-rollback, and `0..N_alloc` `System`+`Arena` OOM countdown simulations (`W0332` under `--sim-strict`), graybox `SanCov` + `TORC8` I2S fuzzing with `@derive(Arbitrary)` `ChoiceSpan` 5-pass internal shortlex shrinking, and `@no_alloc` MAD-trimmed microbenchmarks reporting `allocs/op`, `Peak Mem`, and untrimmed `P95`/`P99` tail latencies.

### 3.11 First-Class AI-Agent Toolchain: Token-Minimal NDJSON, `< 5 ms` `corex doc` & Embedded `--llm-guide` (`[Live]`)

-   **Token-Minimal Streaming `--format=ndjson|json|sarif` & Surgical Auto-Repair (`ADR-28A`):** Emits pure `stdout` NDJSON (`150–400 B` per `diag`, `~6–10x` smaller than `rustc --message-format=json`, with zero ANSI noise or source-line duplication), batch JSON, and OASIS `SARIF 2.1.0` across `corex check`, `corex build`, `corex test`, and `corex upgrade` (`E0022` on invalid format). Every diagnostic carries lazy `O(log L)` 4-integer `[start_byte, end_byte, line_1b, col_1b_utf8]` spans, bijective `E0xxx` / `W0xxx/kebab-slug` codes, minimal-hop `DR-17` `wit` witness chains, byte-exact `TransactionalPatcher` `fixes` (`"app": "auto" | "unsafe" | "placeholder"`, preserving pre-fix `"fixed": true` audit records under `--fix` / `--fix-unsafe` / `--fix-code=<codes_or_slugs>`), `--max-errors=<N>` truncation tracking, `<= 250`-token `--explain=<code_or_slug>` invariant cards, and deterministic `corex test --fuzz-input=0x<hex>` counterexample replay.
-   **Sub-5 ms Zero-Daemon `corex doc` With 1-Turn Inline `T!E` Expansion (`ADR-28B`):** Queries any standard-library, dependency, or local workspace module/symbol (`corex doc cx/path.Path.write_atomic`, `--signatures`, `--search`, `--format=pretty|md|json`, `E0021` Jaro–Winkler typo hints) in `< 1 ms` via `<tree_blake3>.cxd` binary sidecars (`64 B` `CxdHeader` / `CxdSymbolRecord`) or `< 4 ms` via `LosslessCstArena` `subtree_size` body-skipping + single-`DefId` `FnRegionSummary` projection – expanding `T!E` / `T?!E` / `Future[T!E]` error-enum variants inline up to `@from` depth `2` (`MAX_INLINE_ERR_VARIANTS = 16`) alongside verified `@no_alloc`, `@no_panic`, `@no_block`, `max_stack`, and OS/FFI capability footers in a single turn.
-   **`< 4 KiB` Embedded `corex doc --llm-guide` & Zero-Sprawl `corex init` (`ADR-28C`–`28D`):** Inflates a `<= 4 KiB` raw-DEFLATE `.rodata` CoreX v1.0 Negative-Transfer & MVS cheat sheet (`<= 2,500` BPE tokens, compile-checked across all 5 drift-guard gates) in `< 35 µs` with zero heap allocation, while `corex init` (`< 5 ms`) embeds a 1-line `corex doc --llm-guide` discovery header in `corex.toml` and gates the 18-line vendor-neutral `AGENTS.md` strictly behind opt-in `corex init --agents`.

---

## 4. Head-to-Head Language Comparisons

### 4.1 CoreX vs. Rust

-   **Where Rust Hurts:** Steep learning curve around explicit `'a` lifetimes, `Pin<&mut Self>`, `Arc<Mutex<T>>` viral infectiveness, split `Index`/`IndexMut` and `Fn`/`FnMut`/`FnOnce` boilerplate, multi-minute clean/incremental link times, `1 GB+` toolchain disk footprint, arbitrary code execution in `build.rs` / proc-macros, and inability to express true non-droppable linear obligations (`std::mem::forget` is safe and `let _ = guard;` drops silently).
-   **How CoreX Wins:**
    -   **Zero `'a` lifetime annotations** via MVS + interprocedural region inference (`[Live]`).
    -   **True `@linear` types** that statically guarantee explicit consumption on every path (`[Live]`).
    -   **`Pin`-free stackless `async`/`await` (`<= 16 KiB` inline frame budget `E0317`) and `@linear` `cx.async.task_group` nurseries (`E0309`)** without `'static` or `Arc<Mutex<T>>` ceremony (`[Live]`).
    -   **Named arguments, default parameters, `/` and `*` parameter zones**, and **generic type defaults** (`[Live]`).
    -   **Built-in `@no_alloc` / `@no_panic` / `@no_block` / `@max_stack(N)`** verification and **lockfile capability sandboxing** (`[Live]`).
    -   **`1 File == 1 Module` discovery (`0` `mod` statements or `mod.rs` files), `/` + `.` dual-axis `use` headers (`0` `*` globs), `internal/` jailing, and native `@soa` columnar views** (`[Live]`).
    -   **Zero-`libclang` C header import** (`[Live]`), **hermetic `MirVm` `comptime`** instead of heavy proc-macro crates (`[Live]`), and a **`< 1 MB` self-hosted toolchain** (`[v0.0.1]`).
-   **Honest Scope Note:** Rust has a massive mature crates.io ecosystem today; CoreX bridges day-one library breadth via zero-ceremony C11/C23 FFI and direct Git URL / single-file `.cx` script package imports (`[Live]`).

### 4.2 CoreX vs. C & C++

-   **Where C / C++ Hurt:** Silent Use-After-Free, double-free, uninitialized stack reads, spatial buffer overflows, signed overflow UB, preprocessor macro traps, sluggish C++ header/template compilation, implicit copy-constructor landmines, and lack of a built-in package manager, formatter, test runner, or fuzz/sim harness.
-   **How CoreX Wins:**
    -   **Eliminates UAF, double-free, uninitialized reads (`&out` `E0422`), exclusivity bugs (`E0305`), misaligned packed borrows (`E0441`), silent `CWE-195`/`CWE-197` cast truncation (`E0451`), and static OOB (`E0307`) at compile time** while keeping C-identical struct layout control (`@repr(C, packed=true, align=64, zero_pad=true)`, auto-width `bit_field Name: u32` / `[u8; N]` with `Int[W]` & `_: W = 0`, `enum Name: u8`, `*opaque`) (`[Live]`).
    -   **Explicit `own` moves and `Copy`-gated value parameters (`E0420`, `E0421`)** eliminate hidden C++ copy constructors (`[Live]`).
    -   **All-in-one `< 1 MB` binary** (`build`, `run`, `test`, `bench`, `fmt`, `check`, `doc`, `init`, `lsp`, `upgrade`, `translate-c`) replacing CMake + Ninja + clang-format + clang-tidy + AddressSanitizer + GoogleTest (`[Live]` / `[v0.0.1]`).

### 4.3 CoreX vs. Zig

-   **Where Zig Hurts:** No static memory/lifetime/UAF safety (spatial/temporal checks rely on runtime debug allocators and vanish in `ReleaseFast`), verbose `comptime T: type` generics with duck-typed instantiation errors, no operator overloading or `subscript` accessors for math/SIMD/matrix code, no closures, no default/named function arguments, and a `~45–50 MB` compiler archive due to bundled `libclang`/LLVM C++ headers.
-   **How CoreX Wins:**
    -   **Full compile-time memory, borrow, `@linear`, and Pentagon bounds verification** (`Release` builds stay memory-safe without runtime overhead) (`[Live]`).
    -   **Checked generics via symmetric `&`/`|` lattice bounds & Constrained Type Groups** (`[K: Equatable & Hash, D: str | &[u8], I: Iterator[Item = T]]`) + **`&dyn Trait`** + **3-tier closures** (`fn`, `|…|`, `own |…|`) + **MVS `subscript` (`& =>`, `&mut =>`)** + **named/default arguments** (`[Live]`).
    -   **In-house zero-`libclang` C11/C23 translator** (`[Live]`) keeping the entire CoreX toolchain **`< 1 MB`** (`[v0.0.1]`).
    -   **Implicit `context` (`context.allocator`, `context.rng_seed`, `context.logger`) + `with context.allocator = arena.as_handle() { … }`** (`SE-08`, `STD-01`) giving explicit allocator control and zero-instruction `TrivialDrop` arena destructor elision without threading `allocator: Allocator` through every single function signature (`[Live]`).

### 4.4 CoreX vs. Go

-   **Where Go Hurts:** Garbage-collection latency spikes and `2–10x` memory overhead, repetitive `if err != nil { return nil, err }` noise (`40%+` of typical Go files), nil-pointer panics, data races (`go func()` without compile-time exclusivity), high `cgo` FFI call overhead, and multi-megabyte Hello World binaries.
-   **How CoreX Wins:**
    -   **Zero GC, deterministic `AutoDrop` / Arena memory, and C-level latency & binary sizes** (`[Live]`).
    -   **Eliminates nil panics (`T?` + `orelse` + `is`) and `if err != nil` walls (`T!E` + postfix `?` + `@derive(From)`)** (`[Live]`).
    -   **Structured `cx.async.task_group` (`TaskGroup[E]`) with compile-time data-race and escape prevention (`E0309`)** instead of leaked goroutines (`[Live]`).
    -   **Zero-overhead native C ABI calls** without `cgo` trampoline penalties (`[Live]`).

### 4.5 CoreX vs. Python

-   **Where Python Hurts:** `50–200x` slower execution, GIL/multiprocessing friction, runtime `TypeError`/`KeyError`/`AttributeError` surprises in production, fragile packaging/virtualenv sprawl, and inability to ship a tiny standalone native binary or `< 10 KB` WASM module.
-   **How CoreX Wins:**
    -   **Preserves the exact ergonomic features Python developers love most** – `: ReturnType` declarations, `=>` single-expression functions, `1 File == 1 Module` `/`-separated imports, `and` / `or` / `not`, `(x := expr)` walrus bindings, `x is Pattern` / `is not`, `whole := SubPat` & `Pat where cond =>` match guards, `for item in own iter`, `if cond => a else b` inline conditionals, `f"{val=:#06x}"` / `f#"…"#` self-documenting interpolation, `"<newline> … "` dedented multiline strings, `/` and `*` keyword-only parameter zones, `= default` parameters, `[Data: str | &[u8]]` inline union bounds, `[T = f64]` generic defaults, and unified `pathlib`-grade `(Path(dir) / sub / "main.cx").read_text()?` `/` & `/=` joining (`24 B` inline-SSO `PathBuf`, linear-time non-backtracking `glob`/`walk`, `@linear` `TempDir`, Histogram/Myers `cx/diff`, constant-time `cx/encoding`, and RFC 3986/8089 `cx/uri`, `[Live]`) – **compiled to 100% statically verified native machine code at C speed**.
    -   **Ships zero-dependency standalone binaries across all 11 desktop/server targets and `< 10 KB` `wasm32-unknown-freestanding` modules** from a single command (`[Live]`).

---

## 5. Ready-to-Use Side-by-Side Showcases (Website & Playground)

### Showcase 1: Zero-Annotation Memory Safety vs. Rust Lifetime Clutter (`[Live]`)

Rust forces explicit lifetime parameters (`'a`) whenever helper functions or structs borrow slices; CoreX infers interprocedural borrow provenance automatically via `FnRegionSummary` and prevents dangling escapes (`E0306`) with zero annotations:

```rust
// Rust: lifetime annotations infect signatures and helper structs
pub fn longest_non_empty<'a>(primary: &'a str, fallback: &'a str) -> Option<&'a str> {
    if !primary.is_empty() {
        Some(primary)
    } else if !fallback.is_empty() {
        Some(fallback)
    } else {
        None
    }
}
```

```cx
/| Returns the first non-empty borrowed `str` with zero lifetime annotations.
pub fn longest_non_empty(primary: str, fallback: str): str? {
    if not primary.is_empty() {
        return .Some(primary);
    } else if not fallback.is_empty() {
        return .Some(fallback);
    }
    return .None;
}
```

### Showcase 2: Compile-Time Bounds, `&out` & `@linear` Safety vs. C Bugs (`[Live]`)

In C, forgetting to close a descriptor, reading an uninitialized out-parameter, or indexing one element too far silently ships a CVE. CoreX catches all three **at compile time**:

```c
// C: compiles cleanly with -Wall; leaks tx on error, reads uninit out_crc, and OOBs on empty len
int process_frame(const uint8_t *buf, size_t len, uint32_t *out_crc) {
    TxHandle tx = begin_tx();
    if (len == 0) return -1;      // BUG 1: `tx` leaked on early return!
    uint8_t tail = buf[len];      // BUG 2: off-by-one out-of-bounds read!
    return (int)(*out_crc + tail); // BUG 3: `*out_crc` never initialized!
}
```

```cx
// CoreX: `@linear` enforces consumption (`E0304`), `$ - 1` is Pentagon-proven in-bounds,
// and `&out u32` proves definite initialization (`E0422`) before returning!
@linear
pub struct TxHandle {
    pub id: u64,
}

pub fn commit_tx(tx: own TxHandle) {
    let TxHandle { id: _id } = tx;
}

pub fn process_frame(buf: &[u8], out_crc: &out u32): u32!IoError {
    let tx = TxHandle { id: 1 };
    defer commit_tx(own tx);  // Removing this line is a compile-time `E0304` error!

    if buf.is_empty() {
        out_crc.* = 0;
        return .Err(IoError { code: 1 });
    }
    let tail = buf[$-1];  // Statically proven `< buf.len()`; zero runtime bounds check!
    out_crc.* = tail as u32;  // Omitting `&out` initialization on any path triggers `E0422`!
    return .Ok(out_crc.*);
}
```

### Showcase 3: `T!E` + `@derive(From)` + `:=` + `is` vs. Go & Rust Boilerplate (`[Live]`)

```cx
@derive(From)
pub enum ConfigError {
    Io(IoError),
    Parse(ParseError),
    InvalidPort(u16),
}

pub fn load_endpoint(raw_env: str?, /, *, default_port: u16 = 8080): u16!ConfigError {
    let text = raw_env orelse return .Ok(default_port);
    let port = parse_u16(text)?;  // `ParseError` lifts automatically via `@derive(From)`!
    if port == 0 {
        return .Err(.InvalidPort(port));
    }
    return .Ok(port);
}
```

### Showcase 4: `@no_alloc` + `@max_stack` + Modal `as%` + Zero-Alloc `f"{x=}"` Diagnostics (`[Live]`)

```cx
// Statically proven: 0 heap allocations, <= 512 bytes stack across entire call graph:
@max_stack(512) @no_alloc
pub fn decode_register(raw_word: u32): u16 {
    let magic = raw_word >> 16;
    if magic != 0x4358_u32 {
        // Formatted `f"{magic=:#06x}"` builds `FmtArgs` on the stack with ZERO heap allocation:
        @panic(f"corrupt hardware register header: {magic=:#06x}");
    }
    return raw_word as% u16;
}
```

### Showcase 5: Auto-Width `bit_field` (`Int[W]` & `_: W = 0`), MVS `subscript` & `^fsm match` (`[Live]`)

```cx
pub bit_field MacHeader: [u8; 6] {
    pub oui: u32[24],
    pub is_local: bool,
    _: 3 = 0,
    pub nic: u32[20],
}

pub struct Ring4[T = i32] {
    pub slots: [T; 4],
}

impl[T] Ring4[T] {
    // Zero-call projected accessor supporting both `ring[i]` reads and `ring[i] += 1` RMW:
    pub subscript(idx: usize): T { & => self.slots[idx % 4], &mut => &mut self.slots[idx % 4] }
}

pub enum State: u8 {
    Start = 0,
    Body = 1,
    Done = 2,
}

pub fn scan_frames(bytes: &[u8]): usize {
    var cursor: usize = 0;
    var frames: usize = 0;
    return ^fsm match State.Start {
        .Start => {
            if cursor >= bytes.len() {
                continue ^fsm .Done;
            }
            cursor += 1;
            continue ^fsm .Body;
        },
        .Body => {
            frames += 1;
            continue ^fsm .Start;
        },
        .Done => frames,
    };
}
```

### Showcase 6: Declarative `@constructor` & `@builder` Blocks Without VDOM Bloat (`[Live]`)

```cx
pub struct UiList {
    pub count: u32 = 0,
    pub total_weight: u32 = 0,
}

@builder_item
pub fn Item(list: &mut UiList, weight: u32 = 1) {
    list.count += 1;
    list.total_weight += weight;
}

@constructor
pub fn Section(
    title: str,
    /,
    @builder build_children: |&mut UiList|,
): UiList {
    _ = title;
    var state = UiList { .. };
    build_children(&mut state);
    return state;
}

pub fn build_toolbar(): UiList {
    // Compiles to flat sequential stack mutations (`state.count == 3`, `total_weight == 7`):
    return Section("Actions") {
        Item(weight=4);
        Item(weight=2);
        Item();
    };
}
```

### Showcase 7: `@trusted` C FFI SAST Contracts & Structured `TaskGroup` Concurrency (`[Live]`)

```cx
use cx/async.{task_group, yield_now};
use cx/ffi.{CStr, c_int};

extern "C" {
    // Pentagon proves `len <= buf.len()` (`E0312` / `E0307`) and `CStr` proves NUL termination (`E0308`)!
    @trusted
    fn c_hash_named(@null_terminated tag: *u8, @slice_len(len) buf: *u8, len: usize): c_int;
}

pub async fn parallel_digest(label: CStr, payload: &[u8]): i32 {
    return task_group(|grp| {
        // `spawn_local` runs on the current thread (`CStr` + `&[u8]` safe); dual `&mut` or cross-thread `spawn` fails with `E0309`:
        let left = grp.spawn_local(
            own async {
                yield_now().await;
                c_hash_named(label.as_ptr(), payload.as_ptr(), payload.len())
            },
        );
        let right = grp.spawn_local(
            own async {
                c_hash_named(label.as_ptr(), payload.as_ptr(), payload.len())
            },
        );
        left.join().await + right.join().await
    }).await;
}
```

### Showcase 8: Zero-Friction Package Management & Supply-Chain Capability Sandboxing (`[Live]`)

```toml
# corex.toml – Bounded-MVS (`< 5 ms` cold resolve) + compile-time capability sandboxing:
[package]
name = "metrics-agent"
version = "0.1.0"
edition = "2026"
corex = "^0.1.0"

[security]
default_dep_policy = "zero_trust"

[dependencies]
# Pure parser granted `0` OS/FFI capabilities (network/fs/ffi/unsafe_op rejected with `E0324`!):
json-wire = { version = "1.4.0", allow_caps = [] }
# Linux-only ring transport gated by CoreX's single-form `@cfg` predicate syntax:
uring-net = { version = "0.3.0", target = 'target.os == "linux"', allow_caps = ["net", "ffi", "unsafe_op"] }
```

```cx
#!/usr/bin/env corex
---
[dependencies]
json-wire = { version = "1.4.0", allow_caps = [] }
---
// Single-file `.cx` script (`corex script.cx`) locks out-of-tree under `<COREX_HOME>/target/scripts/<blake3>/`:
use json_wire.parse_counter;

pub fn main(): i32 => parse_counter(r#"{"ok":1}"#);
```

### Showcase 9: `@deprecated` Auto-Migration Templates & `corex check --caps` Auditing (`[Live]`)

```cx
// Library authors attach hazard-checked rewrite templates directly to `@deprecated`:
@deprecated(
    since="0.2.0",
    reason="use connect_timeout",
    upgrade="connect_timeout($0, timeout_ms=5000)",
)
pub fn connect_host(endpoint: str): i32 => connect_timeout(endpoint, timeout_ms=5000);

pub fn connect_timeout(endpoint: str, *, timeout_ms: u32 = 5000): i32 {
    _ = endpoint;
    return timeout_ms as| i32;
}

// Running `corex check --fix` or `corex upgrade` rewrites `connect_host(addr)` →
// `connect_timeout(addr, timeout_ms=5000)` automatically when `$0` is pure and comment-free!
pub fn bootstrap_client(addr: str): i32 => connect_timeout(addr, timeout_ms=5000);
```

### Showcase 10: Zero-Instruction Arena Drop Elision, `with_scratch` (`E0328`) & `24B` SSO `String` (`[Live]`)

```cx
/# Zero-Instruction Arena Drop Elision and Scratch Token Summarizer

use cx/col.{Map, Vec};
use cx/mem.{AllocError, Arena, with_scratch};
use cx/str.String;

/| Summarizes unique and total token counts using stack-SSO strings and zero-drop arenas.
pub fn summarize_tokens(tokens: &[str], /): String!AllocError {
    var arena = Arena.new();
    defer arena.release();

    // `Map` allocated `.in_arena(&mut arena)` compiles to ZERO destructor instructions at scope exit;
    // nested same-slot `with_scratch` while `scratch` is live is rejected at compile time (`E0328`):
    var counts = Map[str, u32].in_arena(&mut arena);
    for token in tokens {
        let prev = if counts.get(&token) is .Some(cnt) => cnt.* else 0_u32;
        _ = counts.try_insert(token, prev + 1_u32)?;
    }

    let seen_len = with_scratch(|scratch: &mut Arena|: usize!AllocError {
        var seen = Vec[str].in_arena(scratch);
        for token in tokens {
            seen.try_push(token)?;
        }
        .Ok(seen.len())
    })?;

    // `<= 23`-byte UTF-8 stays 100% inline on the stack (`24B` SSO; `String?` is also `24B`):
    return .Ok(String.fmt(f"u={counts.len()},n={seen_len}"));
}
```

### Showcase 11: Consolidated `@repr`, `/#` & `/|` Docstrings, Plain `"…"` vs. `f#"…"#` & `if =>` (`[Live]`)

```cx
/# Telemetry Wire Header and Zero-Allocation JSON Health Formatter

use cx/io.{IoError, Writer};

/| 16-byte cache-friendly DMA header (`@repr` solves Rust's `packed` + `align` conflict).
@repr(C, align=8, zero_pad=true) @derive(Copy, Equatable, Debug)
pub struct FrameHeader {
    /| Monotonic sequence number.
    pub seq: u64,
    /| Payload byte length (`0..=65_535`).
    pub payload_len: u32,
    /| Explicit wire flags (`bit 0` = healthy).
    pub flags: u32,
}

/| Plain `"…"` keeps `{}` 100% literal, while `f#"\n … "#` formats unescaped JSON on the stack.
/|
/| : out: Destination writer receiving the JSON status line.
/| : hdr: Optional wire frame header (`None` marks the node offline).
/| : node: Logical node name rendered into `"node"`.
@no_alloc
pub fn write_status(out: &mut Writer, hdr: FrameHeader?, node: str): unit!IoError {
    const EMPTY_META_SQL: str = "SELECT id FROM nodes WHERE meta != '{}'";
    _ = EMPTY_META_SQL;
    let state = if hdr is .Some(active) and (active.flags & 1_u32) != 0_u32 => "UP" else "DOWN";
    let seq_num = if hdr is .Some(active) => active.seq else 0_u64;
    return out.print(
        f#"
            {{"node": "{node}", "state": "{state}", "seq": {seq_num}}}
            "#,
    );
}
```

### Showcase 12: Compiler-Integrated Linter, Transactional `--fix` & Self-Cleaning `@expect` (`[Live]`)

```cx
/# Self-Cleaning `@expect` Suppression Hygiene (`DR-25`)

/| Reserves an internal cross-module hook until sibling `cx/io` lands; once called outside this module,
/| `corex check` automatically flags the stale `@expect` via `W0002` with a 1-click removal fix!
@expect(unused-pkg-visibility, reason="reserved for sibling wire codec")
pub(pkg) fn encode_varint_tail(word: u64): u8 => (word & 0x7F_u64) as% u8;
```

### Showcase 13: Zero-Memset `OutBuf`, Capability-Jailed `Dir` & `BatBadBut`-Safe `Command` (`[Live]`)

```cx
/# Leak-Proof `@linear` OS Descriptors, Confined Opens, and Hardened Process Spawning (`STD-02`)

use cx/fs.Dir;
use cx/io.{BufReader, IoError};
use cx/path.Path;
use cx/process.{Command, Output, Stdio};

/| Reads the first line of `rel_cfg` confined strictly beneath `sandbox_root` (`openat2` / `NtCreateFile`)
/| using a zero-`memset` `&out` stack buffer, then invokes `tool_exe` (`CVE-2024-24576` `.bat`/`.cmd` blocked).
pub fn run_sandboxed_tool(sandbox_root: Path, rel_cfg: str, tool_exe: Path): Output!IoError {
    let root_dir: Dir = sandbox_root.open_dir()?;
    defer root_dir.close();

    var cfg_file = root_dir.open_file_beneath(rel_cfg)?;
    defer cfg_file.close();

    var raw_buf: [u8; 4_096];
    var reader = BufReader.over_uninit(cfg_file.as_reader(), &out raw_buf);
    let flag_line = reader.next_line()? orelse "--check";

    return Command
        .new(tool_exe)
        .arg(flag_line)
        .stdout(Stdio.piped())
        .output();
}
```

### Showcase 14: Zero-Alloc `@cli_command`, Lossless `TomlEditor` & Built-In `--sim` / `--fuzz` / `bench` (`[Live]`)

```cx
/# Zero-Alloc CLI Schema, `@secret`-Guarded `@derive(Serialize, Deserialize)`, and Built-In Verification (`STD-04`)

use cx/cli;

@cfg(test)
use cx/mem.Arena;

use cx/serde;

@cfg(test)
use cx/serde/json;

@cfg(test)
use cx/serde/toml;

use cx/str.String;

@cfg(test)
use cx/test.assert_eq;

/| Command-line options parsed into stack memory with zero heap allocations.
@derive(Copy, Equatable) @cli_command(name="cx-serve", version="0.1.0", about="Zero-alloc CLI demo")
pub struct ServeOpts {
    /| Worker thread count (`-j` / `--jobs`).
    @arg(short='j', long="jobs", value_name="N", help="Worker threads")
    pub jobs: u16 = 4,
    /| Suppresses startup status banner (`-q` / `--quiet` / `--no-quiet`).
    @flag(short='q', long="quiet", help="Suppress banner", negatable=true)
    pub quiet: bool = false,
}

/| Service endpoint configuration derived across JSON, TOML, and property-test generators.
@derive(Equatable, Debug, Serialize, Deserialize, Arbitrary) @serde(deny_unknown_fields=true)
pub struct ServiceConfig {
    /| Logical service identifier mapped from `"service-name"`.
    @serde(rename="service-name")
    pub name: String,
    /| Bound TCP listener port.
    pub port: u16 = 8080,
}

test "zero-alloc CLI, SIMD JSON round-trip, and comment-preserving TomlEditor" {
    let argv: [str; _] = ["cx-serve", "-j", "8"];
    let opts = cli.parse_from_slice[ServeOpts](&argv) catch unreachable;
    assert_eq(&opts.jobs, &8_u16);

    var arena = Arena.new();
    defer arena.release();
    let cfg = json.from_str[ServiceConfig](
        &mut arena,
        r#"{"service-name":"edge","port":9000}"#,
    ) catch unreachable;
    assert_eq(&cfg.port, &9000_u16);

    let cst = toml.parse_cst(&mut arena, "[package]\nversion = \"0.1.0\" # keep note\n")
        catch unreachable;
    var edit_arena = Arena.new();
    defer edit_arena.release();
    var editor = toml.TomlEditor.new(&mut edit_arena, &cst);
    let pkg_sec: [str; 1] = ["package"];
    editor.set_key(&pkg_sec, "version", r#""0.2.0""#);
    assert(editor.apply_to_str().contains("# keep note"));
}

bench "SIMD JSON tape parse (zero heap allocs)" (bencher: &mut Bencher) {
    var arena = Arena.new();
    defer arena.release();
    bencher.iter(||: usize {
        let cp = arena.checkpoint();
        defer arena.restore(cp);
        let tape = json.parse_tape(&mut arena, br#"{"ok":true,"n":42}"#) catch unreachable;
        tape.words.len()
    });
}
```

### Showcase 15: Columnar `@soa` Views, Symmetric `^label` Jumps, `:=` Sub-Patterns & `where` Guards (`[Live]`)

```cx
/# Columnar `@soa` Views, Symmetric `^label` Jumps, `:=` Sub-Patterns, and `where` Guards (`DR-26`–`DR-32`)

use cx/col.Vec;

/| Cache-friendly particle record transposable into `@soa` columnar storage.
@derive(Copy, Equatable, Debug)
pub struct Particle {
    /| Horizontal position component.
    pub x: f32,
    /| Horizontal velocity component.
    pub vx: f32,
    /| Active generation counter.
    pub age: u32,
}

/| Advances `particles` in contiguous `@soa` columns and extracts the first valid wire payload checksum.
/|
/| : particles: Mutable Structure-of-Arrays particle slice (`x`, `vx`, `age` stored as separate SIMD-ready columns).
/| : batches: Owned packet batches consumed via `for … in own`.
/| = Checksum byte of the first non-empty `0x43`-prefixed packet (`0` if none match).
pub fn step_and_scan(particles: &mut @soa [Particle], batches: own Vec[&[u8]], /): u8 {
    for i in 0..particles.len() {
        particles[i].x += particles[i].vx;
        particles[i].age +|= 1_u32;
    }

    var matched_crc: u8 = 0;
    ^search for batch in own batches {
        match batch {
            whole := [0x43_u8, ..&body, checksum] where not body.is_empty() => {
                matched_crc = checksum;
                matched_crc +%= whole.len() as% u8;
                break ^search;
            },
            [0x00_u8, ..] => continue ^search,
            _ => {},
        }
    }
    return matched_crc;
}
```

### Showcase 16: Perceptual `cx/color`, Nested `cx/ansi` `StyleStack`, `plural` & EAF Civil `cx/time` (`[Live]`)

```cx
/# Perceptual `cx/color`, Nested `cx/ansi` `StyleStack`, `plural`, and Civil `cx/time` (`STD-08`)

use cx/ansi.{S, TermCaps, format_string};
use cx/color.Color;
use cx/str.{String, plural};
use cx/time.{DateTime, TimeParseError};

/| Formats an `APCA-W3` contrast-safe status line with nested `SGR 22` styles and EAF civil date.
/|
/| : raw_ts: RFC 3339 / RFC 9557 timestamp (`[TimeZone]` and `[u-ca=…]` suffixes validated).
/| : errors: Diagnostic count pluralized inline with zero intermediate heap allocations.
/| : caps: Target terminal color depth and capability descriptor.
/| = Styled status line downsampled to `caps` (`TrueColor` -> `256` -> `16` -> `NO_COLOR`).
pub fn render_status_line(raw_ts: str, errors: usize, caps: TermCaps, /): String!TimeParseError {
    let badge = S.BG.color(Color.hex("#6352FF").lighten(0.04_f32)).with_auto_fg().bold();
    let stamp = DateTime.parse_rfc3339(raw_ts)?;
    return .Ok(
        format_string(
            f"{badge("CX")} {(S.BOLD | S.CYAN)(f"{stamp.date} {S.DIM(plural(errors, "error"))}")}",
            caps=,
        ),
    );
}
```

### Showcase 17: Scoped `with` `@linear` `TempDir`, Unified `Path` `/`, `for … in own?` `rglob` & Histogram `diff` (`[Live]`)

```cx
/# Scoped `with` `TempDir`, Unified `Path` `/`, `for … in own?` `rglob`, and Histogram `diff` (`STD-09`)

use cx/diff.unified_diff_in;
use cx/encoding.Hex;
use cx/fs.{FsError, TempDir};
use cx/mem.Arena;

/| Stages a hex digest in a `0o700` `@linear` sandbox and diffs against `expected`.
/|
/| : arena: Destination arena storing the formatted unified diff slice.
/| : expected: Reference digest text compared against the staged `.hex` file.
/| : tag: Raw digest bytes encoded via constant-time `RFC 4648` [Hex].
/| = Unified diff text inside `arena` (`""` when identical or absent).
pub fn stage_and_diff(arena: &mut Arena, expected: str, tag: &[u8], /): str!FsError {
    with sandbox := TempDir.create(prefix="cx-rel-")? {
        let dist_dir = sandbox.path() / "dist";
        dist_dir.mkdir(parents=true)?;
        (dist_dir / "TAG.hex").write_atomic(Hex.encode(tag).as_str())?;

        for found in own? sandbox.path().rglob("*.hex")? {
            return .Ok(unified_diff_in(arena, expected, found.path.read_text()?.as_str()));
        }
        return .Ok("");
    }
}
```
