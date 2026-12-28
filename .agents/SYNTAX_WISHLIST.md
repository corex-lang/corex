# CoreX Syntax, Tooling & Ergonomics Wishlist

Canonical dogfooding backlog for **CoreX** (`.cx`) surface syntax proposals, ergonomic refinements, docstring/hover enhancements, and standard library API improvements discovered while authoring real `.cx` code across `core/`, `stdlib/cx/`, and `compiler/`.

---

## 1. Governance & Single-Writer Protocol

1.  **Strictly Propose-Only (Zero Autonomous Syntax Drift):**
    -   Agents and subagents must **never** implement any syntax addition, keyword/operator change, grammar tweak, or public `cx.*` design change from this file without explicit user approval (and a corresponding `DR-XX` specification, plus a `corex upgrade` rule solely for post-`v0.0.1` release-to-release breaking changes per `.agents/AGENTS.md` §2).
2.  **Single-Writer Subagent Flow (Zero Merge Collisions):**
    -   Parallel subagents must **not** edit this file directly during slice execution. Instead, every subagent includes a `Dogfooding & Escalations` section in its report to the Lead Agent.
    -   The **Lead Agent** deduplicates sightings, verifies exact `file:line` call-site counts across the repository, increments existing entries when a pattern recurs, and presents a concise digest to the user at the end of each phase (culminating in the **Pre-`Phase 12` Syntax Review Checkpoint** after `Phase 11.3`).
3.  **Mandatory Evidence Schema Per Entry:**
    -   **Category:** `New Syntax` | `Syntax Refinement` | `Docstring & IDE UX` | `Stdlib Ergonomics`
    -   **Problem & Friction:** Concrete readability, boilerplate, or UX pain hit in real `.cx` code.
    -   **Candidate CoreX Design(s):** Concise before/after `.cx` snippets (including novel first-principles options alongside any cross-language precedent).
    -   **Compiler & Tooling Impact:** `TokenKind` delta (`123 / 128` budget, `5` spare bits in `TokenSet128`), `LL(k)` / Pratt ambiguity analysis, `corex fmt` / `corex check` / `corex upgrade` / `corex lsp` / `vscode-ext-corex` impact.
    -   **Real Call-Site Evidence:** Exact count and representative `file:line` locations in `core/`, `stdlib/cx/`, or `compiler/`.
4.  **Proactive `Deep research` (`DR-XX`) Triage:**
    -   Whenever a wishlist item, tooling surface, or newly encountered subsystem involves non-trivial grammar, diagnostics, IDE, or ecosystem trade-offs where first-principles synthesis would produce a demonstrably superior implementation, the **Lead Agent** must proactively classify it as **`Dedicated DR Recommended`** and prepare a self-contained `Deep research` prompt before implementation rather than designing ad hoc.

---

## 2. Open Wishlist Proposals

### `SW-028` – `W0404` Unused-Import Tracking Across Inline `test` / `bench` Items When `is_including_tests == false`

-   **Category:** `Syntax Refinement` / `Docstring & IDE UX`
-   **Problem & Friction:**
    -   Under `DR-30` (`1 File == 1 Module`, header-only `use` items), top-level `use cx/test.{assert_eq, assert_ne};` imports consumed exclusively by inline `test "…"` or `bench "…"` declarations inside the same `.cx` module trigger false-positive `W0404` (`unused-import`) during normal `corex check` / `corex build` runs where `is_including_tests == false` skips `test_decl` and `bench_decl` bodies.
-   **Candidate CoreX Design(s):**
    -   Perform a lightweight token-level identifier scan across skipped `test_decl` / `bench_decl` CST subtrees before emitting `W0404` (preserving `O(1)` `subtree_size` semantic skipping while suppressing `W0404` on test-only header imports), or support `@cfg(test_mode) use cx/test.assert_eq;`:

        ```cx
        // Before (`corex check` emits W0404 unless `--test` or `@allow(W0404)` is used):
        use cx/test.assert_eq;

        pub fn double(val: i32, /): i32 => val * 2;

        test "double scales positive inputs" {
            assert_eq(&double(21), &42);
        }
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (`check_audit.zig` / `symbol_resolver.zig` skipped-test CST token-reference bitset).
-   **Real Call-Site Evidence:**
    -   Affects every `.cx` module combining production exports with inline `SE-16` `test` / `bench` blocks (`44` `stdlib/cx/**/*.cx` modules and all upcoming `Phase 12` `compiler/*.cx` modules).

### `SW-029` – Inline `@cfg` Conditional `type` & `const` Selection (`pub type T = if @cfg(…) => A else B;`)

-   **Category:** `Syntax Refinement`
-   **Problem & Friction:**
    -   Platform-dependent scalar aliases and OS constants (`c_long`, `O_CREAT`, `PATH_SEP`, pointer-width capacities) currently require repeating full multi-line `/|` docstrings + `@cfg(…)` + `pub type` / `pub const` declarations once per OS/pointer-width branch (`156` duplicate `@cfg`-gated declarations spanning `481` lines across `core/` and `stdlib/cx/`).
-   **Candidate CoreX Design(s):**
    -   Allow `@cfg(…)` boolean predicates inside `comptime` `const` `if @cfg(…) => a else b` expressions and `type` alias RHS selection (`pub type c_long = if @cfg(target.os == "windows" or target.ptr_width == 32) => i32 else i64;`):

        ```cx
        // Before (repeated `/|` docstring + `@cfg` item per branch in core/ffi.cx:39-61):
        /| Platform C `long` integer type.
        @cfg(target.os == "windows" or target.ptr_width == 32)
        pub type c_long = i32;

        /| Platform C `long` integer type.
        @cfg(target.os != "windows" and target.ptr_width == 64)
        pub type c_long = i64;

        // After (single documented declaration, zero duplicate `/|` blocks):
        /| Platform C `long` integer type.
        pub type c_long = if @cfg(target.os == "windows" or target.ptr_width == 32) => i32 else i64;
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (reuses `if … => … else …` + `@cfg(…)` in type-alias Pass-1 resolution and `comptime` `const` folding).
-   **Real Call-Site Evidence:**
    -   `182` duplicate `@cfg` `type`/`const`/`fn` items (`~390` savable LOC) across `core/ffi.cx:39-145`, `core/sys/linux.cx:28-210`, `stdlib/cx/col.cx:88-116`, `stdlib/cx/path.cx:45-76, 178-206`, `stdlib/cx/uri.cx:111-118`, and `stdlib/cx/fs.cx:5407-5590`.

### `SW-030` – Built-In `@no_alloc @no_panic` Inherent ASCII Classification, Case-Folding & `eq_ignore_ascii_case` Methods

-   **Category:** `Stdlib Ergonomics`
-   **Problem & Friction:**
    -   Protocol, CLI, JSON/TOML, URL, and lexer modules repeatedly write raw ASCII byte-range comparisons (`ch >= b'0' and ch <= b'9'`, `(ch | 0x20_u8) >= b'a'`) and private `ascii_to_lower` / `eq_ignore_ascii_case` helpers because `u8`, `char`, `[u8]`, and `str` lack built-in `@no_alloc @no_panic` inherent ASCII methods.
-   **Candidate CoreX Design(s):**
    -   Provide `@no_alloc @no_panic` inherent methods `is_ascii_digit`, `is_ascii_hexdigit`, `is_ascii_alphabetic`, `is_ascii_alphanumeric`, `is_ascii_whitespace`, `to_ascii_lowercase`, `to_ascii_uppercase` on `u8` / `char`, plus `eq_ignore_ascii_case` on `[u8]` / `str`:

        ```cx
        // Before (stdlib/cx/http.cx:462-488, stdlib/cx/net.cx:620-646, stdlib/cx/serde/toml.cx:512-548):
        if (byte >= b'A' and byte <= b'Z') or (byte >= b'a' and byte <= b'z') { … }

        // After:
        if byte.is_ascii_alphabetic() { … }
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (pure inherent methods in `core/primitives.cx` / `stdlib/cx/str.cx`, tree-shaken when unused).
-   **Real Call-Site Evidence:**
    -   `406` raw ASCII byte-range endpoints + `14` private `ascii_to_lower` / `ascii_to_upper` / `is_ascii_alpha` / `is_ascii_hexdig` / `is_ascii_eq_ignore_case` helpers across `stdlib/cx/serde/json.cx` (`73`: `1898-2305`), `stdlib/cx/cli.cx` (`62`: `1514-1605`), `stdlib/cx/serde/toml.cx` (`59`: `4406-4420`), `stdlib/cx/time.cx` (`52`: `732-1155`), `stdlib/cx/ansi.cx` (`44`: `472-479`), `stdlib/cx/net.cx` (`38`: `838-850`), `stdlib/cx/http.cx` (`36`: `484-496`), `stdlib/cx/uri.cx` (`18`: `137-166, 779`), `stdlib/cx/color.cx` (`10`), `stdlib/cx/str.cx` (`8`), `stdlib/cx/path.cx` (`3`: `465-472`), and `stdlib/cx/encoding.cx` (`3`).

### `SW-031` – Top-Level `@compile_assert(cond, "msg");` Item Without `comptime { … }` Wrapper

-   **Category:** `Syntax Refinement`
-   **Problem & Friction:**
    -   Verifying ABI sizes, alignments, and niche invariants at module scope currently requires wrapping every assertion inside a 3-line `comptime { @compile_assert(…); }` block (`comptime { @compile_assert(@size_of[String]() == 24_usize, "…"); }`).
-   **Candidate CoreX Design(s):**
    -   Accept `@compile_assert(cond, "msg");` directly as a top-level module item alongside `comptime { … }`:

        ```cx
        // Before:
        comptime {
            @compile_assert(@size_of[TapeWord]() == 8_usize, "TapeWord must stay 8 bytes");
        }

        // After:
        @compile_assert(@size_of[TapeWord]() == 8_usize, "TapeWord must stay 8 bytes");
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (`Parser.parseTopLevelItem` `@compile_assert` dispatch to `AstTag.comptime_decl` / static assertion).
-   **Real Call-Site Evidence:**
    -   `22` module-level `comptime { @compile_assert(…); }` blocks (plus `4` function-scoped blocks) across `stdlib/cx/mem.cx:2921`, `stdlib/cx/async.cx:482`, `stdlib/cx/io.cx:5013`, `stdlib/cx/http.cx:381`, `stdlib/cx/color.cx:1253`, `stdlib/cx/ansi.cx:4735`, `stdlib/cx/cli.cx:8296`, `stdlib/cx/time.cx:3966`, `stdlib/cx/test.cx:296`, `stdlib/cx/bench.cx:1938`, `stdlib/cx/serde.cx:159, 238, 314`, `stdlib/cx/serde/json.cx:82, 140`, `stdlib/cx/serde/toml.cx:108, 193`, `stdlib/cx/path.cx:4476`, `stdlib/cx/fs.cx:17903`, `stdlib/cx/diff.cx:1899`, `stdlib/cx/encoding.cx:595`, and `stdlib/cx/uri.cx:1454`.

### `SW-032` – Inherent `checked_add` / `checked_sub` / `checked_mul` (`: Self?`) and `div_ceil` on Integer Primitives

-   **Category:** `Stdlib Ergonomics`
-   **Problem & Friction:**
    -   `cx/math` exposes free-standing `checked_add[T](a, b)`, whereas layout capacity calculators and binary length decoders write manual division guards (`if count > usize.MAX / elem_size { return .Err(.OutOfMemory); }`) or `(len + align - 1) / align` (which risks `len + align` overflow near `usize.MAX`) because integer primitives lack inherent `.checked_mul(rhs)` / `.div_ceil(rhs)` methods chaining naturally with `orelse`.
-   **Candidate CoreX Design(s):**
    -   Expose `@no_alloc @no_panic` inherent `.checked_add(rhs): Self?`, `.checked_sub(rhs): Self?`, `.checked_mul(rhs): Self?`, and overflow-free `.div_ceil(rhs): Self` directly on all integer primitives in `core/primitives.cx`:

        ```cx
        // Before (stdlib/cx/mem.cx:148-156, stdlib/cx/serde/json.cx:1120, stdlib/cx/serde/toml.cx:890):
        if count > usize.MAX / @size_of[T]() {
            return .Err(.OutOfMemory);
        }
        let total_bytes = count * @size_of[T]();

        // After:
        let total_bytes = count.checked_mul(@size_of[T]()) orelse return .Err(.OutOfMemory);
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (inherent integer methods lowered to `@llvm.uadd.with.overflow` / `@llvm.umul.with.overflow`).
-   **Real Call-Site Evidence:**
    -   `15` manual division-based overflow guards across `stdlib/cx/mem.cx:148-192`, `stdlib/cx/serde/json.cx:1118-1145`, `stdlib/cx/serde/toml.cx:885-912`, `stdlib/cx/encoding.cx:152, 194, 211, 318, 412, 434`, and `stdlib/cx/str.cx:5703`, plus slab/page rounding across `core/mem.cx` and `compiler/*.cx`.

### `SW-036` – Lossless Type-Erased Raw-Pointer Coercion (`*T → *opaque` & `*mut T → *mut opaque`) at FFI Boundaries

-   **Category:** `Syntax Refinement` / `Stdlib Ergonomics`
-   **Problem & Friction:**
    -   Under `ADR-31A`, raw-pointer reinterpretation moved from `as` to explicit `.cast[U]()` methods, which prevents accidental typed pointer aliasing. However, OS syscall wrappers, C ABI callbacks, and allocator interfaces take type-erased `*opaque` / `*mut opaque` (or byte-erased `*u8` / `*mut u8`) arguments, requiring explicit `.cast[opaque]()` / `.cast[u8]()` calls at every FFI boundary even though forgetting pointee type into `opaque` preserves mutability and provenance losslessly.
-   **Candidate CoreX Design(s):**
    -   Permit implicit mutability-preserving raw-pointer type erasure `*T → *opaque` and `*mut T → *mut opaque` (plus `*mut T → *opaque`) at typed parameter/initializer coercion boundaries while keeping `*opaque → *T` and `*T → *U` strictly explicit via `.cast[T]()`:

        ```cx
        // Before (stdlib/cx/cli.cx:836, 860; stdlib/cx/fs.cx:876, 877, 5623):
        _ = win32_write_console_w(handle, (&raw utf16_buf[0_usize]).cast[opaque](), len_u32, &raw mut written, .null);

        // After (lossless mutability-preserving `*u16 -> *opaque` coercion):
        _ = win32_write_console_w(handle, &raw utf16_buf[0_usize], len_u32, &raw mut written, .null);
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (`TypeChecker` bidirectional raw-pointer coercion rule when `target_pointee == .opaque_ty` and `!target_is_mut or src_is_mut`).
-   **Real Call-Site Evidence:**
    -   `150` type-erasing `.cast[opaque]()` and `.cast[u8]()` call sites across `11` modules (`stdlib/cx/fs.cx` `88`: `876, 877, 5541, 5652, 5773`; `stdlib/cx/mem.cx` `22`; `stdlib/cx/col.cx` `9`; `stdlib/cx/io.cx` `4`; `stdlib/cx/async.cx` `3`; `stdlib/cx/env.cx` `2`; `stdlib/cx/cli.cx` `2`: `836, 860`).

### `SW-037` – First-Class `UnsafeCell[T]` Interior-Mutability Primitive Replacing `(&raw self.inner).cast_mut()`

-   **Category:** `Stdlib Ergonomics` / `SAST Ergonomics`
-   **Problem & Friction:**
    -   Atomic wrappers, lock-free queues, and async waker slots mutate backing storage behind shared `&self` receivers. Under `ADR-31A`, `(&raw self.value).cast_mut()` correctly flags `unsafe` const-to-mut casting, but repeating `(&raw self.value).cast_mut()` across `core/atomic.cx` and `stdlib/cx/async.cx` conflates legitimate interior mutability (where LLVM `noalias` / `readonly` must be suppressed on `&self`) with arbitrary const-stripping casts.
-   **Candidate CoreX Design(s):**
    -   Introduce `@interior_mutable pub struct UnsafeCell[T](T);` in `core/mem.cx` exposing `@no_alloc @no_panic pub fn as_mut_ptr(&self): *mut T` (telling Tier B LLVM codegen to omit `readonly` on `&T` parameters wrapping `UnsafeCell`):

        ```cx
        // Before (core/atomic.cx:169, 177, 195, 230; stdlib/cx/async.cx:2280, 2378, 2452, 2555):
        pub fn store(&self, val: u32, order: MemoryOrder, /) {
            unsafe { atomic_store_u32((&raw self.value).cast_mut(), val, order); }
        }

        // After (explicit interior-mutability boundary + sound LLVM alias metadata):
        pub fn store(&self, val: u32, order: MemoryOrder, /) {
            unsafe { atomic_store_u32(self.value.as_mut_ptr(), val, order); }
        }
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (`1` `core/mem.cx` wrapper type + `InternPool` `has_interior_mut` flag suppressing LLVM `readonly` attribute emission).
-   **Real Call-Site Evidence:**
    -   `28` `(&raw self.<field>).cast_mut()` sites across `3` modules (`core/atomic.cx` `18`: `169, 177, 195, 230`; `stdlib/cx/async.cx` `9`: `2280, 2378, 2452, 2555`; `core/async.cx` `1`: `352`).

### `SW-038` – Optional Target-Type Parameter `[U = T]` on `cast_mut` and `cast_const` Eliminating Double-Cast Chains

-   **Category:** `Stdlib Ergonomics` / `Syntax Refinement`
-   **Problem & Friction:**
    -   Under `ADR-31A`, `.cast[U]()` preserves mutability while `.cast_mut()` and `.cast_const()` preserve pointee type `T`. Whenever FFI or intrusive container code simultaneously changes pointee type and mutability, authors must chain two pointer methods (`.cast[U]().cast_mut()` or `.cast_const().cast[u8]()`).
-   **Candidate CoreX Design(s):**
    -   Allow an optional type argument `[U = T]` on `(*T).cast_mut[U = T](): *mut U` and `(*mut T).cast_const[U = T](): *U` so `.cast_mut()` keeps its zero-arg form while `.cast_mut[Node]()` performs both steps in one call:

        ```cx
        // Before (stdlib/cx/async.cx:882, 893, 1958; stdlib/cx/col.cx:682; stdlib/cx/fs.cx:851):
        let header_ptr = raw_bytes.cast[TaskHeader]().cast_mut();

        // After:
        let header_ptr = raw_bytes.cast_mut[TaskHeader]();
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (`TypeChecker` inherent raw-pointer method dispatch accepting `0` or `1` generic type arguments on `cast_mut` / `cast_const`).
-   **Real Call-Site Evidence:**
    -   `25` chained `.cast_mut().cast[…]()` / `.cast[…]().cast_mut()` / `.cast_const().cast[…]()` sites across `8` modules (`stdlib/cx/async.cx:882, 893, 1958`, `stdlib/cx/col.cx:682`, `stdlib/cx/fs.cx:851`, `stdlib/cx/mem.cx`, `stdlib/cx/net.cx`, `stdlib/cx/sync.cx`, `stdlib/cx/test.cx`, `core/mem.cx`).

### `SW-039` – Runtime `MemoryOrder` Lowering in `@atomic_*` Intrinsics Eliminating 5-Arm `match order` Dispatch

-   **Category:** `Stdlib Ergonomics`
-   **Problem & Friction:**
    -   `ADR-26F` (`SW-021`) requires `@atomic_*` ordering operands to be compile-time `MemoryOrder` constants (matching LLVM `atomicrmw` / `load atomic` immediate ordering operands), which means wrapper functions in `core/atomic.cx` taking runtime `order: MemoryOrder` parameters must expand a 5-arm `match order { .Relaxed => …, .Acquire => …, .Release => …, .AcqRel => …, .SeqCst => … }` in every helper.
-   **Candidate CoreX Design(s):**
    -   Either accept `const order: MemoryOrder` comptime specialization on `Atomic*.load` / `store` / `fetch_*` methods or auto-lower a runtime `MemoryOrder` operand in `HIR → MIR` into the canonical 3–5 arm switch (`Acquire`/`SeqCst` for loads, `Release`/`SeqCst` for stores, 5-way for RMW/fence):

        ```cx
        // Before (6 five-arm match blocks across core/atomic.cx:59, 68, 77, 88, 99):
        match order {
            .Relaxed => @atomic_fence(.Relaxed),
            .Acquire => @atomic_fence(.Acquire),
            .Release => @atomic_fence(.Release),
            .AcqRel => @atomic_fence(.AcqRel),
            .SeqCst => @atomic_fence(.SeqCst),
        }

        // After:
        @atomic_fence(order);
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (`MIR` lowering desugars non-const `MemoryOrder` SSA values into valid per-op LLVM atomic ordering switches while rejecting invalid store-`Acquire` / load-`Release` combinations).
-   **Real Call-Site Evidence:**
    -   `6` multi-arm `match order` dispatch blocks across `core/atomic.cx:59, 68, 77, 88, 99`.

### `SW-040` – Targeted `E0215` Dominance Help Note on Final-Conjunct `:=` Bindings in Standalone `and` Chains

-   **Category:** `Docstring & IDE UX` / `Syntax Refinement`
-   **Problem & Friction:**
    -   Under `SW-035`, `(x := expr)` inside a standalone boolean `and` chain (`let ok = (a := f()) > 0 and (b := g(a)) > 0;`) is permitted on non-final conjuncts whose binding dominates subsequent right-hand conjuncts, whereas `:=` in the final conjunct outside an `if` / `while` condition header has zero dominated scope and is rejected with `E0215`. Without a targeted secondary help note explaining that final-conjunct `:=` bindings outside `if`/`while` have no subsequent conjunct to read them, authors must infer why `(a := f())` succeeded while `(b := g(a))` failed.
-   **Candidate CoreX Design(s):**
    -   Attach a secondary `help:` note on `E0215` (`stage0/src/parser.zig:15819`) whenever `:=` appears in the final operand of a standalone `and` chain suggesting either consuming the binding in a subsequent `and` conjunct or hoisting to a preceding `let` statement:

        ```cx
        // Rejected (`b` has zero dominated right-hand scope outside `if`/`while`):
        let is_valid = (a := compute_a()) > 0 and (b := compute_b(a)) > 0;

        // Accepted (consume `b` in a subsequent conjunct, or hoist `b` / inline `compute_b(a)`):
        let is_valid = (a := compute_a()) > 0 and compute_b(a) > 0;
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (`1` diagnostic help note branch in `Parser` `E0215` emission).
-   **Real Call-Site Evidence:**
    -   Surfaced during `Phase 11.4b` Stage-5 differential `SW-035` test authoring (`stage0/src/parser.zig:15819`).

### `SW-041` – Auto-Slice Method Receiver Coercion on Fixed-Size Arrays (`[T; N]` → `&[T]` / `&mut [T]`)

-   **Category:** `Syntax Refinement` / `Stdlib Ergonomics`
-   **Problem & Friction:**
    -   Fixed-size arrays `[T; N]` already coerce implicitly to `&[T]` at function parameter boundaries and under `SW-023` `arr[a..b]` range slicing, whereas calling `@no_panic` inherent slice methods such as `.get_copy(idx)`, `.get_range(a, b)`, or `.as_slice()` directly on a `[T; N]` receiver fails (`E0403`) unless authors introduce an intermediate `let view: &[T] = &arr;` binding or write `arr[0..N].get_copy(idx)`.
-   **Candidate CoreX Design(s):**
    -   Allow inherent slice method lookup on `[T; N]` receivers to auto-borrow into `&[T]` (or `&mut [T]` on `var` / `&mut [T; N]` places) whenever `[T; N]` has no shadowing fixed-array method of the same name:

        ```cx
        // Before (stdlib/cx/test.cx:272, 1144, 1204):
        let digits: &[u8] = &HEX_DIGITS_LOWER;
        let hi_hex = digits.get_copy((byte_val >> 4_u32) as usize) orelse b'0';

        // After (direct `@no_panic` slice method call on `[u8; 16]`):
        let hi_hex = HEX_DIGITS_LOWER.get_copy((byte_val >> 4_u32) as usize) orelse b'0';
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (`TypeChecker` inherent method resolution fallback coercing `[T; N]` receiver to `&[T]` / `&mut [T]`).
-   **Real Call-Site Evidence:**
    -   `5` private `[T; N] → &[T]` forwarding wrappers (`read_b`, `read_ascii_byte`, `read_byte_opt`, `subslice_bytes`) + `164` call sites across `stdlib/cx/time.cx:553, 561, 584` (`82` call sites), `stdlib/cx/ansi.cx:458` (`68` call sites), `stdlib/cx/col.cx` & `stdlib/cx/diff.cx` inline tests (`10` `&arr` slice-projection bindings), and `stdlib/cx/cli.cx:755` (`4` call sites).

### `SW-042` – Explicit Scoped Early-Drop Helper `mem.drop[T](value: own T, /)` in `core/mem` & `cx/mem`

-   **Category:** `Stdlib Ergonomics`
-   **Problem & Friction:**
    -   In CoreX MIR drop elaboration (`stage0/src/mir_sast.zig:15838`), an unmoved `own` formal parameter drops at the function's `return` terminator *after* block-level `defer` statements execute. Releasing an `AutoDrop` container (`Vec[u8]`, `String`) *before* a `defer` guard unwinds (e.g., freeing telemetry-exempt fuzz buffers before `defer exit_alloc_exempt();` or releasing buffers before unlocking a mutex) currently requires defining a private no-op sink helper `fn consume(buf: own Vec[u8], /) {}`.
-   **Candidate CoreX Design(s):**
    -   Provide canonical `@inline(always) pub fn drop[T](value: own T, /) {}` in `core/mem.cx` (re-exported by `stdlib/cx/mem.cx`) for explicit, self-documenting MVS early drops:

        ```cx
        // Before (stdlib/cx/test.cx:1109-1120, 1 private helper + 12 call sites):
        fn consume_exempt_fuzz_bytes_inner(buf: own Vec[u8], /) { _ = buf.len(); }
        fn drop_exempt_fuzz_bytes(buf: own Vec[u8], /) {
            enter_alloc_exempt();
            defer exit_alloc_exempt();
            consume_exempt_fuzz_bytes_inner(own buf);
        }

        // After:
        enter_alloc_exempt();
        defer exit_alloc_exempt();
        mem.drop(own buf);
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (`1` generic 1-line function in `core/mem.cx`; `@linear` types remain statically rejected from `mem.drop` unless `T` satisfies `AutoDrop`/`Copy`, preserving `@linear` non-droppability).
-   **Real Call-Site Evidence:**
    -   `stdlib/cx/test.cx:1109-1120` (`1` sink helper + `12` early-drop call sites across `run_fuzz_bytes`, `run_fuzz_bytes_fallible`, `run_prop_test`, and `run_prop_test_fallible`).

### `SW-043` – Parameter-Order & By-Value Scalar Symmetry Across `cx/test` `assert_eq` / `assert_str_eq` / `assert_approx_eq`

-   **Category:** `Stdlib Ergonomics`
-   **Problem & Friction:**
    -   Live `Phase 11.4d` dogfooding of `corex doc --signatures cx/test` highlighted two minor asymmetries across `stdlib/cx/test.cx:2573-2755`:
        1.  `assert_eq[T: Equatable & Debug](left: &T, right: &T, /)` requires explicit `&` borrows on both operands even for trivial `Copy` scalars (`assert_eq(&count_units[SaveError](), &1_u32);`), whereas `assert_str_eq(expected: str, actual: str)` and `assert_approx_eq[T: Float](actual: T, expected: T)` take values directly.
        2.  Parameter naming flips between `(left, right)`, `(expected, actual)` (`assert_str_eq`, `assert_bytes_eq`), and `(actual, expected)` (`assert_approx_eq`).
-   **Candidate CoreX Design(s):**
    -   Standardize parameter naming across `cx/test` assertions (`(left, right)` on symmetric equality assertions and consistent `(actual, expected)` or `(expected, actual)` on asymmetric assertions) and evaluate whether `assert_eq` should accept `Copy` values or leverage universal `&T` call-site auto-ref solely on assertion helpers.
-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (pure `stdlib/cx/test.cx` signature/docstring refinement).
-   **Real Call-Site Evidence:**
    -   `stdlib/cx/test.cx:2573, 2619, 2653, 2673, 2741` and `tests/unit/phase114d_cli_doc_ndjson_test.zig:1476-1525`.

### `SW-045` – Inherent `@no_alloc @no_panic` UTF-8 Boundary Inspection & Checked Sub-Slicing on `str`

-   **Category:** `Stdlib Ergonomics`
-   **Problem & Friction:**
    -   `[T]` already exposes `@no_alloc @no_panic` `.get_range(start, end): &[T]?` (`SW-009`), whereas `str` lacks an inherent boundary-checked `.get_range(start, end): str?` or `.is_char_boundary(idx)` / `.floor_char_boundary(idx)` API. Terminal width/truncation engines, diagnostic span renderers, and RFC 3339 / RFC 9557 parsers must define private `@std_cap_boundary(clears: [unsafe_op])` wrappers calling `@str_from_utf8_unchecked` and hand-rolled `(bytes[idx] & 0xC0_u8) != 0x80_u8` loops.
-   **Candidate CoreX Design(s):**
    -   Expose `@no_alloc @no_panic` inherent methods `is_char_boundary(&self, idx: usize, /): bool`, `floor_char_boundary(&self, idx: usize, /): usize`, `ceil_char_boundary(&self, idx: usize, /): usize`, and `get_range(&self, start: usize, end: usize, /): str?` directly on `str`:

        ```cx
        // Before (stdlib/cx/cli.cx:760-769, 1084-1092; stdlib/cx/time.cx:590-600):
        @std_cap_boundary(clears: [unsafe_op])
        fn subslice_str(text: str, start: usize, end_idx: usize, /): str {
            let sub: &[u8] = subslice_bytes(text.as_bytes(), start, end_idx);
            if sub.is_empty() {
                return "";
            }
            return unsafe { @str_from_utf8_unchecked(sub) };
        }

        // After (zero `unsafe`, `@no_alloc @no_panic` UTF-8 boundary check):
        let sub_text: str = text.get_range(start, end_idx) orelse "";
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (pure inherent `str` methods checking `start <= end <= self.len()` and `(byte as i8) >= -0x40_i8` UTF-8 lead/ASCII boundaries in $O(1)$, tree-shaken when unused).
-   **Real Call-Site Evidence:**
    -   `6` private `@str_from_utf8_unchecked` sub-slice helpers (`subslice_str` in `stdlib/cx/cli.cx:760-769`, `subslice_utf8_safe` in `stdlib/cx/ansi.cx:1786-1807`, `ascii_subslice_as_str` in `stdlib/cx/time.cx:589-600`, `bytes_to_str_opt` in `stdlib/cx/path.cx:456-463`, `slice_raw_str` in `stdlib/cx/uri.cx:130-135`, and `subslice_ascii_str` in `stdlib/cx/diff.cx:182-192`) with `58` direct call sites across `cli.cx`, `ansi.cx`, `time.cx`, `path.cx`, `uri.cx`, and `diff.cx`, plus `14` raw `@str_from_utf8_unchecked` slice reconstructions in `cli.cx`, `ansi.cx`, `encoding.cx:175, 200, 390, 421`, and `str.cx:5526, 5576, 5757`.

### `SW-046` – `ComptimeStrBuilder.push_utf8(bytes: &[u8], /): bool` for Stack Byte-Buffer → `.rodata` `str` Assembly

-   **Category:** `Stdlib Ergonomics`
-   **Problem & Friction:**
    -   `cx/meta.ComptimeStrBuilder` (`SW-027`) supports `.push_str(s)` and `.push_char(c)`, but when `comptime` code formats ASCII/UTF-8 bytes into a stack `[u8; N]` buffer (such as SGR escape transitions in `cx/ansi.S.const_str` or sanitized shell identifiers in `cx/cli`), authors must copy bytes one scalar at a time via `while idx < len { builder.push_char(buf[idx] as char); idx += 1; }` (which also widens `0x80..=0xFF` bytes as Latin-1 codepoints instead of validating UTF-8).
-   **Candidate CoreX Design(s):**
    -   Add `pub comptime fn push_utf8(&mut self, bytes: &[u8], /): bool` (appending validated UTF-8 bytes in bulk and returning `false` on malformed UTF-8) and `pub comptime fn push_ascii_repeat(&mut self, ascii_byte: u8, count: usize, /)` to `ComptimeStrBuilder`:

        ```cx
        // Before (stdlib/cx/ansi.cx:3462-3473; stdlib/cx/cli.cx:1533-1542, 1600-1610):
        var open_idx = 0_usize;
        while open_idx < open_len {
            builder.push_char(read_b(&open_buf, open_idx) as char);
            open_idx += 1_usize;
        }

        // After:
        _ = builder.push_utf8(open_buf.get_range(0_usize, open_len) orelse b"");
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (`2` `comptime` helper methods on `ComptimeStrBuilder` in `stdlib/cx/meta.cx`).
-   **Real Call-Site Evidence:**
    -   `6` byte-by-byte `push_char` loops across `stdlib/cx/ansi.cx:3463-3474` (`S.const_str` prefix & reset SGR buffers) and `stdlib/cx/cli.cx:1535-1602, 1759-1789` (`ct_spaces`, `ct_pad_right`, `ct_ident_sanitized`, and `ct_highlight_controls`).

### `SW-047` – Inline Value/Type Sub-Modules (`pub mod S { pub mod BG { … } }`) Eliminating Empty Namespace ZST Structs

-   **Category:** `New Syntax` / `Syntax Refinement`
-   **Problem & Friction:**
    -   Under `DR-30` (`1 File == 1 Module`, retiring both `mod foo;` and inline `mod foo { … }` via `E0250`), hierarchical constant and helper namespaces inside a single cohesive `.cx` module – such as `STD-08`'s `S.BOLD`, `S.BR.RED`, `S.BG.BLACK`, and `S.BG.BR.BLUE` style groups in `stdlib/cx/ansi.cx` – must be modeled via dummy empty zero-sized `struct` types (`S`, `BrStyles`, `BgStyles`, `BgBrStyles`) paired with `pub const BR: BrStyles = BrStyles {};`, boilerplate `impl TrivialDrop` blocks, and special-case `TypeChecker.isStaticConstReceiverAst` (`stage0/src/type_system.zig:46241, 46313`) value-to-associated-`const` lookup.
-   **Candidate CoreX Design(s):**
    -   Permit purely lexical, file-local inline sub-modules `pub mod Name { … }` (while keeping file-loading `mod foo;` banned under `DR-30` so filesystem-to-module discovery remains a strict 1-to-1 bijection):

        ```cx
        // Before (4 dummy ZST structs + 4 TrivialDrop impls + 3 ZST consts in stdlib/cx/ansi.cx:296-308, 2351-2357, 3193-3286):
        pub struct BrStyles {}
        pub struct BgBrStyles {}
        pub struct BgStyles {}
        pub struct S {}
        impl BgStyles { pub const BR: BgBrStyles = BgBrStyles {}; }
        impl S { pub const BR: BrStyles = BrStyles {}; pub const BG: BgStyles = BgStyles {}; }

        // After (zero dummy types, zero TrivialDrop impls, zero isStaticConstReceiverAst special cases):
        pub mod S {
            pub const BOLD: Style = …;
            pub mod BR { pub const RED: Style = …; }
            pub mod BG {
                pub const BLACK: Style = …;
                pub mod BR { pub const BLUE: Style = …; }
            }
        }
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (`kw_mod` is already reserved in `TokenSet128`; `Parser` accepts braced `mod Name { … }` lexical `module_scope` containers while keeping `mod foo;` rejected via `E0250`; `corex fmt`, `corex doc`, and `corex lsp` reuse existing qualified `SymbolKind.module_sym` resolution without `isStaticConstReceiverAst`).
-   **Real Call-Site Evidence:**
    -   Eliminates `9` dummy empty ZST namespace/dispatch structs (`BrStyles`, `BgBrStyles`, `BgStyles`, `S`, `Term` in `stdlib/cx/ansi.cx:296-312`; `Hex`, `Base64` in `stdlib/cx/encoding.cx:18, 55`; `PtrWidthOps64`, `PtrWidthOps32` in `stdlib/cx/path.cx:179, 194`), `7` `impl TrivialDrop` blocks, `3` ZST value constants (`stdlib/cx/ansi.cx:3233, 3283, 3285`), and `TypeChecker.isStaticConstReceiverAst` (`stage0/src/type_system.zig:46241, 46313`).

### `SW-048` – Inherent `@no_alloc @no_panic` Checked Slice Element Write (`[T].set(&mut self, idx: usize, val: own T, /): bool`)

-   **Category:** `Stdlib Ergonomics`
-   **Problem & Friction:**
    -   `SW-009` (`DR-26` `ADR-26F`) added `@no_alloc @no_panic` `[T].get_copy(idx): T?` and `[T].get_mut(idx): (&mut T)?`, eliminating Pentagon bounds traps on reads without `unsafe`. However, writing a single element into `&mut [T]` under `@no_panic` still requires either a 3-line `if slice.get_mut(idx) is .Some(slot) { slot.* = val; }` block or a module-private `@std_cap_boundary(clears: [unsafe_op]) fn write_u8_at(…)` wrapper around `unsafe { slice.as_mut_ptr().add(idx).write(val); }`.
-   **Candidate CoreX Design(s):**
    -   Add `@no_alloc @no_panic pub fn set(&mut self, idx: usize, val: own T, /): bool` directly on `[T]` (returning `true` when `idx < self.len()` and `false` out of bounds without panicking):

        ```cx
        // Before (stdlib/cx/diff.cx:158, 168, 1361; stdlib/cx/str.cx:5517, 5740, 5748):
        if dst.get_mut(write_pos) is .Some(slot) {
            slot.* = byte_val;
        }

        // After (zero `unsafe`, 1 expression, `@no_alloc @no_panic`):
        _ = dst.set(write_pos, byte_val);
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (`1` inherent `[T]` slice method symmetric to `get_mut` / `get_copy`).
-   **Real Call-Site Evidence:**
    -   `22` `if slice.get_mut(idx) is .Some(slot) { slot.* = …; }` blocks + `7` private `write_*_at` helpers across `stdlib/cx/diff.cx` (`18`: `158, 168, 1361, 1374, 1449-1561, 1950-2070`), `stdlib/cx/str.cx` (`3`: `5517, 5740, 5748`), `stdlib/cx/uri.cx` (`1`: `123`), `stdlib/cx/encoding.cx:73`, `stdlib/cx/path.cx:373`, `stdlib/cx/env.cx:244`, and `stdlib/cx/fs.cx:1032`.

### `SW-049` – Built-In `Vec[u8].as_writer(&mut self): Writer` & `ArenaWriter` in `cx/io` Eliminating Private `WriterVTable` Sink Structs

-   **Category:** `Stdlib Ergonomics`
-   **Problem & Friction:**
    -   `cx/io` provides `SliceWriter` over fixed `&mut [u8]` buffers, whereas streaming formatters and codecs (`unified_diff_in`, `write_percent_encoded` -> `String`/`Arena` helpers) that stream through `cx/io.Writer` into a growable `Vec[u8]` or bump `Arena` must each define a private ~45-LOC `WriterVTable` adapter struct (`ArenaDiffSink` in `stdlib/cx/diff.cx:214-273`, `UriVecSink` in `stdlib/cx/uri.cx:268-304`).
-   **Candidate CoreX Design(s):**
    -   Provide `Vec[u8].as_writer(&mut self): Writer` (or `VecWriter`) and `ArenaWriter` directly in `cx/io` so any `write_*(out: Writer, …)` engine composes with `Vec[u8]` and `Arena` in 1 line with zero private `WriterVTable` boilerplate:

        ```cx
        // Before (45 LOC private WriterVTable struct in stdlib/cx/diff.cx:214-273 & stdlib/cx/uri.cx:268-304):
        var sink = ArenaDiffSink.new(arena);
        write_unified_diff(sink.as_writer(), old_text, new_text, options: options) catch {};
        return sink.finish_str();

        // After:
        var writer = ArenaWriter.new(arena);
        write_unified_diff(writer.as_writer(), old_text, new_text, options: options) catch {};
        return writer.into_str();
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (pure `stdlib/cx/io.cx` writer adapter, tree-shaken when unused).
-   **Real Call-Site Evidence:**
    -   `2` duplicate `WriterVTable` byte-accumulator structs (`ArenaDiffSink` in `stdlib/cx/diff.cx:214-273` and `UriVecSink` in `stdlib/cx/uri.cx:268-304`, `~95` savable LOC).

### `SW-050` – Scoped `for`-Loop Auto-Finalization Protocol for `@linear` Fallible Iterators (`WalkIter` / `GlobIter` / `DirIter`)

-   **Category:** `New Syntax` / `Stdlib Ergonomics`
-   **Problem & Friction:**
    -   Descriptor-holding filesystem iterators (`WalkIter` in `stdlib/cx/fs.cx:621-624`, `GlobIter` in `stdlib/cx/fs.cx:627-639`, and `DirIter` in `stdlib/cx/fs.cx:269-273`) are `@linear` so open directory descriptors cannot leak (`E0304`) on early `break`, `return`, or `?` error propagation. However, because CoreX `for entry in iter` currently expects non-`@linear` `Option[Item]` progression without an automatic loop-exit `.close(own self)` hook or fallible `Item?!E` unpacking, every traversal loop must manually pair `var it = root.walk()?; defer it.close();` with a manual `while` + `match` / `catch` loop.
-   **Candidate CoreX Design(s):**
    -   Extend `for` desugaring with a zero-overhead scoped `@linear` fallible iterator protocol (`ScopedLinearIterator`: `fn next(&mut self): Item?!Err` + `fn close(own self)`), automatically wrapping the loop body in `defer iter.close();` so `break`, `return`, and `?` discharge the `@linear` obligation on every exit edge:

        ```cx
        // Before (stdlib/cx/fs.cx:18219-18259 & docs/COMPARISONS.md:738-743):
        var walker: WalkIter = tree_src.walk(skip_hidden: true, sort_entries: true)?;
        defer walker.close();
        while walker.next()? is .Some(w_entry) {
            if w_entry.info.is_dir() and w_entry.path.as_path().name() == .Some("pruned_sub") {
                walker.skip_current_dir();
                continue;
            }
            if w_entry.info.is_file() {
                walked_files +%= 1_usize;
            }
        }

        // After (deterministic `defer` descriptor close on normal exit, `break`, `return`, and `?`):
        for entry in own? tree_src.rglob("*.cx", skip_hidden: true)? {
            walked_files +%= 1_usize;
        }
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (reuses `for`, `in`, `own`, and `?`; `HIR` desugars `for pat in [own?] expr` on `@linear` `T?!E` iterators into a block-scoped binding with `defer __iter.close();` verified by existing Pass-2 `@linear` CFG checking).
-   **Real Call-Site Evidence:**
    -   `3` `@linear` fallible OS-descriptor iterators defined in `stdlib/cx/fs.cx` (`DirIter` at `269-273, 16655-16714`, `WalkIter` at `621-624, 15984-16002`, and `GlobIter` at `627-639, 16004-16050`), exercised across `11` manual `while … next() … close()` loops in `stdlib/cx/fs.cx:18176-18184, 18219-18260`, `docs/COMPARISONS.md:738-743`, and `tests/unit/phase114f_std09_test.zig:1951-2055, 2248-2266`.

---

## 3. Decided & Rejected Ledger

| ID | Proposal Summary | Decision | Rationale / Canonical Reference |
| :--- | :--- | :--- | :--- |
| `SW-001` | Structured `/\|` parameter (`: name:`, `: T:`) & intra-doc `[SymbolPath]` docstring micro-grammar with auto-sorting, lints & bidirectional `F2` rename | Approved & Implemented | `DR-27` `ADR-27A`–`27D` (`Phase 11.4c`: zero-copy `@soa` `DocAst` (`0` `TokenKind` delta), `corex fmt` `O(P)` signature-order sorting & `<= 150`-col `+4`-space hanging-indent wrapping, `W0213`–`W0215`, `W0415`–`W0417`, `W0420`–`W0421`, `corex lsp` structured hover, snippet completion, `documentation` semantic tokens, and bidirectional `F2` rename across code, `.named_arg` call labels, and `/\|`/`/#`). |
| `SW-002` | Structured `/\|` return (`=>`), `T!E` error-variant (`! Variant:` / `! Outer.Inner:`), `T?` (`?`) & `unsafe:` contract docstrings with error-set validation | Approved & Implemented | `DR-27` `ADR-27A`–`27D` + `DR-29` `ADR-29C` (`Phase 11.4c`: `/\| =>` return semantics with `/\| ->` recovery, inductive `@from` / `@derive(From)` `! Variant:` verification & sorting (`W0418`, `W0419`), `?` `.None` & `unsafe:` contracts, `RuleMask64` at `64 / 64` rules (`RuleId 47..56`), plus `DR-33` `use ./fs & .FsError;` & universal single-symbol `{…}` unwrapping). |
| `SW-003` | Multi-target `impl` blocks over closed `\|` type unions (`impl [Trait for] T1 \| T2 \| …`) | Approved & Implemented | `DR-26` `ADR-26B` (`ADR-26B.1`, `Phase 11.4a`: `AstArena.getImplDeclView`, per-target coherence & HIR/MIR expansion, `E0442`–`E0443`, `UR-26-01` `corex upgrade` merge, `corex fmt` & `corex lsp` multi-target navigation/rename). |
| `SW-004` | Compact, de-noised hover contract & stack footer (`<sub>` + theme-native CSS variable, dropping `(verified)`) | Approved & Implemented | `stage0/src/lsp_server.zig` (`appendFnHoverContractBullets`) + `../vscode-ext-corex/src/extension.ts` (`toVsDoc` with `supportHtml: true`, `var(--vscode-descriptionForeground)` in Light/Dark themes and un-dimmed High Contrast). |
| `SW-005` | Civil calendar, timezone & zero-allocation date/time formatting in `cx/time` | Approved & Implemented | `STD-08` `ADR-STD08-E` (`Phase 11.4e`: Neri–Schneider EAF $O(1)$ `CivilDate` (`4 B`), `CivilTime` (`8 B`), `UtcOffset` (`4 B`), `DateTime` (`16 B`), and `Weekday` (`1 B`) across `-9999-01-01..=9999-12-31`, zero-`libc` POSIX `TZif` v1–v4 + Win32 `GetDynamicTimeZoneInformation` returning `UtcOffset.UTC` under `--sim`, and unified zero-alloc RFC 3339 / RFC 9557 codecs shared with `cx/serde/toml`). |
| `SW-006` | Statement-terminated braced control flow (`if` / `match` / `loop` / `for` / `while` / `{ … }`) before next-line `(expr)` / `[expr]` | Approved & Implemented | `DR-26` `ADR-26A` (`Phase 11.4a`: `Parser` statement-block postfix termination + `E0243` diagnostic recovery + `UR-26-03` trailing-semicolon cleanup). |
| `SW-007` | Safe borrow-propagating `match` ergonomics on `&Enum` & `@repr(C)` tagged unions | Approved & Implemented | `DR-26` `ADR-26E` (`Phase 11.4b`: transparent `match &Enum` outer deref with explicit `&x` / `&mut x` payload borrows and `E0446` diagnostics across native and `@repr(C)` tagged enums). |
| `SW-008` | First-class AI-agent toolchain, token-minimal NDJSON/SARIF diagnostics, `< 5 ms` `corex doc` & embedded `--llm-guide` | Approved & Implemented | `DR-28` `ADR-28A`–`28D` (`Phase 11.4d`: `--format=pretty\|ndjson\|json\|sarif` across `check`/`build`/`test`/`upgrade` (`E0022`), `150–400 B` `Span4` + `DR-17` `wit` + `TransactionalPatcher` `fixes` + `"fixed": true` audit retention, `--fix-code`, `--max-errors`, `<= 250`-token `--explain`, `--fuzz-input=<hex>`, `< 1 ms` `.cxd` / `< 4 ms` CST `corex doc` (`E0021`) with 1-turn inline `T!E` variant expansion & `FnRegionSummary` contracts, `<= 4 KiB` raw-DEFLATE `.rodata` `corex doc --llm-guide` enforced by 5 drift gates, and zero-sprawl `corex init [--agents]`). |
| `SW-009` | Safe `@no_panic` inherent slice indexing (`get_copy` / `get_range`) & `&[]` empty slice coercion | Approved & Implemented | `DR-26` `ADR-26F` (`Phase 11.4b`: `@no_alloc @no_panic` `[T].get`, `get_mut`, `get_copy`, `get_range`, `get_range_mut` + bidirectional `&[] → &[T]` empty slice coercion). |
| `SW-010` | Canonical null raw-pointer constructor (`.null` / `(*T).null`) vs. `@default_init[*T]()` | Approved & Implemented | `DR-26` `ADR-26F` (`Phase 11.4b`: contextual `.null` and `(*[mut] T).null` strictly on nullable raw pointers `*T` / `*mut T`, rejecting safe references via `E0449`). |
| `SW-011` | `@cfg(key != "value")` inequality predicate support | Approved & Implemented | `DR-26` `ADR-26A` (`Phase 11.4a`: `!=` inequality in `@cfg` AST/manifest evaluation + `UR-26-03` `corex upgrade` rewrite). |
| `SW-012` | `@linear` obligation discharge along `errdefer` + `?` early-return paths | Approved & Implemented | `DR-26` `ADR-26E` (`Phase 11.4b`: split-edge `errdefer` Pass-2 `@linear` CFG verification, `E0447` conflict diagnostic, and `W0336` `unreachable-errdefer` at `RuleId 46`). |
| `SW-013` | Static `.data.rel.ro` promotion for `&CONST_VTABLE` globals & typed optional `fn` slots on `ReactorVTable` | Approved & Implemented | `DR-26` `ADR-26D` (`Phase 11.4b`: relocation-safe `.data.rel.ro` / `__DATA_CONST,__const` / `.rdata` promotion + typed `(extern "C" fn(…): i32)?` `ReactorVTable` slots). |
| `SW-014` | Fat-arrow single-expression function bodies (`fn sig: T => expr;`) replacing `= expr;` | Approved & Implemented | `DR-26` `ADR-26A` (`Phase 11.4a`: `=> expr;` value-returning single-expression bodies, `E0241`–`E0242`, `W0211` `RuleId 44`, `UR-26-00`). |
| `SW-015` | Inherent `Option[T].take(&mut self): T?` & `Option[T].replace(&mut self, val: own T, /): T?` for non-`Copy` / `@linear` slots | Approved & Implemented | `DR-26` `ADR-26E` (`Phase 11.4b`: MVS inherent `T?.take` and `T?.replace` lowered via `MirIntrinsicKind.place_replace` across all 4 backends). |
| `SW-016` | Fixed-size arrays of non-`Copy` / `@linear` optionals (`[.None; N]` init & `for elem in own fixed_array`) | Approved & Implemented | `DR-26` `ADR-26E` (`Phase 11.4b`: payloadless `const`-variant `[.None; N]` repeat initialization + element-wise `for x in own fixed_arr` `@linear` obligation discharge). |
| `SW-017` | Fixed-size slice-to-array projection & endian word helpers (`slice.chunk_at[N]` / `read_le_u64`) | Approved & Implemented | `DR-26` `ADR-26F` (`Phase 11.4b`: `@no_alloc @no_panic` `[T].chunk_at[N]` / `chunk_at_mut[N]` and `[u8].{read,write}_{le,be}_u{16,32,64,128}`). |
| `SW-018` | `@simd_store_unaligned(dst_ptr, vec_val)` intrinsic symmetric to `@simd_load_unaligned` | Approved & Implemented | `DR-26` `ADR-26F` (`Phase 11.4b`: `@simd_store_unaligned[T, N]` intrinsic across `MirVm`, C99, and `align 1` LLVM vector stores, `E0450`). |
| `SW-019` | Non-`@linear` rest pattern (`..`) in `@linear` struct destructuring & multi-slot `with` struct-literal lookahead | Approved & Implemented | `DR-26` `ADR-26A` (`Phase 11.4a`: `TypeChecker` / `MIR` omitted `AutoDrop` field destruction on `@linear` `..` rest patterns + balanced-brace `with` `StructLit` disambiguation + `UR-26-03`). |
| `SW-020` | Region-free error provenance on pointer-free `Result` error types (`E0306` precision) | Approved & Implemented | `DR-26` `ADR-26E` (`Phase 11.4b`: Pass-3 downcast provenance stripping in `mir_sast.zig` whenever extracted variant payload `E` carries zero pointers/regions). |
| `SW-021` | Typed `MemoryOrder` / contextual `.Relaxed`..`.SeqCst` arguments in `@atomic_*` intrinsics | Approved & Implemented | `DR-26` `ADR-26F` (`Phase 11.4b`: 5-variant contextual `core.atomic.MemoryOrder` on `@atomic_*` ordering parameters; `Consume` retired via `E0448`). |
| `SW-022` | Structural pointee equality (`==` / `!=`) on `&T` & `Option[&T]` when `T: Equatable` | Approved & Implemented | `DR-26` `ADR-26F` (`Phase 11.4b`: structural pointee equality on `&T` / `&mut T` + `@ptr_eq(a, b)` for explicit address identity). |
| `SW-023` | Auto-borrow fixed-array range slicing (`arr[a..b]`) & `[u8; N] == b"…"` byte-literal equality | Approved & Implemented | `DR-26` `ADR-26F` (`Phase 11.4b`: expected-slice auto-borrowing on `arr[a..b]` + symmetric `[u8; N]` / `&[u8]` `b"…"` equality). |
| `SW-024` | Compile-time type reification (`@Type(meta_id)`) & safe enum variant reflection (`@variant_*` / `EnumInfo`) | Approved & Implemented | `DR-26` `ADR-26C` (`Phase 11.4b`: body-scoped `@Type(const id: MetaTypeId)` with `E0444` signature firewall, layout-complete `EnumInfo`/`VariantInfo`, and `@variant_{tag,init,field,extract}` `E0523`, deleting `-2,839` net raw-pointer reflection LOC across `cli.cx`, `serde.cx`, and `test.cx`). |
| `SW-025` | Implicit `T → .Some(T)` value lifting on optional `T? = .None` `@attribute_schema` keys | Approved & Implemented | `DR-26` `ADR-26D` (`Phase 11.4b`: scoped `@attribute_schema` `T → .Some(val)` coercion + `W0212` `redundant-attr-some` at `RuleId 45`). |
| `SW-026` | Wrapping & saturating compound assignment operators (`+%=`, `-%=`, `*%=`, `+\|=`, `-\|=`, `*\|=`) | Approved & Implemented | `DR-26` `ADR-26B` (`ADR-26B.2`, `Phase 11.4a`: `TokenKind` `115..120`, 14-tier Pratt lowering, `UR-26-02` `corex upgrade` rewrite). |
| `SW-027` | `comptime` string accumulation & `f"…"` `: str` target-type propagation | Approved & Implemented | `DR-26` `ADR-26D` (`Phase 11.4b`: `comptime` `lhs = f"…"` `: str` expected-type propagation, `E0445`, and `cx.meta.ComptimeStrBuilder`). |
| `SW-033` | Require explicit `return expr;` in all braced `{ … }` non-`unit` `fn`/method bodies (banning implicit tail returns) | Approved & Implemented | `Phase 11.4b`: 1-liner functions use `fn sig: T => expr;`; braced `{ … }` value functions require explicit `return expr;` (`MachineApplicable` `return …;` quick-fix, retiring `W0209` Case B while keeping value blocks in `if`/`else`, `match` arms, and `let x = { … };`). |
| `SW-034` | `cx/str.plural(count, singular, /, plural_form = "", *, include_count = true)` & stdlib default/keyword-parameter consolidations | Approved & Implemented | `STD-08` `ADR-STD08-C`–`D` (`Phase 11.4e`: zero-alloc `PluralDisplay` (`y`→`ies`, `s`/`x`/`z`/`ch`/`sh`→`es`, optional irregular override, `include_count`) + consolidating `json.{to_string,to_slice,to_str}(*, pretty = false)`, `File.open(*, options = …)`, `sim.run(*, config = …)`, and `str`/`String` `*, ignore_ascii_case = false`). |
| `SW-035` | Unified strict left-to-right bounded `:=` scoping across `f"…"`, positive `and` chains, `match` headers, and call/initializer lists | Approved & Implemented | `Phase 11.4b`: bare `{[var] x [: T] := expr[:spec]}` in top-level `f"…"` holes + parenthesized `([var] x [: T] := expr)` across `f"…"`, standalone positive `and` chains, `match (x := expr) { … }`, and call/struct/tuple/array lists; strictly left-to-right, zero outer-scope leakage, reverse-LIFO `AutoDrop`, and `W0402` + `unusedRanges`. |
| `SW-044` | Canonical `@no_alloc @no_panic` hexadecimal & Base64 byte-slice encoding/decoding | Approved & Implemented | `STD-09` `ADR-STD09-C` (`Phase 11.4f`: `0 B`-LUT constant-time ALU `Hex` & 4-variant `RFC 4648` §3.5 canonical zero-pad-bit `Base64` in Tier-2 `PURE` `stdlib/cx/encoding.cx`, consolidating duplicate hex/Base64 codecs across `ansi.cx`, `test.cx`, and `test/fuzz.cx`). |
