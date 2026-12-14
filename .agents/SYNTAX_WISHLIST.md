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

### `SW-001` – Structured `/|` Parameter & Field Docstring Syntax with Hover Formatting, Auto-Sorting & Lint Validation

-   **Category:** `Docstring & IDE UX` (User-Requested Priority)
-   **Problem & Friction:**
    -   Currently (`docs` skill §1), `/|` docstrings use free-form prose and deliberately ban `@param` type lists so parameter types are not duplicated. However, multi-parameter functions, `@constructor` items, and `struct` declarations still need a clean, canonical way to attach a short 1-line explanation to each parameter without repeating its type, default value, or `/` & `*` zone (which already appear in the signature block of the `corex lsp` hover tooltip).
    -   Free-form prose parameter explanations drift out of order when parameters are reordered or renamed, and render as unaligned paragraphs in IDE hover tooltips.
-   **Candidate CoreX Design(s):**
    -   Introduce a lightweight, type-free parameter doc marker inside `/|` blocks (exact sigil/syntax to be chosen via first-principles design – e.g., `/| - param_name: description`, `/| @param param_name: description`, or `/| [param_name] description`):

        ```cx
        /| Copies up to `count` elements from `src` into `dst`, returning bytes written.
        /|
        /| - dst: Destination buffer receiving copied elements.
        /| - src: Source slice read from index `0`.
        /| - count: Maximum number of elements to transfer.
        pub fn copy_bounded[T: Copy](dst: &mut [T], src: &[T], count: usize) -> usize { … }
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (parsed strictly inside `TriviaKind.doc_comment` `/|` lines).
    -   **`corex lsp` & `vscode-ext-corex`:** Renders a clean two-column or bulleted **Parameters** section inside hover tooltips (`param_name` + prose description only – zero redundant types), provides autocomplete for undocumented parameter names inside `/|`, highlights parameter tokens distinctly in `/|` comments, and updates documented parameter names automatically during `F2` rename.
    -   **`corex fmt`:** Automatically sorts parameter doc entries inside `/|` to match the exact parameter declaration order in the signature.
    -   **`corex check` (`W0xxx`):** Emits a warning (with Jaro–Winkler typo suggestion) if a `/|` parameter entry names a non-existent parameter or duplicates an entry.
-   **Real Call-Site Evidence:**
    -   Immediately applicable across `614+` multi-parameter `pub fn` and method items across `core/*.cx` and `stdlib/cx/*.cx` (`+129` in `Phase 11.2a`, `+116` in `Phase 11.2b`, and `+118` in `Phase 11.3`: `serde.cx` `62` (`2979, 7104, 12471, 13543`), `test.cx` `31` (`2054, 3614, 5126`), `cli.cx` `14` (`2517, 3535, 5466`), `bench.cx` `11` (`1321, 1342, 1418`)).

### `SW-002` – Structured `/|` Return Value & `T!E` Error-Variant Docstring Syntax with Hover & Error-Set Validation

-   **Category:** `Docstring & IDE UX` (User-Requested Priority)
-   **Problem & Friction:**
    -   Companion to `SW-001`: functions returning non-trivial values or `T!E` error unions (`AllocError`, `IoError`, `ParseIntError`, etc.) currently describe return semantics and error conditions in unstructured prose inside `/|`, which neither renders as structured **Returns** / **Errors** sections in `corex lsp` hover cards nor checks whether the documented error variants actually match `E`.
-   **Candidate CoreX Design(s):**
    -   Pair `SW-001` with dedicated, type-free return and per-error-variant `/|` markers (exact syntax to be evaluated alongside `SW-001` so parameters, returns, and errors form one cohesive `/|` micro-grammar):

        ```cx
        /| Parses a base-`radix` signed integer from `input`.
        /|
        /| - input: UTF-8 byte slice without leading whitespace.
        /| - radix: Numeric base in `2..=36`.
        /| -> Parsed integer value in target type `T`.
        /| ! Empty: `input` has length `0`.
        /| ! InvalidDigit: Encountered a byte outside `0..radix`.
        /| ! Overflow: Value exceeds `T.MIN..=T.MAX`.
        pub fn parse_int_radix[T: Signed](input: str, radix: u32) -> T!ParseIntError { … }
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (parsed inside `/|` doc comments).
    -   **`corex lsp` & `vscode-ext-corex`:** Renders structured **Returns** and **Errors** sections in hover tooltips (without repeating `T` or `ParseIntError`), autocompletes `E`'s enum variants inside `/|`, and updates variant names on `F2` rename.
    -   **`corex fmt`:** Canonically orders `/|` sections (`Summary` → `Parameters` → `Returns` → `Errors`) and sorts error entries to match `enum E`'s variant declaration order.
    -   **`corex check` (`W0xxx`):** Warns if a `/|` error marker is attached to a non-fallible function or names a variant absent from `E`.
-   **Real Call-Site Evidence:**
    -   Immediately applicable across `493+` fallible `T!E` / `T?` functions across `stdlib/cx/` (`+105` in `Phase 11.2a`, `+95` in `Phase 11.2b`, and `+213` in `Phase 11.3` across `CliError`, `SerdeError`, `ArbitraryError`, and `IoError`: `serde.cx` `143`, `test.cx` `33`, `cli.cx` `32`, `bench.cx` `5`).

### `SW-005` – Civil Calendar, Timezone & Zero-Allocation Date/Time Formatting in `cx.time`

-   **Category:** `Stdlib Ergonomics` (User-Requested)
-   **Problem & Friction:**
    -   `STD-02` (`Phase 11.2a` `stdlib/cx/time.cx`) specifies monotonic `Instant`, `Duration`, and raw UTC epoch `SystemTime` required to self-host `compiler/*.cx`, but does not yet include civil calendar types (`Date`, `Time`, `DateTime`, `UtcOffset`) or human-readable ISO-8601 / RFC 3339 / pattern formatting and parsing (`Display`, `f"{dt}"`).
-   **Candidate CoreX Design(s):**
    -   Extend `cx.time` (either alongside `Phase 11.2a` if compact and `libc`-free, or in an early `0.x` `cx.time` wave) with Hinnant civil-from-days `Date` / `Time` / `DateTime` / `UtcOffset` value types (`Copy`, zero heap allocation), RFC 3339 / ISO-8601 `parse` & `Display` formatting, and `FmtSpec` integration (`f"{now:%Y-%m-%d %H:%M:%S}"` or canonical specifiers).
-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (pure `stdlib/cx/time.cx` types and traits; unused calendar helpers tree-shake to `0` bytes).
-   **Real Call-Site Evidence:**
    -   `stdlib/cx/serde.cx:8891-9016` (`126`-LOC `try_classify_toml_datetime` hand-rolled RFC 3339 / TOML v1.1 date-time validator), plus `corex lsp` trace/log timestamps, `corex test` / `corex bench` run reports, and `pkg_cache` metadata.

### `SW-007` – Safe Borrow-Propagating `match` Ergonomics on `&Enum` & `@repr(C)` Tagged Unions

-   **Category:** `Syntax Refinement`
-   **Problem & Friction:**
    -   Matching on a shared or mutable reference to a non-`Copy` enum (`self: &CowStr` where `CowStr` holds `Owned(String)`) currently lacks safe `&payload` / `&mut payload` variant projection across `@repr(C)` tagged enums, forcing manual `unsafe` pointer-offset calculations (`payload_off` in `stdlib/cx/str.cx:3082-3091, 3754-3762`) to borrow the inner `String` without moving it.
-   **Candidate CoreX Design(s):**
    -   Support explicit `&binding` / `&mut binding` pattern bindings (or Rust-RFC-2005-style borrow propagation when matching `&Enum` / `&mut Enum`), projecting a lifetime-checked `&T` / `&mut T` directly to the variant payload across both native and `@repr(C)` tagged enums:

        ```cx
        // Before (requires unsafe payload_off pointer math in stdlib/cx/str.cx:3082-3091 & 3754-3762):
        match self.* {
            .Borrowed(slice) => .Borrowed(slice),
            .Owned(_) => .Owned(unsafe { ((&raw self.* as *u8).add(payload_off) as *String).*.clone() }),
        }

        // After (100% safe MVS borrow projection):
        match self {
            .Borrowed(slice) => .Borrowed(slice.*),
            .Owned(&owned_str) => .Owned(owned_str.clone()),
        }
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (uses existing `&` / `&mut` in `Pattern` + `MIR` variant-field `.place_addr` projection).
    -   **`MIR` SAST:** Propagates the scrutinee's loan provenance directly onto `&owned_str` (`Pass 2` NLL + `Pass 3` region escape).
-   **Real Call-Site Evidence:**
    -   `stdlib/cx/str.cx:3082-3091, 3754-3762` (`CowStr`), plus recursive/owned ADTs across `cx.io`, `cx.serde.JsonValue`, `cx.serde.TomlValue`, and `compiler/*.cx` AST/HIR enums.

### `SW-008` – First-Class AI-Agent Toolchain, Structured Diagnostics & Zero-Hallucination Context (`Dedicated DR Recommended`)

-   **Category:** `Docstring & IDE UX` / `CLI & Agent Ergonomics` (User-Requested Priority – **Dedicated `Deep research` Recommended**)
-   **Problem & Friction:**
    -   Go and Rust lead AI code-generation benchmarks because Go eliminates syntactic ambiguity while Rust provides a strict, deterministic compiler feedback loop – yet no LLM has CoreX (`.cx`) in its pre-training weights prior to public launch.
    -   Without compact, machine-readable compiler feedback and zero-token-waste CLI introspection, coding agents must regex-parse ANSI box-drawing diagnostics, read multi-thousand-line `stdlib/cx/*.cx` source files to discover signatures/contracts, or guess Rust/Zig/TS syntax on first attempt.
-   **Candidate CoreX Design(s) (To Synthesize via Dedicated `DR-XX`):**
    1.  **Token-Minimal Structured Diagnostics & Patching (`corex check --format=json` / `ndjson`):**
        -   Emit compact, schema-versioned JSON/NDJSON diagnostics (extending the taxonomy hook in `stage0/src/diag/diagnostic.zig:684`) carrying exact UTF-8 byte & 1-based line/col spans, `E0xxx` / `W0xxx/slug` codes, `DR-17` shortest call-chain capability/contract witnesses, and machine-applicable `SuggestedFix` replacement spans (plus single-command targeted application) so agents converge in 1 iteration without regex scraping.
    2.  **Sub-5 ms CLI API & Contract Introspection (`corex doc <symbol_or_module>`):**
        -   Allow agents (and humans) to query exact canonical signatures, `/` & `*` parameter zones, `T!E` error-enum variants, `/|` docstrings, and compiler-inferred `@no_alloc` / `@no_panic` / `@no_block` / `@max_stack` / `EffectCapabilityMask` summaries directly from the terminal (e.g., `corex doc cx.col.Map`, `corex doc --signatures cx.fs`) in `< 5 ms` without loading raw implementation bodies into context.
    3.  **Self-Contained Language & Ownership Spec Embedded in Binary (`corex doc --llm-guide` & `corex init` Agent Rules):**
        -   Embed a version-exact, ultra-dense (~150–250 line) CoreX v1.0 grammar, MVS ownership (`&`, `&mut`, `own`, `&out`), error-handling (`T!E`, `?`, `catch`, `orelse`, `is`, `:=`), and anti-hallucination delta cheat sheet directly inside the `< 1 MB` `corex` binary (`corex doc --llm-guide`), and optionally wire `corex init` (`Stage L0`) to emit a minimal pointer/rule snippet so any coding agent in any offline workspace writes idiomatic `.cx` on turn 1.
    4.  **Agent-Native `corex-lang.org` Endpoints (`Stage L2` Post-`v0.0.1`):**
        -   Generate `/llms.txt`, `/llms-full.txt`, and deterministic `.md` API mirrors (`corex-lang.org/api/cx.fs.md` from `cx-api-docs.json`) alongside human HTML pages for zero-noise agentic browsing.
-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (pure CLI/diagnostic renderer, `corex doc`, `corex init`, and `cx-api-docs.json` surfaces).
    -   **Why a Dedicated `DR` First Pays Off:** A focused `Deep research` report benchmarking how modern coding agents (Claude Code, Antigravity, Codex, Cursor) consume `rustc --message-format=json`, `go doc`, `zig zen`, `oxlint`, MCP/CLI introspection, and `llms.txt` schemas will let us design the highest-signal, lowest-token JSON schema and `--llm-guide` density from first principles before self-hosting the CLI in `Phase 12.7` / `Stage L0`.
-   **Real Call-Site Evidence:**
    -   Applies to `100%` of agent-assisted CoreX workflows across `stage0/src/diag/{diagnostic,renderer}.zig`, `stage0/src/cli/router.zig` (`Phase 12.7` `compiler/main.cx`), `Stage L0` (`corex init` & `corex doc`), and `Stage L2` (`corex-lang/website`).

### `SW-009` – Safe `@no_panic` Inherent Slice Indexing (`get_copy` / `get_range`) & `&[]` Empty Slice Coercion

-   **Category:** `Stdlib Ergonomics` / `Syntax Refinement`
-   **Problem & Friction:**
    -   Direct `slice[idx]` and `slice[start..end]` carry the `may_panic` capability unless discharged locally by Pentagon BCE, which forces `@no_panic` parsers and transcoders to avoid `slice[idx]` whenever index bounds cross helper boundaries. Furthermore, constructing a zero-length non-`u8` slice `&[T]` currently requires `unsafe { @slice_from_raw_parts(@align_of[T]() as *T, 0_usize) }`.
    -   Consequently, `5` of the `6` `STD-02` modules had to define identical private `@std_cap_boundary(clears: [unsafe_op, may_panic])` helpers (`byte_at`, `u16_at`, `subslice_u8`, `subslice_u16`, `empty_str_slice`, `empty_path_slice`).
-   **Candidate CoreX Design(s):**
    -   Provide built-in `@no_alloc @no_panic` inherent `[T]` slice methods (`get`, `get_mut`, `get_copy` for `T: Copy`, `get_range`) alongside zero-cost `&[]` empty slice coercion to `&[T]`:

        ```cx
        // Before (repeated across path.cx, fs.cx, env.cx, process.cx):
        @std_cap_boundary(clears: [unsafe_op])
        fn empty_path_slice() -> &[Path] {
            unsafe { @slice_from_raw_parts(@align_of[Path]() as *Path, 0_usize) }
        }

        // After (100% safe, `@no_alloc @no_panic`, zero unsafe wrappers):
        let sub = raw.get_range(8_usize, srv_end) orelse &[];
        let empty_paths: &[Path] = &[];
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (inherent `[T]` methods + bidirectional empty-array-ref coercion `&[] -> &[T]`).
-   **Real Call-Site Evidence:**
    -   `34` duplicate helper definitions, `750+` call sites, and `167` `@slice_from_raw_parts` sites across `STD-02`–`STD-04` (`+67` `@slice_from_raw_parts`, `+56` `@std_cap_boundary` slice helpers, and `+30` `subslice_str` calls in `STD-04`: `serde.cx` `42/1`, `cli.cx` `7/35`, `test.cx` `13/13`, `bench.cx` `5/7`).

### `SW-010` – Canonical Null Raw-Pointer Constructor (`.null` / `(*T).null()`) vs. `@default_init[*T]()`

-   **Category:** `Syntax Refinement` / `Stdlib Ergonomics`
-   **Problem & Friction:**
    -   Safe references (`&T`, `&mut T`) are strictly non-null, whereas raw pointers (`*T`, `*mut T`, `*opaque`, `*mut opaque`) represent nullable OS syscall and C-ABI pointers and already expose `.is_null()`. Constructing a typed null raw pointer currently requires `@default_init[*mut opaque]()` or `(0_usize as *mut u8)`, obscuring intent at FFI boundaries.
-   **Candidate CoreX Design(s):**
    -   Support inherent `.null()` (or contextual `.null`) strictly on raw pointer types `*T` / `*mut T` (never on `&T` / `&mut T`):

        ```cx
        // Before:
        win32_read_file(handle, dst_ptr, chunk_u32, &raw mut read_bytes, @default_init[*mut opaque]())

        // After:
        win32_read_file(handle, dst_ptr, chunk_u32, &raw mut read_bytes, .null)
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (`TokenKind.kw_null` / contextual inherent member on `.raw_ptr_ty` only).
-   **Real Call-Site Evidence:**
    -   `212` raw null-pointer sites across `STD-02`–`STD-04` (`181` in `STD-02`+`STD-03` plus `+31` in `STD-04`: `25` `@default_init[*T]()` and `6` `0_usize as *T` across `cli.cx`, `serde.cx`, `test.cx`, and `bench.cx`).

### `SW-012` – `@linear` Obligation Discharge Along `errdefer` + `?` Early-Return Paths

-   **Category:** `Syntax Refinement` / `SAST Ergonomics`
-   **Problem & Friction:**
    -   When performing multiple fallible writes on a `@linear` resource such as `BufWriter` or `StagedAtomicFile` before final `buf_writer.close()?` / `staged.publish()`, each intermediate `?` exits on `.Err` before reaching `.close()`. Authors currently repeat 4-line `catch |err| { buf_writer.discard(); return .Err(err); }` blocks at every step unless `errdefer` can consume the `@linear` binding exclusively along error-unwind edges.
-   **Candidate CoreX Design(s):**
    -   Allow `errdefer own_cleanup(own linear_val);` (or method `errdefer buf_writer.discard();`) in `MIR` SAST Pass 2 to satisfy `@linear` consumption strictly along `.Err` return edges while leaving `linear_val` live on the normal path for `buf_writer.close()?`:

        ```cx
        // Before (repeated on every fallible write before `.close()?`):
        var bw = BufWriter.new(file.as_writer());
        bw.write_all(header) catch |err| {
            bw.discard();
            return .Err(err);
        };
        bw.close()

        // After (1-line error-edge cleanup + normal-edge `.close()`):
        var bw = BufWriter.new(file.as_writer());
        errdefer bw.discard();
        bw.write_all(header)?;
        bw.close()
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (`MIR` `errdefer` cleanup CFG edge + `mir_sast.zig` `@linear` Completeness Law).
-   **Real Call-Site Evidence:**
    -   Hit across `stdlib/cx/fs.cx` (`write_atomic` / `StagedAtomicFile` staging flows), `stdlib/cx/http.cx:1294-1297, 2616, 2848, 2936, 3008` (`Response?` + `defer` close slots), `stdlib/cx/net.cx:3898, 6651, 6707, 7501` (raw-socket `defer` close guards), `tests/unit/phase11_std02_gates_test.zig:643-703`, and `tests/unit/phase10_lsp_test.zig:4009-4014` (`24+` sites).

### `SW-013` – Static `.data.rel.ro` Promotion for `&CONST_VTABLE` Globals & Typed Optional `fn` Slots on `ReactorVTable`

-   **Category:** `Stdlib Ergonomics` / `Syntax Refinement`
-   **Problem & Friction:**
    -   Taking `&CONST_STRUCT` on a module-level `const` containing `fn(…)` pointers materialize a stack copy unless promoted to static `.rodata` / `.data.rel.ro`, and `core.async.ReactorVTable` currently types its 8 hook slots as `usize` (`0` = null), requiring private shadow structs and pointer casts across `STD-02` consumers.
-   **Candidate CoreX Design(s):**
    -   Promote `const VTABLE: T = …;` containing compile-time `fn` items to static `.data.rel.ro` globals so `&VTABLE` has `'static` provenance (`0` stack spills), and type `ReactorVTable` slots directly as `(extern "C" fn(…))?` (preserving exact `8 * sizeof(usize)` null-niche layout).
-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (`hir.zig` `isRelocationFreeValueType` / `const_rodata_map` relocation support + `core/async.cx` field typing).
-   **Real Call-Site Evidence:**
    -   `128` `ReactorVTable` / codec vtable sites across `stdlib/cx/{io,time,env,fs,process,sync,async,net,crypto,serde,test}.cx` (`+24` in `STD-04`: `serde.cx` `15` serializer/deserializer vtable builders & stack copies; `test.cx` `1` `SimWorldReactorVTable` + `8` wiring sites).

### `SW-015` – Inherent `Option[T].take(&mut self) -> T?` & `Option[T].replace(&mut self, val: own T) -> T?` for Non-`Copy` / `@linear` Slots

-   **Category:** `Stdlib Ergonomics`
-   **Problem & Friction:**
    -   Extracting or replacing a non-`Copy` or `@linear` resource (`PooledConn`, `ActiveConn`, `Response`) stored inside `&mut T?` or a cancellation-safe `var slot: T?` currently requires declaring a temporary `.None` local and performing a parallel tuple swap `(slot, tmp) = (tmp, slot);`.
-   **Candidate CoreX Design(s):**
    -   Provide built-in MVS inherent methods `take(&mut self) -> T?` and `replace(&mut self, val: own T, /) -> T?` directly on `T?` for all `T` (including `@linear` resources):

        ```cx
        // Before (stdlib/cx/http.cx:959-963, 1019-1022, 1068-1072, 2721-2726, 2875-2880, 2986-2991, 3093-3098):
        var done_opt: Response? = .None;
        (resp_slot, done_opt) = (done_opt, resp_slot);
        if done_opt is .Some(done_resp) {
            done_resp.finish_into_pool(&mut self.*).await;
        }

        // After (100% safe MVS inherent method on `T?`):
        if resp_slot.take() is .Some(done_resp) {
            done_resp.finish_into_pool(&mut self.*).await;
        }
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (inherent `Option[T]` methods lowered directly to MIR place swap with `.None` / `.Some(own val)`).
-   **Real Call-Site Evidence:**
    -   `9+` tuple-swap extraction/replacement sites across `stdlib/cx/http.cx:960, 1021, 1069, 2722, 2876, 2987-2993, 3082-3094` and `tests/unit/phase11_std03_gates_test.zig:2466-2471, 2818-2823` (complementing `SW-012`).

### `SW-016` – Fixed-Size Arrays of Non-`Copy` / `@linear` Optionals (`[T?; N]` `[.None; N]` Init & Element-Wise Consumption)

-   **Category:** `Syntax Refinement` / `SAST Ergonomics`
-   **Problem & Friction:**
    -   Fixed-capacity zero-heap tables of `@linear` optionals (such as `Client`'s 8-slot keep-alive connection pool in `stdlib/cx/http.cx:280-300, 967-1121`) cannot currently write `[.None; 8]` when `T` is non-`Copy` (`PooledConn?`) or consume `own [PooledConn?; 8]` in a loop, forcing manual `slot0..slot7` struct fields and 8-way `match` dispatch.
-   **Candidate CoreX Design(s):**
    -   Allow `[.None; N]` repeat array initialization whenever the repeated expression is a payloadless `const`-evaluatable enum/option variant (even when `T` is non-`Copy` / `@linear`), and allow `for elem in own fixed_array` to discharge `@linear` element obligations statically:

        ```cx
        // Before (155 lines across PoolSlots8 { slot0..slot7 } in stdlib/cx/http.cx:280-300, 967-1121):
        struct PoolSlots8 { slot0: PooledConn?, /* … slot1..slot6 … */ slot7: PooledConn?, next_seq: u64 }

        // After (zero boilerplate):
        struct PoolSlots8 { slots: [PooledConn?; 8] = [.None; 8], next_seq: u64 = 1 }
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (`TypeChecker` repeat-array check + `MIR` SAST fixed-array `own` loop discharge).
-   **Real Call-Site Evidence:**
    -   `stdlib/cx/http.cx:280-300, 967-1121` (`PoolSlots8`, saving `~125` LOC).

### `SW-017` – Fixed-Size Slice-to-Array Projection & Endian Word Helpers (`slice.chunk_at[N]` / `read_le_u64`)

-   **Category:** `Stdlib Ergonomics` / `Syntax Refinement`
-   **Problem & Friction:**
    -   `@from_le_bytes` and `@from_be_bytes` take fixed-size `[u8; N]` arrays by value, whereas binary protocol and cryptographic parsers operate on `&[u8]` slices at runtime offsets `off`. Authors currently spell out 4- or 8-element array literals `[buf[off], buf[off + 1], …, buf[off + 7]]` or per-module `read_u32_le` / `read_u64_be` helpers.
-   **Candidate CoreX Design(s):**
    -   Provide `@no_alloc @no_panic` inherent `[u8]` / `cx.mem` endian word readers (`read_le_u16`, `read_le_u32`, `read_le_u64`, `read_be_u16`, `read_be_u32`, `read_be_u64` returning `T?` or Pentagon-checked `T`) alongside `slice.first_chunk[const N: usize]() -> (&[T; N])?`:

        ```cx
        // Before (stdlib/cx/crypto.cx:4494-4497, 4668-4679, 4935-4982; stdlib/cx/http.cx:3028-3040):
        let word = @from_le_bytes[u64]([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);

        // After:
        let word = b.read_le_u64(0_usize);
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (`cx.mem` / inherent `[u8]` helpers lowered to single unaligned load + `bswap` on mismatched endianness).
-   **Real Call-Site Evidence:**
    -   `49+` sites across `stdlib/cx/crypto.cx:1366-1376, 1709, 4494-4497, 4592-4597, 4668-4679, 4935-4982`, `stdlib/cx/net.cx` (DNS/TLS big-endian framing), `stdlib/cx/http.cx:3028-3040`, `stdlib/cx/serde.cx:13146, 13158`, and `stdlib/cx/test.cx:4537, 7204`.

### `SW-018` – `@simd_store_unaligned(dst_ptr, vec_val)` Intrinsic Symmetric to `@simd_load_unaligned`

-   **Category:** `Stdlib Ergonomics`
-   **Problem & Friction:**
    -   `core.simd` exposes `@simd_load_unaligned[T, N](ptr)` (`align 1` vector load), whereas `store_u32x4_le` (`core/simd.cx:198-204`) currently falls back to `@memcpy` across byte pointers because there is no symmetric `@simd_store_unaligned(dst_ptr, vec_val)` intrinsic emitting `store <N x T> %v, ptr %p, align 1`.
-   **Candidate CoreX Design(s):**
    -   Add `@simd_store_unaligned[T, N](dst: *mut T, vec: [T; N])` in `INTRINSIC_NAME_MAP` lowering directly to `align 1` LLVM vector store, `memcpy` in Tier A C99, and byte-exact write in `MirVm`.
-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (`1` intrinsic catalog entry).
-   **Real Call-Site Evidence:**
    -   `core/simd.cx:198-204` (`store_u32x4_le`), `stdlib/cx/crypto.cx` (`BLAKE3` / `SHA-256` / `ChaCha20` block writes), `stdlib/cx/serde.cx:4653-4663` (`4` Stage-1 JSON SIMD block loads/classifications), and `stdlib/cx/test.cx:3819, 3837, 4432` (`3` `SanCov` SIMD counter sweeps).

### `SW-020` – Region-Free Error Provenance on Pointer-Free `Result` Error Types (`E0306` Precision)

-   **Category:** `Syntax Refinement` / `SAST Ergonomics`
-   **Problem & Friction:**
    -   Passing a local borrow (`raw_buf.as_slice()`) into `fn parse(buf: &[u8]) -> BorrowedView!HttpError` conservatively merges `raw_buf`'s region provenance into the entire `Result` value, forcing `stdlib/cx/http.cx:432-450` to define an identity `match` helper (`clone_http_err`) called `7` times so returning `.Err(err)` does not trigger `E0306` even though `HttpError` is `Copy` and contains zero references or pointers.
-   **Candidate CoreX Design(s):**
    -   In `mir_sast.zig` Pass 3 (`computeProvenance`), strip borrow/region provenance whenever downcasting or extracting a variant payload whose concrete type `E` satisfies `!hasProvenanceCarrier(E)` and `!isContextAllocCarrier(E)`.
-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (`mir_sast.zig` downcast provenance transfer refinement).
-   **Real Call-Site Evidence:**
    -   `stdlib/cx/http.cx:432-450` + `7` `clone_http_err` call sites (`1312, 2640, 2646, 2678, 2692, 2897, 2912`) and `stdlib/cx/cli.cx:1755-1820` (`parse_into_cli_slot` / `classify_cli_env_error` stack-env provenance scrubbing).

### `SW-021` – Typed `MemoryOrder` / Contextual `.Acquire`..`.SeqCst` Arguments in `@atomic_*` Intrinsics

-   **Category:** `Syntax Refinement`
-   **Problem & Friction:**
    -   `@atomic_load`, `@atomic_store`, `@atomic_rmw_*`, and `@atomic_fence` currently take raw `order: u8` (`0_u8..5_u8`), forcing `core/` and `stdlib/cx/` synchronization primitives to pass magic integer codes (`2_u8` for `Acquire`, `3_u8` for `Release`, `5_u8` for `SeqCst`).
-   **Candidate CoreX Design(s):**
    -   Accept `core.atomic.MemoryOrder` (and contextual dot-shorthand `.Relaxed`, `.Consume`, `.Acquire`, `.Release`, `.AcqRel`, `.SeqCst`) directly on `@atomic_*` ordering operands:

        ```cx
        // Before (stdlib/cx/sync.cx:314..689; stdlib/cx/crypto.cx:161, 173, 178):
        _ = @atomic_rmw_xchg(base.add(i), 0_u8, 3_u8);
        @atomic_fence(5_u8);

        // After:
        _ = @atomic_rmw_xchg(base.add(i), 0_u8, .Release);
        @atomic_fence(.SeqCst);
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (`type_system.zig` contextual enum resolution on `@atomic_*` ordering parameters).
-   **Real Call-Site Evidence:**
    -   `19` raw `u8` ordering sites across `stdlib/cx/sync.cx` (`11`: `314, 327, 331, 377, 403, 416, 445, 454, 499, 509, 689`), `stdlib/cx/crypto.cx` (`3`: `161, 173, 178`), `core/async.cx` (`3`: `319, 341, 349`), and `stdlib/cx/async.cx` (`2`: `532, 1931`).

### `SW-022` – Structural Pointee Equality (`==` / `!=`) on `&T` & `Option[&T]` When `T: Equatable`

-   **Category:** `Syntax Refinement` / `Stdlib Ergonomics`
-   **Problem & Friction:**
    -   Lookup methods returning borrowed optional references (`HashMap.get(&self, &key) -> (&V)?`, `Slice.first(&self) -> (&T)?`) tempt authors to write `map.get(&k) == .Some(&20_u32)`, which currently compares reference addresses rather than pointee values (`&V` vs. temporary stack `&20_u32`), requiring an explicit `if map.get(&k) is .Some(val_ref) and val_ref.* == 20_u32`.
-   **Candidate CoreX Design(s):**
    -   Implement `Equatable` on `&T` / `&mut T` by delegating to pointee structural equality (`a.* == b.*`) whenever `T: Equatable` (reserving `@ptr_eq(a, b)` or `(a as *T) == (b as *T)` for explicit address identity), so `(&V)? == .Some(&expected)` compares values by default:

        ```cx
        // Before:
        if map.get(&"beta") is .Some(val_ref) and val_ref.* == 20_u32 { … }

        // After (structural pointee equality, matching Rust PartialEq for &T):
        if map.get(&"beta") == .Some(&20_u32) { … }
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (HIR/MIR `bin_op` `.eq`/`.ne` deref lowering on `&T` + `Option[&T]` / `Result[&T, E]` structural equality).
-   **Real Call-Site Evidence:**
    -   Hit directly during `STD-03` `HashMap` Wyhash v4.3 verification (`tests/unit/phase11_std03_gates_test.zig:928-931`, `4` sites) and applicable across all `HashMap.get`, `BTreeMap.get`, and slice accessor call sites.

### `SW-023` – Auto-Borrow Fixed-Array Range Slicing (`arr[a..b]`) & `[u8; N] == b"…"` Byte-Literal Equality

-   **Category:** `Syntax Refinement`
-   **Problem & Friction:**
    -   Range-slicing a fixed-size stack array `arr: [u8; N]` into a shared `&[u8]` view currently requires parenthesized explicit borrow `(&arr)[a..b]` (avoiding `&mut [u8]` mutation marking on `var arr` or lvalue borrow diagnostics on `let arr`), and comparing a `[u8; N]` stack buffer against a byte-string literal `b"ACK!"` (`&[u8; N]`) requires trailing dereference `buf == b"ACK!".*`.
-   **Candidate CoreX Design(s):**
    -   Auto-borrow `arr[a..b]` as `&[T]` whenever the consuming context expects `&[T]` (only borrowing `&mut [T]` when mutable slice access is requested), and permit symmetric `[u8; N] == &[u8; N]` / `&[u8] == b"…"` byte-literal equality:

        ```cx
        // Before:
        assert((&rx_buf)[0..n] == "PING".as_bytes());
        assert(ack_buf == b"ACK!".*);

        // After:
        assert(rx_buf[0..n] == b"PING");
        assert(ack_buf == b"ACK!");
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (`TypeChecker` bidirectional slice-expected propagation on `.range_index` + byte-string `==` coercion).
-   **Real Call-Site Evidence:**
    -   `20+` sites in `tests/unit/phase11_std03_gates_test.zig:760, 1875, 2472, 2558, 2583, 2595, 2824`, `tests/unit/phase11_std04_gates_test.zig:1530, 1540` (`exp_utf8[0..4]`), and byte-protocol parsers across `stdlib/cx/{net,http,crypto,serde}.cx`.

### `SW-024` – Compile-Time Type Reification (`@Type(meta_id)`) & Safe Enum Variant Reflection (`@variant_init` / `EnumInfo` Layout Fields)

-   **Category:** `New Syntax` / `Stdlib Ergonomics`
-   **Problem & Friction:**
    -   `VariantInfo.payload_ty_id` and `FieldInfo.ty_id` yield `MetaTypeId`, which `@type_info_id(id)` inspects as value-level `TypeInfo`, but cannot currently be reified back into a static type `P` to invoke `FromCliStr.from_cli_str`, `Serialize.serialize`, `Deserialize.deserialize`, or `Arbitrary.arbitrary` directly without a `match ty_name` dispatch table or raw `@ptr_read` / `@ptr_write` sum-type tag/payload offset math.
-   **Candidate CoreX Design(s):**
    -   Add `@Type(const id: MetaTypeId)` type-position reification alongside `EnumInfo.{tag_byte_size, payload_offset}` and safe `@variant_init[E, const V_IDX: usize](payload)` / `@match_variant(val, vinfo)` reflection intrinsics:

        ```cx
        // Before (~1,150+ LOC of raw pointer tag/payload layout + type-name dispatch across cli.cx, serde.cx, test.cx):
        const PAY_INFO: TypeInfo = @type_info_id(pay_id);
        write_enum_tag_raw(base_ptr, layout_tag_bytes, var_i.discriminant);

        // After (100% safe, zero raw pointer math, works for arbitrary nested generic payloads):
        type Pay = @Type(pay_id);
        let payload = Pay.deserialize(de)?;
        return .Ok(@variant_init[T, var_i.index](own payload));
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (`2` `@intrinsic` entries + `2` `EnumInfo` mirror fields).
-   **Real Call-Site Evidence:**
    -   `59` `@type_info_id` calls, `166` `@ptr_read` / `@ptr_write` raw reflection sites, and `~1,150+` LOC across `stdlib/cx/cli.cx:1822-1970, 3910-3995`, `stdlib/cx/serde.cx:625-1780`, and `stdlib/cx/test.cx:1265-1381, 5693-5900` (also removing the `@derive(Arbitrary)` inline multi-field generic-container variant limitation).

### `SW-025` – Implicit `T -> .Some(T)` Value Lifting on Optional `T? = .None` `@attribute_schema` Keys

-   **Category:** `Syntax Refinement`
-   **Problem & Friction:**
    -   `@attribute_schema` structs (`FlagAttr`, `ArgAttr`, `CliSubcommandAttr`, `SerdeAttr`) model optional keys as `pub short: char? = .None` and `pub rename: str? = .None`. Every consumer attribute site must currently wrap literal arguments in `.Some(…)` (`@flag(short: .Some('v'), long: "verbose")`, `@serde(rename: .Some("pkg-name"))`).
-   **Candidate CoreX Design(s):**
    -   Inside `@SchemaAttr(key: val)` argument lists (strictly scoped to `@attribute_schema` instantiation), automatically lift a bare `T` argument to `.Some(val)` when the target schema field has type `T?` (while still accepting explicit `.None` or `.Some(val)`):

        ```cx
        // Before:
        @flag(short: .Some('o'), long: "output", env: .Some("COREX_OUT"))
        @serde(rename: .Some("pkg-name"))

        // After:
        @flag(short: 'o', long: "output", env: "COREX_OUT")
        @serde(rename: "pkg-name")
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (`TypeChecker` `@attribute_schema` field-initializer coercion + `corex upgrade` cleanup rule).
-   **Real Call-Site Evidence:**
    -   `28+` `.Some(…)` attribute sites across `stdlib/cx/cli.cx` (`21`), `stdlib/cx/serde.cx` (`4`), `tests/unit/phase11_std04_gates_test.zig`, and `tests/unit/phase11_std04_lsp_test.zig` (`3`), plus every user CLI/Serde model.

### `SW-027` – `comptime` String Accumulation & `f"…"` `: str` Target-Type Propagation

-   **Category:** `Syntax Refinement` / `Stdlib Ergonomics`
-   **Problem & Friction:**
    -   Assigning `out = f"{out}…";` where `var out: str = "";` inside a `comptime fn` currently requires a two-line temporary binding (`let next_s: str = f"{out}…"; out = next_s;`) because `f"…"` defaults to `FmtArgs` on assignment RHS rather than propagating `out`'s `: str` target type into `.rodata` string materialization.
-   **Candidate CoreX Design(s):**
    -   Propagate the LHS place's `str` type as `expected_ty` when type-checking `lhs = f"…"` inside `comptime` contexts (and/or provide `ComptimeStrBuilder` in `cx.meta`):

        ```cx
        // Before (46 two-line sites in stdlib/cx/cli.cx:3181-3530):
        let next_s: str = f"{out}{line_s}\n";
        out = next_s;

        // After:
        out = f"{out}{line_s}\n";
        ```

-   **Compiler & Tooling Impact:**
    -   **`TokenKind` Delta:** `0` (`TypeChecker` assignment RHS expected-type propagation in `pure_comptime_depth > 0`).
-   **Real Call-Site Evidence:**
    -   `46` sites across `stdlib/cx/cli.cx:3181-3530` (`render_help_text` and `render_completions` for `Bash`, `Zsh`, `Fish`, and `Pwsh`).

### `SW-028` – `W0404` Unused-Import Tracking Across Inline `test` / `bench` Items When `is_including_tests == false`

-   **Category:** `Syntax Refinement` / `Docstring & IDE UX`
-   **Problem & Friction:**
    -   Under `DR-30` (`1 File == 1 Module`, header-only `use` items), top-level `use cx/test.{assert_eq, assert_ne};` imports consumed exclusively by inline `test "…"` or `bench "…"` declarations inside the same `.cx` module trigger false-positive `W0404` (`unused-import`) during normal `corex check` / `corex build` runs where `is_including_tests == false` skips `test_decl` and `bench_decl` bodies.
-   **Candidate CoreX Design(s):**
    -   Perform a lightweight token-level identifier scan across skipped `test_decl` / `bench_decl` CST subtrees before emitting `W0404` (preserving `O(1)` `subtree_size` semantic skipping while suppressing `W0404` on test-only header imports), or support `@cfg(test_mode) use cx/test.{assert_eq};`:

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
    -   Affects every `.cx` module combining production exports with inline `SE-16` `test` / `bench` blocks (`39` `stdlib/cx/**/*.cx` modules and all upcoming `Phase 12` `compiler/*.cx` modules).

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
    -   `156` duplicate `@cfg` `type`/`const` items (`~325` savable LOC) across `core/ffi.cx:39-145`, `core/sys/linux.cx:28-210`, `stdlib/cx/col.cx:88-116`, and `stdlib/cx/path.cx:45-76`.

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
    -   `62` raw ASCII range checks + `3` duplicate `ascii_to_lower` / `eq_ignore_ascii_case` helpers across `stdlib/cx/http.cx:462-520`, `stdlib/cx/net.cx:620-710`, `stdlib/cx/cli.cx:1410-1465`, `stdlib/cx/serde/json.cx:380-430`, and `stdlib/cx/serde/toml.cx:512-610`.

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
    -   `15` module-level `comptime { @compile_assert(…); }` blocks across `stdlib/cx/mem.cx`, `stdlib/cx/async.cx`, `stdlib/cx/http.cx`, `stdlib/cx/cli.cx`, `stdlib/cx/bench.cx`, `stdlib/cx/serde.cx`, `stdlib/cx/serde/json.cx`, and `stdlib/cx/serde/toml.cx`.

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
    -   `8` manual division-based overflow guards across `stdlib/cx/mem.cx:148-192`, `stdlib/cx/serde/json.cx:1118-1145`, and `stdlib/cx/serde/toml.cx:885-912`, plus slab/page rounding across `core/mem.cx` and `compiler/*.cx`.

---

## 3. Decided & Rejected Ledger

| ID | Proposal Summary | Decision | Rationale / Canonical Reference |
| :--- | :--- | :--- | :--- |
| `SW-003` | Multi-target `impl` blocks over closed `\|` type unions (`impl [Trait for] T1 \| T2 \| …`) | Approved & Implemented | `DR-26` `ADR-26B` (`ADR-26B.1`, `Phase 11.4a`: `AstArena.getImplDeclView`, per-target coherence & HIR/MIR expansion, `E0442`–`E0443`, `UR-26-01` `corex upgrade` merge, `corex fmt` & `corex lsp` multi-target navigation/rename). |
| `SW-004` | Compact, de-noised hover contract & stack footer (`<sub>` + theme-native CSS variable, dropping `(verified)`) | Approved & Implemented | `stage0/src/lsp_server.zig` (`appendFnHoverContractBullets`) + `../vscode-ext-corex/src/extension.ts` (`toVsDoc` with `supportHtml: true`, `var(--vscode-descriptionForeground)` in Light/Dark themes and un-dimmed High Contrast). |
| `SW-006` | Statement-terminated braced control flow (`if` / `match` / `loop` / `for` / `while` / `{ … }`) before next-line `(expr)` / `[expr]` | Approved & Implemented | `DR-26` `ADR-26A` (`Phase 11.4a`: `Parser` statement-block postfix termination + `E0243` diagnostic recovery + `UR-26-03` trailing-semicolon cleanup). |
| `SW-011` | `@cfg(key != "value")` inequality predicate support | Approved & Implemented | `DR-26` `ADR-26A` (`Phase 11.4a`: `!=` inequality in `@cfg` AST/manifest evaluation + `UR-26-03` `corex upgrade` rewrite). |
| `SW-014` | Fat-arrow single-expression function bodies (`fn sig: T => expr;`) replacing `= expr;` | Approved & Implemented | `DR-26` `ADR-26A` (`Phase 11.4a`: `=> expr;` value-returning single-expression bodies, `E0241`–`E0242`, `W0211` `RuleId 44`, `UR-26-00`). |
| `SW-019` | Non-`@linear` rest pattern (`..`) in `@linear` struct destructuring & multi-slot `with` struct-literal lookahead | Approved & Implemented | `DR-26` `ADR-26A` (`Phase 11.4a`: `TypeChecker` / `MIR` omitted `AutoDrop` field destruction on `@linear` `..` rest patterns + balanced-brace `with` `StructLit` disambiguation + `UR-26-03`). |
| `SW-026` | Wrapping & saturating compound assignment operators (`+%=`, `-%=`, `*%=`, `+\|=`, `-\|=`, `*\|=`) | Approved & Implemented | `DR-26` `ADR-26B` (`ADR-26B.2`, `Phase 11.4a`: `TokenKind` `115..120`, 14-tier Pratt lowering, `UR-26-02` `corex upgrade` rewrite). |
| `SW-033` | Require explicit `return expr;` in all braced `{ … }` non-`unit` `fn`/method bodies (banning implicit tail returns) | Approved (Queued `Phase 11.4b`) | 1-liner functions use `fn sig: T => expr;`; braced `{ … }` value functions must write explicit `return expr;` (`MachineApplicable` `return …;` quick-fix, retiring `W0209` Case B while keeping value blocks in `if`/`else`, `match` arms, and `let x = { … };`). |
| `SW-034` | `cx.str.plural(count, singular, /, plural_form = "")` & stdlib default/keyword-parameter consolidations | Approved (Queued `Phase 11.4e`) | Zero-alloc `PluralDisplay` (`y`→`ies`, `s`/`x`/`z`/`ch`/`sh`→`es`, optional override) + consolidating `json.to_string(*, pretty = false)`, `File.open(*, options = …)`, `sim.run(*, config = …)`, and `cx.str` `*, ignore_ascii_case = false`. |
| `SW-035` | Unified strict left-to-right bounded `:=` scoping across `f"…"`, positive `and` chains, `match` headers, and call/initializer lists | Approved (Queued `Phase 11.4b`) | Bare `{[var] x [: T] := expr[:spec]}` in top-level `f"…"` holes + parenthesized `([var] x [: T] := expr)` across `f"…"`, standalone positive `and` chains, `match (x := expr) { … }`, and call/struct/tuple/array lists; strictly left-to-right in written source order, zero outer-scope leakage, reverse-LIFO `AutoDrop` at construct exit, and `W0402` unused-binding enforcement. |
