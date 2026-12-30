---
name: docs
description: Strict guidelines for writing module headers, doc comments, inline comments, section separators, and CLI diagnostic formatting in CoreX.
---

# Docs

When working in the `corex` repository, any AI agent or subagent MUST adhere strictly to the following documentation, comment, and separator standards, in accordance with `AGENTS.md` Sections 5, 6, and 7.

---

## 1. Module Headers & Doc Comments

### Module Headers

Start every source file (`/#` in `.cx`, `//!` in Stage 0 `.zig`) – except pure re-export barrel files – with a 3-part header docstring block:

1.  **Title Line:** A **Title Case** title on the first line (or `Title – Concise Summary` capitalized after the en dash).
2.  **Summary Paragraph:** A blank `/#` line (`//!` in `.zig`) followed by a concise 1–2 sentence description of the module's responsibility in the compiler or standard library pipeline.
3.  **Architectural Invariants (Optional):** A blank `/#` line (`//!` in `.zig`) followed by key representation invariants, arena/ownership rules, or phase ordering requirements.

```cx
/# Lock-Free DMA Heap Slab and Descriptor Primitives
/#
/# Packs 64-bit aligned ring descriptors without runtime heap allocation.
/#
/# All slab headers enforce `@repr(C, align=8, zero_pad=true)` for `IntoBytes` wire safety.
```

### Exported & Internal Declarations

1.  **Mandatory Coverage:** Follow `AGENTS.md` Section 7. Every exported and internal type, struct, enum, union, `bit_field`, trait, field, variant, constant, and function requires a concise **`/|`** outer docstring in `.cx` (`///` in Stage 0 `.zig`). Retired `///`, `//!`, and `/* … */` block comments are rejected in `.cx` with `E0118`.
2.  **Single-Line First & Column 150 Wrapping (CRITICAL):**
    -   Write every docstring and code comment on **one line** whenever the full line stays within column 150 (`<= 150` characters).
    -   Never repeat types, default values, `/` & `*` zones, or SemVer contract attributes (`@no_alloc`, `@no_panic`, `@max_stack`) inside `/|` prose (`W0214` `redundant-doc-type`); signatures and contracts are rendered directly from the AST by `corex lsp` and `corex doc`.
    -   When any docstring or comment line exceeds column 150 (`> 150` characters), break into multiple lines: place each sentence on its own line first, and if a single sentence still exceeds column 150, split logically at `;`, `,`, or a clause boundary (`corex fmt` greedily wraps structured `/|` entries within `MAX_DOC_COLS = 150` using `+2`-space hanging indents `/|   ` aligned directly after the 1-character sigil + space).
3.  **Structured `/|` Contract Micro-Grammar & Intra-Doc Links (`DR-27`, `Phase 11.4h`):**
    -   Short, self-explanatory declarations keep a clean 1-line `/|` summary (`0` mandatory parameter/return tags on self-explanatory signatures; `W0416` `partial-doc-params` fires only when a callable already documents `>= 1` value parameter and omits others, while `W0420` `missing-unsafe-doc` enforces `/| unsafe:` on externally public `pub unsafe fn` and `pub unsafe trait` boundaries).
    -   When documenting parameters, return semantics, error conditions, `.None` conditions, or safety preconditions, use **exclusively** the 5 operator-mirrored, type-free `/|` line-start sigils in canonical section order (`Summary` → optional `Details` → blank `/|` → `: T:` → `: param:` → `=` → `! Variant:` → `?` → `unsafe:`; normalized by `corex fmt` and checked by `W0213`–`W0215`, `W0415`–`W0421`):
        -   **`/| : name: …`** – Value parameter (excluding `self`, `/`, `*`, and implicit `@caller_location()`) or non-obvious generic `[T, const N]` parameter, ordered identically to the signature.
        -   **`/| = …`** – Return value semantics on callables returning a non-`unit`, non-`never`, non-`unit!E` value (1-character return sigil matching `:`, `!`, and `?`; legacy `/| =>`, `/| ->`, and foreign `@param`/`@returns`/`@throws` tags are auto-upgraded by `corex fmt` / `W0215`).
        -   **`/| ! Variant: …`** (or **`/| ! Outer.Inner: …`** for transitive `@from` / `@derive(From)` error enums) – Condition under which a `T!E` callable returns that error variant, sorted in `enum E` declaration order (`W0419`).
        -   **`/| ? …`** – Condition under which a `T?` or `T?!E` callable returns `.None`.
        -   **`/| unsafe: …`** – Caller safety preconditions on `unsafe fn`, `unsafe trait`, or `extern` FFI items.
    -   **One Canonical Way Per Item Kind (`W0417`):** `struct`, `union`, `bit_field`, and `enum` items document fields and variants strictly via outer `/|` lines directly above each member (never `: field:` or `! Variant:` on the container header); generic types/traits/type-aliases allow only `: T:` / `: N:` (plus `unsafe:` on `unsafe trait`).
    -   **Intra-Doc Symbol Links:** Reference in-scope types, traits, functions, methods, variants, and modules as **`[SymbolPath]`** or **`` [`SymbolPath`] ``** (e.g., `[Arena]`, `[Map.try_insert]`, `[ParseIntError.Overflow]`, `[cx/fs.File]`); verified by `W0421` (`broken-doc-link`) and wired into `corex lsp` hover, go-to-definition, and bidirectional `F2` rename.

        ```cx
        /| Parses a base-`radix` signed integer from `input` without allocating.
        /|
        /| : T: Target signed integer type receiving the decoded value.
        /| : input: UTF-8 byte slice without leading whitespace.
        /| : radix: Numeric base in `2..=36`.
        /| = Decoded integer value in `[T.MIN, T.MAX]`.
        /| ! Empty: `input` has length `0`.
        /| ! InvalidDigit: Encountered a byte outside `0..radix`.
        /| ! Overflow: Decoded magnitude exceeds `[T.MIN, T.MAX]` (see [ParseIntError]).
        pub fn parse_int_radix[T: Signed](input: str, radix: u32): T!ParseIntError { … }
        ```

4.  **Canonical Header `use` Hygiene (`DR-30`, `DR-33`):**
    -   Bind both a module namespace and direct symbols in one statement with spaced **`& .`**: `use ./fs & .FsError;` or `use cx/fs as vfs & .{BufReader, File};` (never retired `as fs.{…}` or `{self, …}`).
    -   Wrap symbol or variant projections in `{…}` **if and only if** the group has `>= 2` items (`use cx/fs.File;` and `use cx/http.StatusCode.Ok;`, never 1-item `{File}` or `StatusCode.{Ok}`).
5.  **Units in Docs, Not Names:** Prefer documenting measurement units in the docstring when the type (`Duration`, `ByteSize`) already conveys dimension, or note units explicitly (`/| Timeout before killing hung child process (ms).`).
6.  **Self-Contained Comments (No Hardcoded Drift):** Never enumerate volatile union variants, full token lists, diagnostic code counts, or consumer lists inside comments; describe contracts in general terms or reference canonical table identifiers in backticks.
7.  **Contiguous Attribute/Constant Blocks:** Keep each `/|` docstring, horizontal `@attribute` line (`<= 100` cols per `DR-24` `ADR-24C`), and declaration contiguous without blank lines between adjacent entries; use 65-character internal section separators when grouping distinct sub-clusters.
8.  **KaTeX Inline & Display Math (`$…$` / `$$…$$`) in `/#` & `/|` Docstrings:** Use LaTeX inline math `$…$` (and display math `$$…$$` on dedicated `/|` lines when needed) for asymptotic complexity (`$O(1)$`, `$O(n \log n)$`, `$O(|P| + |S|)$`) and multi-term mathematical formulas or inequalities inside `/#` and `/|` docstrings (rendered via KaTeX in `corex lsp` / `vscode-ext-corex` hover cards and `cx-api-docs.json`). Never wrap Big-O complexity (`O(1)`) or mathematical formulas in code backticks inside docstrings – reserve backticks strictly for CoreX types, identifiers, flags, literals, and code expressions, and escape literal dollar signs in docstring prose as `\$`.

---

## 2. Code Comments

1.  **Line-Only `//` Comments (`0` Block Comments):** CoreX `.cx` files use **`//`** as the sole code comment (`/* … */` block comments and hard `\t` tab indentation are forbidden via `E0118` and `E0116`; spaceless `///|` and `///#` scan as commented-out docstrings).
2.  **Inline Code Backticks (CRITICAL):** Always wrap identifiers, parameters, types, AST node kinds, CLI flags, file paths, and expressions in backticks `` ` `` inside comments (never quotes).
3.  **Standalone Comments (Own Line):**
    -   Comments written on their own line to describe the upcoming block of code must end with a colon `:` on the final line (e.g., `// Validate token span and advance cursor:`).
    -   Keep standalone comments to 1 line whenever `<= 150` characters (maximum 2 lines when wrapping is required). Preceding lines may end with `.` or `;`; replace mid-sentence prose colons with `;` (preserving colons inside backticks).
    -   **Exceptions:** Comments inside empty `{}` blocks (end with `.`) and `// corex fmt: off` / `on` or `// corex check:` directives.
4.  **End-of-Line Comments:** Comments placed on the same line after code are separated from the code by two spaces (`  //`) without cross-line column alignment and must end with a period `.` (e.g., `return fallback_id;  // Use sentinel ID on recovery.`), unless a 1–2 word label (`  // Fast path`).
5.  **Numbered Step Comments (CRITICAL):** When documenting sequential steps inside a function or pass, always format step numbers with square brackets like `[1]`, `[2]`, `[3]` (e.g., `// [1] Intern identifier bytes:`, `// [2] Emit HIR binding:`), never `1.`, `2.`.
6.  **Prose & Typography:** Follow `AGENTS.md` Section 7 for ellipsis (`…`), en dash (`–`), `e.g.,`, and the ban on em dashes (`—`) and colored emojis.

---

## 3. Section Separators

Use ASCII line-comment section separators to organize `.cx` and Stage 0 `.zig` modules into clear logical regions (`TYPES`, `CONSTS`, `INTERNALS`, `PUBLIC API`, `MAIN`, and optional `TESTS`) and to group sub-clusters.

-   **Widths (Both UTF-8 Bytes and Unicode Codepoints):**
    -   **Top-Level Separators:** Exactly **90 ASCII characters** wide – used for major file-level sections (`indent == 0`).
    -   **Internal Separators:** Exactly **65 ASCII characters** wide – used for sub-sections inside a top-level section, struct, `impl` block, or test suite (leading indentation is not counted toward the 65-character width).
-   **Formatting & Centering:**
    -   Format as `// ---… TITLE …---` with a single space on each side of the ASCII title before the `-` fill characters.
    -   **Parity Rule:** Center the title within the `-` fill characters. When the total number of `-` characters is odd, the **left** side receives **one fewer** `-` than the right side (`len(left) == len(right) - 1`).

**Example (Top-Level, 90 characters, even fill – 40 left, 40 right):**

```cx
// ---------------------------------------- TYPES ----------------------------------------
```

**Example (Top-Level, 90 characters, odd fill – 37 left, 38 right):**

```cx
// ------------------------------------- PUBLIC API --------------------------------------
```

**Example (Internal, 65 characters, odd fill – 24 left, 25 right):**

```cx
// ------------------------ Error Paths -------------------------
```

---

## 4. CLI & Diagnostic Rendering Standards

In accordance with `AGENTS.md` Section 5, all terminal rendering and compiler diagnostic formatting must follow this structural pattern using monochrome Unicode glyphs (`╭`, `│`, `╰`, `├`, `─`, `▸`, `•`, `✓`, `✗`, `⚠`) and ANSI styling:

```text
✗ error[E0302]: use of moved value `buffer` after ownership transfer
   ╭─▸ src/net/socket.cx:42:24
   │
40 │     let packet = consume_payload(own buffer);
   │                                  ────────── value moved here
41 │     log_status("dispatched");
42 │     return read_header(buffer);
   │                        ^^^^^^ value used here after move
   │
   ├╴ help: pass a borrowed slice via `buffer.as_slice()` if `consume_payload` does not retain ownership
   ╰───────
```
