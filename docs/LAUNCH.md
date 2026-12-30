# CoreX Release, Website, Ecosystem & Adoption Roadmap

This document is the canonical post-code-complete launch and adoption plan for **CoreX** (`corex-lang`). While [`PLAN.md`](../PLAN.md) governs the technical implementation of the compiler, runtime, `cx.*` standard library, and self-hosting pipeline (`Phase 0`–`Phase 13.4`), this roadmap governs everything required to turn the finished **`v0.0.1`** self-hosted toolchain into an actively adopted language ecosystem – culminating in `>= 200` organic public `.cx` repositories and official inclusion in [`github-linguist/linguist`](https://github.com/github-linguist/linguist).

---

## 1. Organization Repository Topology (`corex-lang/*`)

Keeping website Node/Vite bundles, editor grammars, and starter templates in dedicated repositories under the `corex-lang` GitHub organization ensures `corex-lang/corex` stays lean (`< 1 MB` installed toolchain footprint, retaining canonical brand icons `assets/{icon,logo-dark,logo-light}.png` in `corex-lang/corex` while website Node/Vite assets live in `corex-web`) while maximizing non-fork `.cx` repository creation:

| Repository | Purpose | License |
| :--- | :--- | :--- |
| `corex-lang/corex` | Self-hosted CoreX compiler, SAST/MVS verifier, `cx.*` standard library, and unified `corex` CLI (`bench`, `build`, `check`, `doc`, `fmt`, `init`, `lsp`, `run`, `test`, `translate-c`, `upgrade`). | MIT / Apache-2.0 |
| `corex-lang/vscode-ext-corex` | Official VS Code & OpenVSX extension (consuming synced `corex.tmLanguage.json` + `language-configuration.json` + brand icons from `corex-lang/corex`, paired with a thin `corex lsp` client; developed locally in sibling workspace `../vscode-ext-corex` during `Phase 10.5`–`12.8` and published publicly in Stage `L1`). Vendored as a lightweight Git submodule by `github-linguist/linguist`. | MIT |
| `corex-lang/tree-sitter-corex` | Official Tree-sitter grammar and query suite (`grammar.js`, `queries/{highlights,indents,brackets,textobjects,injections}.scm`), acting as the single direct Git upstream fetched natively by **Zed**, **Neovim** (`nvim-treesitter`), **Helix**, and **Emacs** (`treesit`). | MIT |
| `corex-lang/zed-corex` | Official Zed extension (`extension.toml` referencing `tree-sitter-corex` by Git SHA + ~100-line Rust/WASI `corex lsp` & task launcher). | MIT |
| `corex-lang/intellij-corex` | Official JetBrains plugin for CLion, IntelliJ IDEA, and RustRover (wrapping synced `corex.tmLanguage.json` + brand icons via JetBrains' native TextMate & LSP 3.17 APIs + Run Configuration gutter actions). | MIT |
| `corex-lang/website` | Official CoreX website, client-side WASM playground, interactive comparisons, benchmarks, language tour, and searchable `cx.*` API documentation. | MIT |
| `corex-lang/setup-corex` | Official GitHub Action (`uses: corex-lang/setup-corex@v1`) installing pre-built `corex` binaries in `< 2 s` for CI workflows. | MIT |
| `corex-lang/corex-starter` | Official minimal **GitHub Template Repository** (`corex.toml`, `src/main.cx`, CI workflow, `.gitattributes`). | MIT-0 / MIT |
| `corex-lang/corex-cli-starter` | Official **GitHub Template Repository** for sub-millisecond CLI tools using `cx.cli` and `cx.fs`. | MIT-0 / MIT |
| `corex-lang/corex-aoc-starter` | Official **GitHub Template Repository** for Advent of Code / coding challenges (`src/day01.cx`–`src/day25.cx` + `corex test` & `corex bench` harness). | MIT-0 / MIT |
| `corex-lang/corex-c-interop-starter` | Official **GitHub Template Repository** demonstrating zero-ceremony C FFI (`SDL3` / `raylib` / `sqlite3` via `@c_import`). | MIT-0 / MIT |

### Cross-Repository Artifact Sync (`corex` → `website`)

To prevent manual documentation drift between `corex-lang/corex` and `corex-lang/website`, release tags (`v*`) and local build scripts export four deterministic machine-readable artifacts directly into `corex-lang/website`:

1.  **`corex-playground.wasm`:** The self-hosted CoreX frontend, SAST verifier, `corex fmt`, and `MirVm` compiled to `wasm32-unknown-freestanding` (compressed with Brotli/Zstd for instant browser loading).
2.  **`cx-api-docs.json`:** Structured module, type, trait, function, contract (`@no_alloc`, `@no_panic`, `@max_stack`), and inferred capability (`EffectCapabilityMask`) metadata extracted directly from `/#` and `/|` docstrings in `core/` and `stdlib/cx/` via `corex doc --format=json --out <path>`.
3.  **`benchmarks.json`:** Reproducible compilation speed, cold-start latency, stripped binary size, and runtime execution timings against C (`clang -O3`), Rust (`rustc -O`), Zig (`ReleaseFast`), and Go.
4.  **Curated Showcases (`docs/COMPARISONS.md`):** Canonical side-by-side `.cx` comparison snippets synced into the website landing page and playground preset dropdowns.
5.  **Canonical Editor Assets (`editors/spec/` & `assets/` → `vscode-ext-corex`, `intellij-corex` & `website`):** Because IDE extensions run across incompatible client runtimes (Node.js/TypeScript in VS Code, Rust/WASI in Zed, Kotlin/JVM in JetBrains, Lua in Neovim, declarative TOML in Helix), CoreX enforces a strict **three-pillar Single Source of Truth (SSOT)** so neither logic nor static assets are manually duplicated:
    -   **Shared Logic SSOT (`corex lsp` in `corex-lang/corex`):** Every language feature that can execute over LSP 3.17 (diagnostics, `DiagnosticTag.Unnecessary` / `unusedRanges` fading, semantic tokens, hover cards, completions, signature help, go-to-definition, references, atomic `F2` rename, inline color swatches, CodeLenses, `source.fixAll`, and `corex fmt`) lives once inside `corex lsp`, keeping each IDE plugin a thin `~50–1,500` LOC shell.
    -   **Static TextMate, Config & Brand Icon SSOT (`corex-lang/corex` → Automated CI Sync):** Canonical brand icons (`assets/{icon,logo-dark,logo-light}.png` + monochrome glyph SVG) and canonical TextMate/editor configs (`editors/spec/{corex.tmLanguage.json, corex.markdown.tmLanguage.json, language-configuration.json}`, validated on every commit by `corex test` drift guards against the compiler's live token/keyword/`@intrinsic`/`@attribute` tables; promoted from `../vscode-ext-corex` in Stage `L0`/`L1`) sync automatically on release/CI into `vscode-ext-corex` (giving `github-linguist/linguist` a tiny submodule target rather than the full compiler repo), `intellij-corex` (JetBrains TextMate bundle), and `website` (Shiki syntax highlighting for docs and `/play`).
    -   **Tree-Sitter Grammar SSOT (`corex-lang/tree-sitter-corex`):** Tree-sitter editors fetch grammars directly by Git URL + commit SHA rather than copying parser files, so `corex-lang/tree-sitter-corex` (validated in CI against `corex`'s token/AST test corpus) serves directly as the single upstream for Zed, Neovim, Helix, and Emacs.

---

## 2. Stage `L0` – Pre-Release CLI Onboarding & Doc Extractor (Post-Phase 12.8, Pre-Tag)

Immediately after `Phase 12.8` completes the 5-slice holistic codebase simplification/de-duplication audit and 3-stage self-hosting SHA-256 fixed-point verification – and before tagging `v0.0.1` – complete three high-leverage developer-experience polish items:

1.  **`corex init [name] [--agents]` Project Scaffolder (`[Live]` in `Phase 11.4d` / `ADR-28D`):**
    -   Generates a clean, ready-to-commit workspace in `< 5 ms` (`E0003` on empty target, `E0004` non-overwriting refusal when `corex.toml` already exists):
        -   `corex.toml` (1-line `# AI/LLM Agents: run 'corex doc --llm-guide' …` header comment, sanitized `kebab-case` package metadata, edition/version, strict `zero_trust` capability defaults).
        -   `src/main.cx` (canonical CoreX v1.0 entry point).
        -   `.gitignore` (`build/`, `.corex-cache/`).
        -   `.gitattributes` containing `*.cx linguist-detectable=true` plus a temporary syntax-highlighting fallback (`*.cx linguist-language=Rust`) so early adopters get readable GitHub diffs immediately before `github-linguist/linguist` merges native CoreX support.
        -   Opt-in 18-line vendor-neutral `AGENTS.md` emitted strictly when `--agents` is passed (zero dotfile sprawl by default).
2.  **`corex doc` Structured Documentation Generator & Agent Introspection (`[Live]` in `Phase 11.4d` / `ADR-28A`–`28C`, `SW-008`):**
    -   Pairs `< 1 ms` `<tree_blake3>.cxd` binary sidecars (`64 B` `CxdHeader` / `CxdSymbolRecord`) with `< 4 ms` `LosslessCstArena` `subtree_size` body-skipping + single-`DefId` `FnRegionSummary` SAST projection so every documented function displays its exact canonical signature, default parameters, `/` and `*` parameter zones, 1-turn inline `T!E` / `T?!E` / `Future[T!E]` error-variant expansion (up to `@from` depth `2`), `@no_alloc` / `@no_panic` / `@no_block` / `@max_stack` contracts, and inferred capabilities (`fs`, `net`, `alloc`, `ffi`) without manual repetition (`E0021` Jaro–Winkler typo suggestions on misses).
    -   Supports `--format=json` (exporting `cx-api-docs.json` for `corex-lang/website`), `--format=md`, `--signatures`, `--search <query>`, `--pkg <pkg>`, `--out <path>`, and a `<= 4 KiB` raw-DEFLATE `.rodata` embedded language/MVS cheat sheet (`corex doc --llm-guide`, `< 35 µs` stack-only inflation, paired with `--format=ndjson|json|sarif` diagnostics, `--fix-code`, `--max-errors`, `--explain`, and `--fuzz-input` across `check`, `build`, `test`, and `upgrade`; regenerate final `cx-api-docs.json` from the self-hosted `v0.0.1` binary here in Stage `L0`).
3.  **Final `v0.0.1` Benchmark & Footprint Audit:**
    -   Execute the full `bench` suite on the self-hosted `v0.0.1` binary across Linux, macOS, Windows, and `wasm32`, recording verified numbers for `benchmarks.json` and confirming the `< 1 MB` compressed toolchain distribution budget.

---

## 3. Stage `L1` – Editor Polish, PrettyLights Verification & Marketplace Publishing (`vscode-ext-corex`)

The core extension (`syntaxes/corex.tmLanguage.json`, `language-configuration.json`, and the `corex lsp` / `corex fmt` client inside sibling workspace `../vscode-ext-corex`, modeled strictly after `xulbux/vscode-theme-isolux` and `xulbux/vscode-ext-color-tracr` and their `.agents/` rules/skills) is built and dogfooded locally starting in [`PLAN.md`](../PLAN.md) **`Phase 10.5`** so `Phase 11` (`stdlib/cx/*.cx`) and `Phase 12` (`compiler/*.cx`) are authored with full IDE support. Because GitHub's web code viewer (**PrettyLights**) highlights `.cx` files and ```` ```cx ```` Markdown blocks purely via static **TextMate regular expressions** without running `corex lsp`, Stage `L1` performs final grammar verification, branding polish, and public Marketplace release:

1.  **v1.0 TextMate Grammar & Release Binary Audit (`corex.tmLanguage.json` & `src/extension.ts`):**
    -   Verify complete scope coverage across all 123 `TokenKind`s and 69 keywords/primitives locked in `DR-22`–`DR-33` (plus any standard-library attributes finalized in `Phase 11`–`12`):
        -   Control, declaration, ownership, and boolean keywords (`fn`, `struct`, `enum`, `bit_field`, `trait`, `impl`, contextual `mod` for inline `[pub] mod Name { … }`, `subscript`, `yield`, `use` with `& .` dual-binding imports, `pub`, `own`, `with`, `context`, `orelse`, `is`, `where`, `and`, `or`, `not`, `async`, `await`, `test`, `bench`, `unsafe`, `comptime`).
        -   All 20 built-in primitives (`i8`–`i128`, `u8`–`u128`, `isize`, `usize`, `f32`, `f64`, `bool`, `char`, `str`, `unit`, `never`, `opaque`), modal casts (`as`, `as%`, `as|`, `as?`), `@Type` reification, and all 13 built-in Constrained Type Groups (`Number`, `Integer`, `Signed`, `Unsigned`, `Float`, `Scalar`, `Bytes`, `Equatable`, `Comparable`, `Copy`, `FromBytes`, `IntoBytes`, `TrivialDrop`).
        -   `PascalCase` nominal types/variants (`entity.name.type.corex`), `SCREAMING_SNAKE_CASE` constants (`constant.other.caps.corex`), `@attribute` annotations (`punctuation.definition.annotation.corex` + `storage.type.annotation.corex`, including `@soa`), symmetric `^label` loop and `match` labels (`entity.name.label.corex`), and `/|` structured docstring contract sigils (`: param:`, `=>`, `! Variant:`, `?`, `unsafe:`, and `[SymbolPath]` intra-doc links).
        -   Single-line `"…"` (with `{placeholder}` template spans), indent-stripped multiline `"<newline> … "`, interpolated `f"…"` / `f#"…"#`, raw `r#"…"#`, byte `b'x'` / `b"…"` / `br#"…"#`, nested `{expr=:#06x}` string interpolation holes, `{{` / `}}` brace escapes, and `_`-separated numeric suffixes (`0x4358_u32`, `0.5_f32`).
    -   Update default `corex` binary discovery to prioritize the installed `v0.0.1` toolchain (`PATH` and `~/.corex/bin/corex`) while keeping workspace `build/` overrides for compiler contributors, and verify `corex lsp` `textDocument/documentColor` & `textDocument/colorPresentation` inline color swatches across all 13 `cx/color` + `cx/ansi` constructors.
2.  **Local PrettyLights Verification (`@wooorm/starry-night`):**
    -   Render `core/**/*.cx`, `stdlib/cx/**/*.cx`, `compiler/**/*.cx`, and all [`docs/COMPARISONS.md`](COMPARISONS.md) showcase snippets through `@wooorm/starry-night` locally across GitHub Light, Dark, and High-Contrast palettes to verify crisp highlighting before publishing.
3.  **Dual Marketplace Publishing (Post-`CoreX v0.0.1` Tag Only):**
    -   *Strict Sequencing:* Keep `vscode-ext-corex` (`v1.0.0`) local-only during `Phase 10.5`–`12.8` development, and publish publicly **only after** `CoreX v0.0.1` itself is tagged and live in Stage `L4` so Marketplace installers immediately find an official released `corex` toolchain.
    -   Publish `vscode-ext-corex` `v1.0.0` (wiring `assets/{icon,logo-dark,logo-light}.png` from `corex-lang/corex` as the Marketplace extension icon and built-in dark/light `.cx` file-explorer icons, alongside `isolux` / `color-tracr`-grade `README.md` and `CHANGELOG.md`) to both the **Visual Studio Marketplace** (`code --install-extension corex-lang.corex`) and **OpenVSX** (serving Cursor, Antigravity, Windsurf, VSCodium, and Eclipse Theia users out of the box).
4.  **Day-1 Icon Pack & Editor File-Icon Submissions (Zero Popularity Gate):**
    -   Add the official CoreX logo (`#6352FF` / `#99A0FF` / monochrome glyph) to the **`svg.nx.fo` SVG & Badge API icon pack** so all CoreX `README.md` headers, badges, and starter templates render native icons on day one.
    -   Submit `.cx`, `corex.toml`, and `corex.lock` file-icon PRs to **Material Icon Theme** (`material-extensions/vscode-material-icon-theme`), **`vscode-icons`** (`vscode-icons/vscode-icons`), **Catppuccin Icons** (`catppuccin/vscode-icons`), **`nvim-web-devicons`**, and **`mini.icons`** (with explicit brand-owner authorization noted in the PR body).
5.  **Post-`v0.0.1` Official Multi-IDE Rollout (`~98%` Developer Coverage Without Duplicated Logic):**
    -   Keep `vscode-ext-corex` as the sole actively maintained editor client through `Phase 12.8` (zero multi-repo churn prior to tagging `CoreX v0.0.1`), then expand across IDEs in priority order right after `v0.0.1` ships:
        -   **Wave A – VS Code Forks (`0` extra code, live in Step 3 above):** Publishing `vscode-ext-corex` to **OpenVSX** delivers 100% identical support in **Cursor**, **Windsurf**, **Antigravity**, **VSCodium**, **Trae**, and **Eclipse Theia** on day one.
        -   **Wave B – `corex-lang/tree-sitter-corex` → Zed, Neovim & Helix:** Author `tree-sitter-corex` matching CoreX's frozen `123`-token grammar, then ship **`corex-lang/zed-corex`** to the Zed Extensions registry, upstream `corex` + `corex_lsp` PRs to **`nvim-treesitter`** and **`nvim-lspconfig`** (plus an optional lightweight `corex-lang/corex.nvim` convenience plugin), and submit a single `languages.toml` + queries PR to **`helix-editor/helix`** (unlocking Emacs `treesit` + `eglot` simultaneously).
        -   **Wave C – JetBrains IDEs (`corex-lang/intellij-corex`):** Publish an official JetBrains Marketplace plugin for **CLion**, **IntelliJ IDEA**, and **RustRover** built on JetBrains' native **IntelliJ LSP API** (`com.intellij.platform.lsp`) and **TextMate Bundle** loader (consuming the CI-synced `corex.tmLanguage.json` and `assets/logo-*.png` from `corex-lang/corex` and wiring `$(play)` test/bench gutter icons to JetBrains Run Configurations, with zero duplicated parser/type-checker code in Kotlin).
        -   **Wave D – Demand-Driven Thin Wrappers (`Sublime Text` & `Visual Studio`):** Publish `LSP-corex` for Sublime Package Control and a thin `ILanguageClient` VSIX for Visual Studio C++ teams as community demand warrants, both consuming the synced `corex.tmLanguage.json` + `corex lsp` directly.

---

## 4. Stage `L2` – Website, Zero-Install WASM Playground & Unified Brand Social Previews (`corex-lang/website`)

Most developers discovering a new systems language on Hacker News, Reddit, or Lobste.rs decide within 15 seconds whether to bounce or explore further. `corex-lang/website` must prove CoreX's engineering value interactively before asking anyone to install a binary, while unifying visual branding across every web page and `corex-lang/*` GitHub repository.

1.  **Hero Section & Interactive Comparison Switcher:**
    -   Above-the-fold one-line value proposition, single-command copyable installer (`sh` / `pwsh` / `brew` / `scoop`), and an interactive tabbed code comparison (`vs. Rust`, `vs. C`, `vs. Zig`, `vs. Go`, `vs. Python`) sourced from [`docs/COMPARISONS.md`](COMPARISONS.md).
2.  **Zero-Backend Client-Side WASM Playground (`/play`):**
    -   Loads `corex-playground.wasm` inside a dedicated browser Web Worker (zero server compute, immune to traffic spikes, works offline after initial load).
    -   **Live Output Tabs:**
        -   **Run (`MirVm`):** Executes `main()` deterministically in `< 5 ms` and streams `stdout` / panic traces with `@caller_location()` source lines.
        -   **Diagnostics & SAST:** Renders CoreX's exact ANSI + Unicode box-drawing diagnostics (`╭─▸`, underline spans, and clickable `Apply SuggestedFix` buttons for `E0xxx`/`W0xxx`).
        -   **Inspect (`MIR` / `C99` / `Fmt`):** Lets systems engineers inspect generated `-ofmt=c` output, Drop/Move elaboration, and `corex fmt` canonicalization live.
    -   **Curated Preset Dropdown:** 10–12 interactive examples demonstrating compile-time UAF/OOB prevention, zero-annotation MVS partial moves, `T!E` + `is` + `:=` ergonomics, `@no_alloc` stack `FmtArgs`, `@trusted` C FFI SAST spatial/NUL contracts, `cx.async.task_group` structured concurrency, `@builder` declarative trees, `subscript`/`yield`, and `^fsm match` state machines, plus compressed URL-hash snippet sharing.
3.  **Documentation & Migration Guides (`/docs` & `/api`):**
    -   *5-Minute Quickstart* (`install` → `corex init` → `corex run` → `corex test`).
    -   *CoreX Language Tour* (structured walkthrough of types, MVS ownership, `T!E`/`T?`, generics & Type Groups, C FFI, concurrency, and `comptime`).
    -   *5-Minute Cheat Sheets* (*CoreX for Rustaceans*, *CoreX for C/Zig Programmers*, *CoreX for Go/Python Developers*).
    -   *`cx.*` Standard Library Reference* rendered automatically from `cx-api-docs.json`, accompanied by `/llms.txt`, `/llms-small.txt`, `/llms-full.txt`, `Accept: text/markdown` content negotiation, and clean `.md` URL mirrors (`/api/cx.<mod>.md`) for zero-noise agentic browsing (`SW-008`).
4.  **Centralized `1280×640` GitHub Social Preview & OpenGraph (`og:image`) Generator (`brand/social-cards.ts`):**
    -   Maintain a single declarative card manifest inside `corex-lang/website` (`brand/social-cards.ts`) defining `{ repo, category, title, description, accent_badge }` for every `corex-lang/*` repository (`corex`, `vscode-ext-corex`, `tree-sitter-corex`, `zed-corex`, `intellij-corex`, `website`, `setup-corex`, `corex-starter`, `corex-cli-starter`, `corex-aoc-starter`, `corex-c-interop-starter`, `homebrew-tap`, `scoop-bucket`) alongside dynamic `/`, `/play`, `/docs/*`, and `/api/*` website routes.
    -   Render all social cards through one shared parametrized vector template (dark `#0A0A0E` canvas, `S2` `#6352FF`/`#99A0FF` ambient indigo glow, vector CoreX ribbon mark, pinned WOFF2/TTF typography, and `@resvg/resvg-js` rasterization via `pnpm run build:og`) enforcing GitHub's official **`80 px` (`40 pt` `@2x`) four-edge safe-zone margin** and outputting optimized `< 250 KB` **`1280×640` (`2:1`) PNGs** (`dist/social-previews/<repo>.png`) so every `corex-lang/*` repository and website link unfurls identically across GitHub, Hacker News, X, Discord, Slack, and Reddit without edge clipping or slow loads.

---

## 5. Stage `L3` – Zero-Friction Cross-Platform Distribution, Anti-Backdoor CI & Provenance

Author `.github/workflows/{ci,release}.yml` here (right before the Stage `L4` orphan squash so the public GitHub Actions tab contains zero pre-squash Stage-0 commits) and build every public release strictly inside ephemeral GitHub Actions runners triggered by signed `v*` tags – never on a local developer machine:

1.  **Automated Release Matrix & Anti-Backdoor Bootstrap Gates (`.github/workflows/release.yml`):**
    -   Produces stripped, deterministic `< 1 MB` `.tar.zst` / `.zip` bundles for:
        -   `x86_64-linux-musl` & `aarch64-linux-musl` (zero-dependency static binaries),
        -   `x86_64-apple-darwin` & `aarch64-apple-darwin` (signed/notarized or ad-hoc signed),
        -   `x86_64-windows-msvc` & `aarch64-windows-msvc`.
    -   **Gate A – Zero-Download Cold Bootstrap (`bootstrap.c`):** Never downloads an external `corex` binary from the network; cold-bootstraps strictly from the tagged Git commit (`bootstrap.c` + `stage1/corex1.wasm.zst` → `corex1` → `corex2` → `corex3` → `corex4` with `SOURCE_DATE_EPOCH=0`) and aborts unless `SHA-256(corex3) == SHA-256(corex4)`.
    -   **Gate B – Dual-Compiler Diverse Double-Compiling (`gcc` vs. `clang`):** Runs two isolated bootstrap jobs using independent system C compilers (Job A via `gcc`, Job B via `clang`) to cross-compile the deterministic release artifacts, asserting **bit-for-bit `SHA-256` identity** across both lineages before any asset can be published (defeating single-compiler *Trusting Trust* backdoors and hidden build nondeterminism).
    -   **Gate C – SLSA Provenance & Least-Privilege Publishing:** Runs all build/verification jobs with read-only `contents: read` permissions, handing verified artifacts to a minimal isolated publish job (`contents: write`, `attestations: write`, `id-token: write`) that generates `SHA256SUMS.txt` and cryptographic GitHub/Sigstore build-provenance attestations (`actions/attest-build-provenance`).
2.  **One-Line Installers & Package Managers (Published Release Tags Only):**
    -   POSIX shell installer (`curl -fsSL https://corex-lang.org/install.sh | sh`) and Windows PowerShell installer (`irm https://corex-lang.org/install.ps1 | iex`), resolving strictly against signed published GitHub Release tags (`v0.0.1` → `v0.0.2+` – never pre-release or mid-development commits).
    -   Package manager manifests updated automatically on release tag:
        -   **Scoop:** `corex-lang/scoop-bucket` (`scoop bucket add corex … && scoop install corex`).
        -   **Homebrew:** `corex-lang/homebrew-tap` (`brew install corex-lang/tap/corex`).
        -   **Arch Linux AUR:** `corex-bin` `PKGBUILD`.
        -   **WinGet:** `CoreX.CoreX` manifest submission.
3.  **CI Action (`corex-lang/setup-corex`):**
    -   Enables any GitHub repository to run `corex fmt --check`, `corex check`, and `corex test` in GitHub Actions with caching out of the box.

---

## 6. Stage `L4` – Pre-`v0.0.1` Repository Audit, History Squash & Tagging Gate

Before publishing `v0.0.1` or announcing CoreX publicly, collapse the development/agent commit log into a spotless initial release history while preserving intentional project files.

### Step 1: Pre-Squash Research Removal, Spec-Citation Scrub & Stage-0 Archive Checkpoint

Before creating the `v0.0.1` orphan commit, archive the pre-squash development history offline, delete internal research/planning scaffolding, and scrub internal specification tags from user-facing docstrings, comments, and agent rules:

-   **Archive Pre-Squash History Locally (Off Public Remote):** Save an offline Git bundle (`../corex-pre-v0.0.1-archive.bundle`, supplementing the `Phase 12.7` `../corex-stage0-zig-archive.bundle`) on local/private storage before force-pushing `clean-main` so the entire Stage-0 Zig bootstrap and `DR-01`–`DR-34` / `STD-01`–`STD-09` design history remains privately inspectable forever without appearing in public GitHub commit graphs.
-   **Remove Internal Scaffolding Documents:** Delete `docs/research/` (`DR-01.md`–`DR-34.md`, `stdlib/STD-01.md`–`STD-09.md`, `PROMPTS.md`, and `stdlib/PROMPTS.md`), `PLAN.md`, `docs/LAUNCH.md`, `.agents/SYNTAX_WISHLIST.md`, and `.agents/ISSUE_TRACKER.md` from the working tree (preserving `docs/COMPARISONS.md` and production user documentation).
-   **Scrub Internal Spec Citations (`DR-XX`, `STD-XX`, `§`) & Normalize Docstring KaTeX Math (`$O(1)$`):** Sweep `core/`, `stdlib/cx/`, `compiler/`, `tests/`, `bench/`, `AGENTS.md`, `.agents/ORCHESTRATION.md`, `.agents/skills/`, and `../vscode-ext-corex` to replace all internal research/tracker citations (`DR-XX`, `STD-XX`, `RDG-XX`, `ADR-XX`, `SE-XX`, `SW-XXX`, `ISS-XXX`, `Prune-XX`, and `§X.Y` section references) in `/#` & `/|` docstrings, `//` comments, and guidelines with self-contained technical descriptions, convert any remaining backticked Big-O complexity or mathematical formulas (e.g., `` `O(1)` ``, `` `O(|P| + |S|)` ``) in `/#` & `/|` docstrings to `$…$` KaTeX math per `.agents/skills/docs/SKILL.md`, and re-run `corex doc --format=json` so hover tooltips and `cx-api-docs.json` render clean math with zero internal scaffolding references.
-   **Keep in `corex-lang/corex` & Author Initial Release `CHANGELOG.md`:** Retain self-hosted source code (`compiler/`, `stdlib/`, `core/`, `tests/`, `bench/`), zero-Zig C99 offline bootstrap seed (`bootstrap.c` and `stage1/`), canonical brand icons and shared editor specifications (`assets/{icon,logo-dark,logo-light}.png` and `editors/spec/`, while website Node/Vite assets live in `corex-web`), `docs/COMPARISONS.md`, `README.md`, `CHANGELOG.md` (authoring the clean initial `v0.0.1` release summary here right before cutting the tag – zero pre-release development logs), `LICENSE*`, `.markdownlint.json`, and cleaned `.agents/` rules and skills.

### Step 2: Clean Orphan-Branch Squash Procedure

Execute this procedure **before** cutting any Git tags or GitHub Releases (since GitHub keeps commits reachable via tag URLs even after force-pushing `main`) and coordinate with collaborators before they open local branches or forks:

```bash
# 0. Save an offline local Git bundle of the full pre-squash history:
git bundle create ../corex-pre-v0.0.1-archive.bundle --all

# 1. Verify 100% clean build, 3-stage self-host SHA-256 identity, and test/lint gates:
corex fmt --check .
corex check .
corex test
npx markdownlint-cli2 "**/*.md"

# 2. Create a fresh rootless orphan branch from the verified working tree:
git checkout --orphan clean-main
git add -A
git commit -m "Release CoreX v0.0.1"

# 3. Replace local main and force-push the clean single-commit root (admin bypass):
git branch -D main
git branch -m main
git push --force origin main

# 4. Cut and push the signed v0.0.1 tag ONLY after the clean root is live on origin:
git tag -a v0.0.1 -m "CoreX v0.0.1"
git push origin v0.0.1
```

---

## 7. Stage `L5` – Wave 1 Launch & "Trojan Horse" Developer Tool Strategy

Posting *"I built a new programming language"* in isolation invites bikeshedding; launching **real, fast open-source software written in CoreX** alongside concrete engineering write-ups converts skeptics into users.

1.  **Ship One Focused Flagship CLI / TUI / C-FFI Developer Utility in `.cx`:**
    -   Pick a sharp, everyday developer utility where `< 1 ms` startup, zero GC pauses, and monochrome Unicode terminal UX shine immediately (e.g., an interactive binary/ELF/PE/WASM size & symbol profiler, a blazing-fast structured log/JSON query TUI, a Git stack/diff tool, or a lightweight graphical inspector built on `SDL3`/`Sokol` + `Clay` via Phase 8 C FFI).
    -   **Dotfiles Multiplier:** Make the tool **configurable via `~/.config/<tool>/config.cx`** (evaluated safely via CoreX's capability-sandboxed subset or compiled on change into `~/.cache/`). Every power user who versions their dotfiles on GitHub automatically creates a non-fork public repository containing `.cx` files.
2.  **Lead With Deep Technical Engineering Posts (Not Marketing Hype):**
    -   Publish 2–3 focused engineering articles with side-by-side code, assembly, and reproducible benchmarks:
        -   *Show HN: CoreX – Zero-GC systems language with compile-time memory/bounds proofs and zero lifetime annotations* (linking straight to the zero-install WASM playground).
        -   *How CoreX eliminates bounds checks and use-after-free in O(V) without Rust lifetime parameters* (`r/ProgrammingLanguages`, Lobste.rs).
        -   *Show HN: `<ToolName>` – A sub-millisecond `<utility>` written in CoreX*.
3.  **Seed Early Ecosystem Repositories:**
    -   Publish 4–6 clean, focused wrapper packages under `corex-lang` or personal repos (`raylib-cx`, `sdl3-cx`, `sqlite-cx`, `zstd-cx`) consumable via direct Git URL imports (`corex.toml` and `use "github.com/…@v1.0.0" as …;`, `[Live]` in Stage 0), demonstrating effortless C library wrapping for early contributors.
    -   Promote the 4 **GitHub Template** starter repos (`corex-starter`, `corex-cli-starter`, `corex-aoc-starter`, `corex-c-interop-starter`) in the Quickstart guide so every tutorial reader clicks **Use this template** instead of **Fork**.

---

## 8. Stage `L6` – Reaching `>= 200` Public Repos & `github-linguist/linguist` PR

GitHub Linguist requires a language extension to have **at least 200 unique public non-fork repositories** on GitHub (`extension:cx` filtered to CoreX) before merging syntax highlighting and language-bar recognition.

1.  **Tracking the 200-Repo Threshold:**
    -   Monitor public GitHub code search (`path:*.cx "pub fn"` or `path:*.cx "use cx/"` excluding forks) until unique repository count comfortably exceeds `220–250` repositories (providing margin above Linguist's 200-repo floor during review).
2.  **Disambiguating `.cx` in Linguist Heuristics:**
    -   Check whether any legacy language in Linguist's `languages.yml` claims `.cx`; add deterministic `heuristics.yml` rules matching CoreX signatures (`^\s*(/#|/\|)\s`, `^\s*(pub(\((pkg|super)\))?\s+)?(fn|struct|enum|bit_field|trait|impl|mod|subscript|use|test|bench)\b`, `:=`, `=>`, `@(cfg|derive|no_alloc|no_panic|inline|repr|link|soa)\b`).
3.  **Submitting the `github-linguist/linguist` Pull Request:**
    -   Add `CoreX` to `lib/linguist/languages.yml` using CoreX's official primary brand indigo **`#6352FF`** (`type: programming`, `color: "#6352ff"`, `extensions: [".cx"]`, `tm_scope: "source.corex"`, `ace_mode: "text"`, `codemirror_mode: "clike"`).
    -   Run `script/add-grammar https://github.com/corex-lang/vscode-ext-corex` to vendor the MIT-licensed grammar submodule into `vendor/grammars/`.
    -   Add representative `.cx` sample files under `samples/CoreX/` and unit tests verifying heuristic classification.
4.  **Post-Merge Cleanup:**
    -   Once GitHub deploys the new Linguist release, remove the temporary `.gitattributes` `linguist-language=Rust` fallback from `corex init` and the starter templates so GitHub displays **CoreX** natively in repository language bars.
5.  **Global Brand, Badge & Terminal Font Icon Rollout (Post-Traction Thresholds):**
    -   Once `corex-lang/corex` crosses external star/domain popularity thresholds, submit the official CoreX monochrome SVG and primary brand indigo **`#6352FF`** (with explicit copyright/trademark owner permission in each PR) to:
        -   **Simple Icons (`simple-icons/simple-icons`):** Unlocks native `?logo=corex` badges across **Shields.io** (`img.shields.io`) globally.
        -   **Devicon (`devicons/devicon`)** & **Skill Icons (`tandpfun/skill-icons`):** Unlocks CoreX tech-stack icons across developer portfolios, documentation sites, and GitHub profile READMEs.
        -   **Nerd Fonts (`ryanoasis/nerd-fonts`):** Unlocks native `.cx` terminal glyphs in `eza`, `lsd`, `yazi`, `neovim`, and `starship` prompts.

---

## 9. Stage `L7` – Wave 2 (`0.x` → `v1.0.0`): Native `cx.tui` & GPUI-Style `cx.ui`

Once `v0.0.1` is live and gathering real-world feedback, [`PLAN.md`](../PLAN.md) `Phase 13.0`–`13.4` unlocks a second major adoption wave without delaying initial launch:

1.  **Stateful Sub-Millisecond Live Reloading (`Phase 13.0`):** Showcase video + playground demo of `corex run --watch` patching running native x86_64/ARM64 code in `< 5 ms` while preserving live application state across frames.
2.  **120fps `cx.tui` (`Phase 13.3`) & Hardware-Accelerated GPUI-Style `cx.ui` (`Phase 13.4`):** Combine `@constructor` / `@builder` (`SE-22`) declarative UI trees with direct `MIR → SPIR-V / WGSL` `@gpu_kernel` shaders to build a flagship cross-platform GPU-accelerated developer application in pure `.cx` – serving as the marquee showcase for **`CoreX v1.0.0`**.
