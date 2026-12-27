# Perceptual Terminal Color Science, Scoped ANSI SGR Engines, Tear-Free Console UI, Declarative CLI Ergonomics, and Euclidean-Affine Civil Calendars for CoreX (STD-08)

CoreX (`corex-lang/corex`, `.cx`) locks its **Phase 11.4** perceptual color science, scoped ANSI escape-sequence engine, tear-free console UI and declarative CLI v2 runtime, and zero-allocation civil calendar specification (**`STD-08`**, resolving `SW-005`) prior to authoring the self-hosted `compiler/*.cx` toolchain in `Phase 12`. Synthesizing terminal emulator escape-sequence capabilities across Ghostty, Kitty, WezTerm, Alacritty, iTerm2, Windows Terminal / ConPTY, and `tmux`, Björn Ottosson's **Oklab / Oklch** perceptual color space, **WCAG 2.1 vs. APCA (`0.0.98G-4g`)** contrast psychophysics, systems and scripting CLI libraries (`clap` v4, `anstyle`, `owo-colors`, `color-print`, `indicatif`, `dialoguer`, `inquire`, `ratatui`, `lipgloss`, `huh`, `yazap`, and `rich`), **Cassio Neri and Lorenz Schneider's Euclidean Affine Functions (EAF, 2023)**, and the `XulbuX` Python reference implementations (`color.py`, `ansi.py`, `console.py`), five Architectural Decision Records (**`ADR-STD08-A`–`ADR-STD08-E`**) establish an acyclic three-tier standard-library architecture at **`0` `TokenKind` delta** (`127 / 128` preserved inside `TokenSet128`).

At the surface-ergonomics and module-boundary layers, **`ADR-STD08-A`** benchmarks three candidate CoreX architectures across six real-world CLI workloads and locks **Contender A – the typed, operator-composable (`|`) and fluent `cx.ansi.S` + `Style` API (`0` `TokenKind` delta, 277 total characters across all 6 workloads)**. Unlike markup-tagged strings (`rich` or `s"…"`), `S` eliminates `[ERROR]` and `[/]` delimiter-escaping crashes, preserves CoreX's final spare `TokenSet128` bit (`127`), composes seamlessly with dynamic user theme structs and numeric `FmtSpec` modifiers (`f"{theme.accent(elapsed_ms):08.2f} ms"`), folds compile-time constant spans into `.rodata` inside `MirVm`, downgrades color depth at zero heap cost via `TermCaps` (`TrueColor → Ansi256 → Ansi16 → None`), and exposes exact literal spans for `corex lsp` `textDocument/documentColor` editor swatches. **`ADR-STD08-B`** partitions pure `@no_alloc @no_panic` color math (`stdlib/cx/color.cx`), exact **16-byte `Copy` `Style`** and scoped SGR / `Term` control (`stdlib/cx/ansi.cx`), and declarative `argv` parsing plus interactive console widgets (`stdlib/cx/cli.cx`) so `Phase 13.3` `cx.tui`'s **16-byte `Cell`** grid reuses `cx.color.Color` (`4 B`) and `cx.ansi.StyleAttrs` (`2 B`) directly while a modeled `argv`-only `cx.cli` v2 binary links in **`5,308 B` (`5.18 KiB`)** on freestanding `wasm32` (`< 10 KB` gate).

At the algorithmic layer, **`ADR-STD08-C`** upgrades multi-stop gradients to **Oklab / Oklch** (`max |ΔL_ok| <= 0.0013` vs. `0.1591` in sRGB and `0.3178` in HSL), pairs **APCA (`0.0.98G-4g`)** polarity-aware text contrast (`with_auto_fg`) with regulatory **WCAG 2.1** ratios (fixing WCAG 2.1's low-legibility black-on-blue/orange/purple badge selections), replaces `48 KB` quantization LUTs with a **`0 B` `.rodata` integer Redmean cube-plus-gray quantizer** (eliminating near-gray green tinting and cutting `max ΔE_ok` by `39.7%`), and streams nested styles over concrete `&mut cx.io.Writer` handles using an **8-frame inline `StyleStack` (`128 B` frame buffer, `132 B` total, `0` heap allocations)** that restores outer SGR attributes (`22` bold/dim, `39`/`49`/`59` colors, `4:x` underlines, `OSC 8` links) automatically. **`ADR-STD08-D`** elevates `cx.cli` v2 with half-block `▄`/`▀` filled `banner`s, `{hr}` `box`es, tear-free stdout-intercepting `DECSET 2026` `ProgressBarGuard` and `ThrobberGuard` types, zero-`ncurses` POSIX `termios` / Win32 `ReadConsoleInputW` raw-key prompts, and `@cli_command` v2 (`comptime`-highlighted `{cmd}` examples, counted `-vvv`, optional-value `NUM?` flags, and `comptime` cluster-collision-verified `-ng` multi-char short flags). Finally, **`ADR-STD08-E`** adopts **Neri–Schneider (2023) EAF** civil calendars (`2.2x` faster `to_date` and `1.7x` faster `to_rata_die` than `libc++` in Neri and Schneider's benchmark suite, paired with `3.3x–3.6x` faster Drepper–Neri–Schneider unrolled `i32` leap-year checks), zero-`libc` RFC 8536 `TZif` v2/v3 and Win32 `GetTimeZoneInformationForYear` local offsets (`UTC+0` under `corex test --sim`), and unified RFC 3339 / RFC 9557 (`IXDTF`) / TOML v1.1.0 parsing and `FmtSpec` formatting in `cx.time`.

> **Implementation Sync Note (`Phase 11.4e`):** In the shipped standard library, `STD-08`'s 4-byte straight-alpha sRGB `Rgba` type is named `cx.color.Color` (`stdlib/cx/color.cx`), the 4-byte terminal palette/RGB slot (`Default` / `Ansi16` / `Ansi256` / `Rgb`) is named `cx.ansi.TermColor` (`stdlib/cx/ansi.cx`), and `S.rgba` / `S.BG.rgba` ship as `S.color` / `S.BG.color` (alongside `Style.color` / `Style.bg_color`). In `stdlib/cx/time.cx`, `Date` and `Time` ship as `CivilDate` and `CivilTime`, `UtcOffset.parse_iso` provides canonical zero-allocation `"Z"` / `"±HH:MM[:SS]"` decoding shared with `cx.serde`, and `RATA_SHIFT` evaluates to `719,468 + 146,097 * 14,694 = 2,147,468,786`.

---

## 1. Deliverable 1: Architectural Decision Records (ADR-STD08-A through ADR-STD08-E)

The master decision matrix below summarizes the five architectural decisions governing `cx.color`, `cx.ansi`, `cx.cli` v2, and `cx.time` in `Phase 11.4`.

| ADR ID | Subsystem Scope | Rejected / Superseded Alternatives | Locked CoreX v1.0 Canonical Design (`STD-08`) | `TokenKind` / Footprint | Verification & Tooling Boundary |
| :--- | :--- | :--- | :--- | :---: | :--- |
| **`ADR-STD08-A`** | Styled-String Surface Syntax vs. `FmtSpec` vs. Typed `S` | `f"{x:@red,bold}"` `FmtSpec` (breaks dynamic themes & OSC 8); `s"[red]{x}[/]"` prefix (`+1` token eats last `TokenSet128` bit `127`, `\[ERROR]` escaping hazard) | **Typed `cx.ansi.S` + `16 B` `Copy` `Style` + zero-alloc `Styled[T]` `FmtArgs` wrapper** (`(S.BOLD \| S.BR.BLUE)(x)` & `S.GREEN.bold()(x)`) | **`0` `TokenKind` delta** (`127 / 128` preserved) | `MirVm` `.rodata` folding via `S.const_str`; `corex lsp` `documentColor` swatches on hex/RGB calls |
| **`ADR-STD08-B`** | Escape-Sequence Baseline, 3-Tier DAG & `cx.tui.Cell` Layout | Monolithic `cx.cli` color/ANSI bundle; `38:2` colon RGB (rejected by legacy `vte`/`rxvt`); `SGR 21` double-underline (resets bold in ECMA-48); `32–48 B` `ratatui` `Cell` | **Acyclic `cx.color` → `cx.ansi` → `cx.cli` DAG**; `38;2`/`48;2`/`58;2` RGB, `4:1..5` underlines, `OSC 2/7/8/52` (`74,994 B` cap), `DECSET 2026`; **`4 B` `Color`**, **`16 B` `Style`**, **`16 B` `cx.tui.Cell`** | **`5,308 B` (`5.18 KiB`)** modeled `argv`-only `wasm32` | `tmux` `< 3.7` & multiplexer guards on `DECSET 2026` / `OSC 52`; Win32 `0x0004` / `0x0200` VT mode guards |
| **`ADR-STD08-C`** | Perceptual Color (`Oklab`), APCA Contrast & Nested SGR Stack | Naive sRGB/HSL default gradients; gamma-unaware `Y < 128` or WCAG-only badge auto-FG; `48 KB` xterm-256 LUT; blind `\x1b[0m` or heap string SGR rebuilds | **Oklab/Oklch** default interpolation; **APCA (`0.0.98G-4g`)** auto-contrast + WCAG 2.1 audit; **`0 B` `.rodata` Redmean cube+gray quantizer**; **8-frame inline `StyleStack` (`132 B`)** | **`0 B` heap**, `48 B` ANSI-16 `.rodata`, `132 B` stack | `max \|ΔL_ok\| <= 0.0013`; exact APCA test vectors (`+63.0565`, `-93.0677`); SGR `22`/`39`/`49`/`59` outer restoration |
| **`ADR-STD08-D`** | Console Widgets, Live Progress, Raw Keys & `@cli_command` v2 | Colored emojis (`AGENTS.md` §5 ban); manual `pb.suspend(\|\| …)` (`indicatif`); `ncurses`/`libc` `termios`; unverified multi-char short flags (`-ng` vs. `-n -g`) | **Monochrome `corex` diagnostics** + full user `banner`/`box`/`log`; **`Context`-routed `LiveDisplayHook` + `DECSET 2026` `40 Hz` intercept**; POSIX `poll` / Win32 `ReadConsoleInputW` `read_key`; **`comptime` `{cmd}` highlighter & cluster-collision check** | **`0 B` heap** streaming widgets & `argv` DFA | `@linear` `ProgressBarGuard` / `ThrobberGuard` / `RawModeGuard`; `--sim` virtual clock determinism |
| **`ADR-STD08-E`** | Civil Calendar (`SW-005`), Local `UtcOffset` & RFC 3339 / 9557 | Serial-division Hinnant `civil_from_days` (`2.2x` slower `to_date`); textbook `% 4 / % 100 / % 400` leap check (`3.6x` slower); duplicate TOML datetime parser | **Neri–Schneider (2023) EAF** `4 B` `Date`, `8 B` `Time`, `4 B` `UtcOffset`, `16 B` `DateTime`; Drepper–Neri–Schneider `i32` leap check; **RFC 8536 `TZif` v2/v3 + Win32 `GetTimeZoneInformationForYear`**; unified RFC 3339 / 9557 / TOML v1.1.0 codec | **`0 B` heap**, `16 B` GPR-pair `DateTime` | `UTC+0` deterministic local offset under `corex test --sim`; unifies `cx.serde.toml` validation |

---

### 1.1 ADR-STD08-A: Styled-String Surface Syntax vs. Extended FmtSpec vs. Comptime-Folded Typed S API

**Decision (`ADR-STD08-A`):** CoreX locks **Contender A – the typed, operator-composable (`|`) and fluent `cx.ansi.S` + `Style` API producing zero-allocation stack `Styled[T]` `Display` wrappers** – as its sole canonical terminal styling syntax (`0` `TokenKind` delta), rejecting inline `f"…"` style format specifiers (**Contender B**) and dedicated styled-string literal prefixes `s"…"` / `a"…"` (**Contender C**).

Surveying terminal styling mechanisms across Rust, Python, and Swift highlights the structural flaws of in-band string markup and untyped format specifiers. In Python's `rich`, embedding `[bold red]…[/]` markup inside strings creates recurring runtime failures whenever file paths, log lines, regular expressions, or user inputs contain square brackets: an unmatched closing tag such as `[/]` or `[/foo]` inside an interpolated fragment aborts execution with `rich.errors.MarkupError` unless every dynamic argument is wrapped in `rich.markup.escape()`. Rust's `color-print` (`cformat!("Done: <g,s>{count}</>")`) and `clml` avoid runtime tag parsing by expanding HTML-like tags inside a procedural macro at compile time, yet bake literal ANSI bytes directly into the format string – preventing dynamic user theme bindings (`theme.accent`), omitting `SGR 4:3` / `58` colored undercurls, and requiring a separate byte-stripping wrapper (`anstream`) to honor `NO_COLOR` or downgrade palettes at runtime. Swift's `StringInterpolationProtocol` (used in `LocalizedStringResource`, `AttributedString`, and Vapor's `ConsoleText` via `"\(user, .color(.blue), .bold)"`) achieves static type checking, but relies on variadic `appendInterpolation` builder calls that allocate intermediate buffers and force awkward nested string literals `"\("[ERROR]", .brightRed, .bold)"` when styling constant text. Conversely, Rust's `owo-colors` (`count.green().bold()`, `elapsed.style(theme.accent)`) achieves zero-allocation `no_std` formatting via typed `Display` wrappers interoperable with `anstyle::Style`, while `XulbuX`'s `S` (`(S.BOLD | S.BR.RED)("[ERROR]")`) combines concise `|` style-group algebra with automatic outer-attribute restoration across nested spans.

> **Visual – Typed cx.ansi.S Covers All Six CLI Workloads at Zero Token Cost While Fitting Style and Cell in 16 Bytes:** Top: Total character count across the four shared static snippets (Snippets 1–4, solid bars) plus dynamic theme and OSC 8 link snippets (Snippets 5–6, extended bars) alongside compile-time safety and TokenSet128 impact. Contender B fails on dynamic themes and links, while Contender C consumes CoreX's final spare TokenSet128 bit (127) and reintroduces bracket-escaping hazards. Bottom: Packing Color into 4 bytes lets both cx.ansi.Style and Phase 13.3 cx.tui.Cell fit inside 16 bytes (two 64-bit registers), cutting TUI grid memory by 3x relative to 48-byte heap/SSO cell designs.

Benchmarking the three CoreX contenders side-by-side across six real-world CLI snippets demonstrates why Contender A wins without syntactic or architectural compromise:

| Workload Snippet | Contender A: Typed `S` + `Style` (`0` Tokens) **(Winner)** | Contender B: Extended `f"…"` `FmtSpec` (`0` Tokens) | Contender C: Prefixed `s"…"` Markup (`+1` Token) |
| :--- | :--- | :--- | :--- |
| **1. Simple Status** | `f"Done: {S.GREEN.bold()(count)}"` (`32`) | `f"Done: {count:@green,bold}"` (`28`) | `s"Done: [green,bold]{count}[/]"` (`31`) |
| **2. Literal `[ERROR]` + Path** | `f"{S.BR.RED.bold()("[ERROR]")} cannot open {S.CYAN(path)}"` (`58`) | `f"{"[ERROR]":@br_red,bold} cannot open {path:@cyan}"` (`52`) | `s"[br_red,bold]\[ERROR][/] cannot open [cyan]{path}[/]"` (`55`) |
| **3. Hex Badge + Auto-FG** | `S.BG.hex("#67F").with_auto_fg().bold()(" WARN ")` (`48`) | `f"{" WARN ":@bg=#67F,auto_fg,bold}"` (`35`) | `s"[bg=#67F,auto_fg,bold] WARN [/]"` (`34`) |
| **4. Nested Shared-Reset (`22`)** | `(S.BOLD \| S.CYAN)(f"a {S.DIM("b")} c")` (`38`) | `f"{f"a {\"b\":@dim} c":@cyan,bold}"` (`35`) | `s"[cyan,bold]a [dim]b[/] c[/]"` (`30`) |
| **5. Dynamic Theme + `:08.2f`** | `f"{theme.accent(elapsed_ms):08.2f} ms"` (`38`) | **✗ Unsupported** (`FmtSpec` is static syntax) | `s"[{theme.accent}]{elapsed_ms:08.2f} ms[/]"` (`43`) |
| **6. OSC 8 Link + Curly UL** | `S.link(uri, S.BR.BLUE.curly().ul_hex("#F55")(f"{file}:{line}"))` (`63`) | **✗ Unsupported** (dynamic `uri` cannot fit `FmtSpec`) | `s"[link={uri},br_blue,curly,ul=#F55]{file}:{line}[/]"` (`53`) |
| **Total (`6 / 6` Workloads)** | **`277` chars (`6 / 6`, `0` escapes, `0` tokens)** | **Incomplete (`4 / 6` only, `150` chars)** | **`246` chars (`6 / 6`, escaping tax, `+1` token)** |

Contender B (`f"{expr:@style}"`) fails structurally because `PLAN.md` §2 and `STD-01` lock `FmtSpec` at an exact **8-byte (`u64`) packed bit-field**; widening `FmtSpec` to carry 24-bit foreground, background, and underline RGB triples would bloat every `FmtArg` across CoreX while still failing to bind runtime `Style` variables (`theme.accent`) or dynamic `OSC 8` URIs. Contender C (`s"…"`) saves 31 horizontal characters across the six snippets (`246` vs. `277` chars), but consumes bit `127` – the single remaining spare slot inside `DR-26`'s 16-byte register-pair `TokenSet128` (`127 / 128`) – while reintroducing `\[ERROR]` markup escaping, complicating `corex fmt` multiline dedentation, and violating **One Canonical Way** (`AGENTS.md` §4) by splitting string interpolation into two overlapping literal prefixes.

Under **Contender A (`cx.ansi.S`)**, every attribute (`S.BOLD`, `S.DIM`, `S.CYAN`, `S.BR.RED`, `S.BG.BLACK`) and color constructor (`S.rgb(r, g, b)`, `S.hex("#67F")`, `S.BG.hex("#67F")`, `S.ul_hex("#F55")`) evaluates at `comptime` to a 16-byte `Copy` **`Style`** value. Combining styles via `|` (`S.BOLD | S.BR.BLUE`) or fluent methods (`S.BR.BLUE.bold()`) folds at compile time to a single 16-byte constant. Applying a `Style` to any `T: Display` (`style(value)`) returns a stack-resident `Styled[T] { value: T, style: Style }` whose `Display.fmt` implementation pushes `style` onto the writer's inline `StyleStack`, forwards the outer numeric or alignment `FmtSpec` (such as `:08.2f`) directly to `value.fmt`, and pops `style` to restore any active outer attributes with **zero heap allocations**. When an entire styled string is known at compile time, `S.const_str(style, "text")` (or `comptime` `f"…"` `: str` assignment per `DR-26` `ADR-26D`) folds the rendered ANSI sequence straight into `.rodata`, whereas runtime streaming downgrades `Style` colors on the fly against `TermCaps.color_depth` (`TrueColor → Ansi256 → Ansi16 → None`) so `NO_COLOR` emits zero escape bytes without allocating stripped copies.

---

### 1.2 ADR-STD08-B: Terminal Escape-Sequence Compatibility Survey, 3-Tier DAG Partitioning, and 16-Byte cx.tui.Cell Reuse

**Decision (`ADR-STD08-B`):** CoreX standardizes on semicolon-separated `SGR 38;2;r;g;b` / `48;2;r;g;b` / `58;2;r;g;b` TrueColor, colon sub-parameter `SGR 4:1`–`4:5` styled underlines (avoiding ECMA-48 `SGR 21` bold-reset collisions), `OSC 2/7/8/52` (capped at `74,994` raw bytes for `OSC 52`), and `DECSET 2026` synchronized updates (disabled automatically inside `tmux < 3.7`), while partitioning `cx.color`, `cx.ansi`, and `cx.cli` into an acyclic three-tier DAG sharing `4 B` `Color` and `16 B` `Style` directly with `Phase 13.3` `cx.tui.Cell` (`16 B`).

Surveying primary emulator trackers, manual pages, and automated probe suites across Ghostty (1.0–1.4), Kitty, WezTerm, Alacritty (0.13–0.16+), iTerm2 (3.5+), Windows Terminal (1.19–1.25+) / ConPTY, and `tmux` (2.9–3.7) surfaces five cross-platform quirks that `cx.ansi` handles deterministically. First, although ITU-T T.416 defines colon-separated RGB sub-parameters (`38:2::r:g:b`), minimal CSI parsers (`rxvt-unicode`, `mlterm`, `cy`, and older `vte` releases) reject colons in `38`/`48`, whereas Ghostty, Kitty, WezTerm, Alacritty, iTerm2, Windows Terminal, VTE, and `tmux` all accept semicolon `38;2;r;g;b` and `48;2;r;g;b` (`38;5;n` / `48;5;n` for 256-color). Second, because ECMA-48 assigns `SGR 21` to *reset bold* rather than *double underline*, `cx.ansi` uses standard `SGR 4` for single underlines and Kitty's colon sub-parameters `4:2` (double), `4:3` (curly), `4:4` (dotted), and `4:5` (dashed) reset by `SGR 24`, paired with `SGR 58;2;r;g;b` / `59` underline coloring. Ghostty, Kitty, WezTerm, and Windows Terminal (ConPTY colored undercurl passthrough added in 1.19.240130002; small-font wave clamping fixed in 1.20.11271.0) render `4:2..5` and `58;2`, while iTerm2 renders `4:3` curly underlines, Alacritty added `4:3` and `58` in 0.13 (expanding dashed/dotted flags in subsequent releases, though older `0.13` builds lacked `4:4`), and `tmux` supports `4:x` since 2.9 (`Smulx`) and `58` since 3.0a (`Setulc`); `cx.ansi` degrades `4:2..5` to `4` whenever `TermCaps.styled_underlines` is false.

Third, `OSC 8` hyperlinks (`\x1b]8;;uri\x1b\\label\x1b]8;;\x1b\\`) work out of the box in Ghostty, Kitty, WezTerm, Alacritty (0.11+), iTerm2 (3.1+), and Windows Terminal, and in `tmux` 3.4+ when `terminal-features` includes `hyperlinks` (overridable via `FORCE_HYPERLINK=1`). For `OSC 52` clipboard writes (`\x1b]52;c;<base64>\x1b\\`), Ghostty, Kitty, WezTerm, Alacritty, Windows Terminal, Konsole (24.08+), iTerm2 (opt-in), and `tmux` 2.4+ (`set-clipboard external` forwards app sequences by default, while VTE/GNOME Terminal refuses `OSC 52`) accept write-only payloads; because `xterm` and `hterm` cap base64 payloads at `100,000` bytes (`74,994` raw UTF-8 bytes) and Ghostty logs an invalid-OSC warning on empty `52;c;` clears (`#8018`), `Term.copy_clipboard_osc52` enforces `MAX_OSC52_RAW_BYTES = 74,994`. Fourth, `DECSET 2026` synchronized output (`\x1b[?2026h` … `\x1b[?2026l`) eliminates mid-frame tearing in Ghostty (1.0+), Kitty, WezTerm, Alacritty (0.13+), iTerm2, Windows Terminal (1.25+), Rio (0.5.29), and `xterm.js`; however, `tmux` releases through `3.6` do not implement application-side mode 2026 per pane, causing cursor-jump flicker until **`tmux` 3.7** (`PR #4744`, which holds pane redraws up to a 1-second safety timeout and answers `DECRQM 2026`). `TermCaps.detect` therefore disables `sync_output_2026` under `$TMUX` unless `tmux >= 3.7` or `COREX_FORCE_SYNC_OUTPUT=1` is detected. Fifth, on Windows hosts running classic `conhost.exe` or CI runners outside Windows Terminal, `ENABLE_VIRTUAL_TERMINAL_PROCESSING` (`0x0004`) on output handles and `ENABLE_VIRTUAL_TERMINAL_INPUT` (`0x0200`) on input handles default to off (causing raw ANSI output and `0x08` vs. `0x7F` Backspace mismatches); `TermCaps.detect` enables `0x0004` on console output handles and `RawModeGuard` manages `0x0200` via RAII restoration.

Partitioning the library into three acyclic tiers keeps `cx.tui` zero-overhead and `wasm32` CLI binaries compact. In Rust's `ratatui`, each `buffer::Cell` stores a `24 B` `CompactString` plus `fg`, `bg`, `underline_color`, `modifier`, `diff_option`, and `skip` fields (`~32–48 B` per cell; Ratatui 0.30.1 notes `37.5 KB+` for a 1,200-cell refresh buffer). By encoding `cx.color.Color` in **4 bytes** (`{ kind: ColorKind, c0: u8, c1: u8, c2: u8 }`) and `cx.ansi.StyleAttrs` in **2 bytes**, `cx.ansi.Style` (`fg` + `bg` + `ul_color` + `attrs` + `resets`) fits in **16 bytes** (`2 × u64` registers, vs. `17+ B` in `owo-colors` 3.2 where 16 styles took `272 B`), and `Phase 13.3` `cx.tui.Cell` (`glyph_slot: u32` interning multi-codepoint clusters + `fg: Color` + `bg: Color` + `attrs: StyleAttrs` + `width_and_ul_idx: u16`) also fits in **exact 16 bytes** (`192 KiB` for an entire `200 × 60` 12,000-cell screen).

---

### 1.3 ADR-STD08-C: Perceptual Color Science (Oklab/Oklch), Dual APCA + WCAG 2.1 Auto-Contrast, Zero-LUT Quantization, and Scoped Nested SGR Stack

**Decision (`ADR-STD08-C`):** `cx.color` adopts **Oklab** (`ColorSpace.Oklab`) as the default gradient and blend interpolation space (alongside `.Oklch`, `.OklchLong`, `.LinearRgb`, `.Srgb`, `.Hsl`, and `.HslLong`), defaults badge foreground selection (`auto_text_fg` / `with_auto_fg`) to **APCA (`0.0.98G-4g`)** while providing **WCAG 2.1** ratio queries, quantizes TrueColor to `xterm-256` and `ANSI-16` via **`0 B` `.rodata` integer Redmean cube-plus-gray comparison**, and `cx.ansi` implements scoped nested SGR restoration via an **8-frame inline `StyleStack` (`132 B`)**.

> **Visual – Oklab Gradients, APCA Auto-Contrast, and Redmean Quantization Eliminate Perceptual Artifacts at Zero Heap Cost:** Top: Maximum deviation from linear perceived lightness (Oklab L) across 21-step gradients; Oklab holds lightness drift at or below 0.0013 versus up to 0.3178 in HSL. Middle: Foreground selection (#000000 vs. #FFFFFF) on eight saturated CLI badge backgrounds; WCAG 2.1 selects low-contrast black text on orange, blue, purple, and bright red, whereas APCA (0.0.98G-4g) selects high-contrast white text (|Lc| 60.1–71.7). Bottom: O(1) integer Redmean comparison against both the 6x6x6 cube and 24-step gray ramp fixes near-gray green tinting RGB(114,116,114) and cuts max ΔE_ok by 39.7% with zero .rodata lookup tables.

Björn Ottosson's Oklab model maps linear sRGB to cone-like responses via $\mathbf{M}_1$, applies a cube-root nonlinearity ($\gamma = 1/3$), and projects onto perceptual opponent coordinates $(L, a, b)$ via $\mathbf{M}_2$ (fitted against CAM16 lightness/chroma and IPT hue datasets under a D65 whitepoint). Across 21-step multi-stop evaluations (`Blue #0055FF → Yellow #FFDD00`, `Red #FF0040 → Cyan #00E5FF`, and `Purple #6677FF → Mint #00FFAA`), `XulbuX`'s previous `.Hsl` default exhibits severe perceived lightness buckling (`max |ΔL_ok| = 0.2782` and `0.3178`) because HSL assigns identical lightness to pure blue and pure yellow, while naive `.Srgb` sags through a muddy dark midpoint (`max |ΔL_ok| = 0.1591` on Red→Cyan). Cartesian **`.Oklab`** holds perceived lightness deviation within `0.0010–0.0013` (up to `159x` lower than sRGB and `318x` lower than HSL on complementary transitions), while polar **`.Oklch`** ($C = \sqrt{a^2 + b^2},\; h = \operatorname{atan2}(b, a)$) preserves vibrant midpoint chroma (`0.1430–0.1688` vs. `0.0473–0.0566`) and powers orthogonal perceptual color adjustments (`lighten`, `darken`, `saturate`, `desaturate`, `rotate_hue`) without shifting perceived hue.

For `XulbuX`-style filled badges (`with_auto_fg` / `with_auto_bg`), `ansi.py` and `color.py` previously evaluated `0.2126 * R + 0.7152 * G + 0.0722 * B < 128` directly on gamma-encoded sRGB bytes, picking black text on `ANSI Br.Blue` (`#3B8EEA`, weighted sum `131.0`) and `ANSI Br.Magenta` (`#D670D6`, sum `141.0`). Replacing that check with **WCAG 2.1** (`(L_max + 0.05) / (L_min + 0.05)`) degrades saturated badges even further: because WCAG 2.1's symmetric ratio ignores polarity and over-penalizes white text against mid-luminance backgrounds, WCAG 2.1 picks **Black `#000000`** on Brand Orange `#FF6600` (`7.15:1` vs. `2.94:1`), Bootstrap Blue `#007BFF` (`5.28:1` vs. `3.98:1`), XulbuX Purple `#6677FF` (`5.65:1` vs. `3.72:1`), and Bright Red `#F14C4C` (`5.88:1` vs. `3.57:1`). By contrast, **APCA (`0.0.98G-4g`, `apca-w3`)** models human spatial-frequency and polarity asymmetry (`normBG = 0.56`, `normTXT = 0.57` for dark-on-light; `revBG = 0.65`, `revTXT = 0.62` for light-on-dark; soft black clamp `blkThrs = 0.022`, `blkClmp = 1.414`, `scale = 1.14`, `loOffset = 0.027`), scoring **White `#FFFFFF`** at `|Lc|` in `60.1–71.7` (meeting APCA's `|Lc| >= 60` body-text threshold, vs. `+37.9` to `+49.3` for black) across all six mid-tone hues while cleanly selecting **Black `#000000`** on bright `#0DBC79` Green (`+56.0` vs. `-53.0`). `cx.color` exposes both `apca_contrast` (default for `auto_text_fg`) and `wcag21_contrast` for statutory WCAG 2.1 AA/AAA auditing.

For palette quantization, `ansi.py`'s `_rgb_to_ansi256` checked `red == green == blue` before testing the 24-step `232..255` grayscale ramp, causing near-gray `RGB(114, 116, 114)` to snap to green-tinted cube entry `65` (`RGB(95, 135, 95)`). Rather than embedding a `48 KB` LUT, `cx.color` evaluates both the nearest `6×6×6` cube coordinate (`[0, 95, 135, 175, 215, 255]`) and the nearest gray-ramp index (`gi = clamp((luma - 3) / 10, 0, 23)`), picking the minimum under integer **Redmean squared distance**:

$$d_{\text{redmean}}^2(C_1, C_2) = \left\lfloor \frac{(512 + \bar{r})\,\Delta r^2}{256} \right\rfloor + 4\,\Delta g^2 + \left\lfloor \frac{(767 - \bar{r})\,\Delta b^2}{256} \right\rfloor, \qquad \bar{r} = \left\lfloor \frac{r_1 + r_2}{2} \right\rfloor$$

This requires **`0 B` of `.rodata`** (`48 B` for the 16-entry `ANSI-16` RGB table), maps `RGB(114, 116, 114)` to exact gray index `243` (`RGB(118, 118, 118)`), and lowers `max ΔE_ok` by `39.7%` (`0.2496 → 0.1505`). Finally, `cx.ansi` replaces `ansi.py`'s heap string-list rebuilding (`_restore_reset_styles`) with an 8-frame inline `StyleStack` (`128 B` frame array + `4 B` depth = `132 B` stack): popping an inner span calls `emit_sgr_transition(leaving, restored)`, which emits targeted group resets (`22`, `23`, `24`, `25`, `27`, `28`, `29`, `39`, `49`, `55`, `59`) and immediately re-asserts any shared attribute still active in the outer frame (such as `SGR 1` bold after `SGR 22` clears an inner `SGR 2` dim span, or outer `fg` without an intermediate `39` flicker).

---

### 1.4 ADR-STD08-D: Console Aesthetic Boundary, Tear-Free DECSET 2026 Stdout Interception, Cross-OS Raw Keys, and Declarative CLI v2

**Decision (`ADR-STD08-D`):** `cx.cli` v2 enforces strict monochrome Unicode (`╭`, `│`, `╰`, `├`, `─`, `▸`, `•`, `✓`, `✗`, `⚠\u{FE0E}`) plus semantic ANSI across `corex`'s own toolchain output (`AGENTS.md` §5, zero colored emojis repository-wide), provides zero-heap streaming `write_banner` (`▄`/`▀`/`█`), `write_box` (`{hr}`), and `write_log` renderers for CLI apps, coordinates concurrent stdout/stderr writes across live `ProgressBarGuard` and `ThrobberGuard` displays via a `Context`-routed locked `LiveDisplayHook` bracketed in `DECSET 2026`, implements zero-`ncurses` POSIX `termios`/`poll` and Win32 `ReadConsoleInputW` raw-key prompts, and upgrades `@cli_command` v2 with `comptime`-highlighted `{cmd}` examples, counted `-vvv` (`u8`), optional-value `NUM?` flags, and `comptime` cluster-collision-verified multi-char short aliases (`-ng`).

> **Visual – Modern Terminal Escape Support Converges Across Six Emulators While tmux and ConPTY Dictate Safe Fallbacks:** Top: Escape-sequence support across target terminal emulators and tmux releases as of late 2026. Semicolon TrueColor (38;2 / 48;2 / 58;2), DECSCUSR cursor shapes, and OSC 2/7/8 work out of the box across all six native emulators, whereas tmux requires version 3.7+ for inner-pane DECSET 2026 synchronized output and terminal-features configuration for OSC 8. Bottom: When concurrent code writes to cx.io.stdout while a ProgressBar or Throbber is active, LiveDisplayHook emits erase-line, the log line, and the redrawn bar inside one atomic CSI ? 2026 h … CSI ? 2026 l write.

To prevent concurrent log output from corrupting active progress indicators, Rust's `indicatif` requires callers to manually wrap external stdout writes inside `pb.suspend(|| println!(…))` (which acquires an internal lock, clears the bar, runs the closure, and redraws) or route logs through `indicatif-log-bridge`, whereas `XulbuX` `console.py` monkey-patches `sys.stdout` with `_InterceptedOutput` and appends strings to a heap `list[str]`. CoreX unifies both ergonomics at zero heap cost by placing an optional `LiveDisplaySlot` pointer inside `cx.io`'s locked stdio controller (scoped cleanly via `Context` so deterministic `--sim` tasks never alias global mutable state). Whenever a `@linear ProgressBarGuard` or `@linear ThrobberGuard` is active and any thread flushes a newline-terminated write through `cx.io.stdout()` or `cx.io.stderr()`, the locked writer coalesces `\x1b[?2026h\r\x1b[2K` + `<log bytes>` + `<512 B stack-cached indicator frame>` + `\x1b[?2026l` into a single atomic buffer flush. Frame redraws throttle at `25 ms` (`40 Hz`, within the `30–60 Hz` tear-free window), smooth sub-cell progress uses 1/8th Unicode blocks (`█▉▊▋▌▍▎▏ `), throughput and `ETA` use an exponentially weighted moving average (`α = 0.15`), narrow terminals switch automatically to a bar-only `limited` layout when remaining columns drop below `min_bar_width` (`10` cells), and `corex test --sim` drives `ThrobberGuard` ticks cooperatively from `SimWorld.monotonic_ns` without spawning background threads.

For interactive prompts (`confirm`, `select`, `prompt_input`, `password`, mirroring Rust `dialoguer` / `inquire` / `promptuity` and Go `charmbracelet/huh` without linking `ncurses` or `libc`), `read_key` pairs `@linear RawModeGuard` (`tcgetattr`/`tcsetattr` + optional Kitty `\x1b[>1u` on POSIX; `ENABLE_VIRTUAL_TERMINAL_INPUT` `0x0200` save/restore on Windows) with direct OS syscalls. On POSIX, reading `0x1B` triggers a `25 ms` `poll` wait to distinguish bare `Escape` from `CSI` (`\x1b[…`), `SS3` (`\x1bO…`), Kitty CSI-u (`\x1b[code;mod u`), xterm `modifyOtherKeys` (`\x1b[27;mod;code~`), and `Alt+<utf8>` chords; on Windows, `ReadConsoleInputW` decodes `KEY_EVENT_RECORD` virtual keys, modifiers, and UTF-16 surrogate pairs directly.

Finally, `@cli_command` v2 merges `XulbuX` `ArgumentParser`'s expressive help cards and flag shapes onto `STD-04`'s reflection architecture. During `MirVm` evaluation of `render_help_text[T]()`, a non-backtracking `comptime` shell-token scanner highlights `{cmd}` `examples` (`S.BR.GREEN` command stem + `S.DIM` extension, `S.BR.BLUE` options and values, `S.BR.CYAN` positionals) and `controls` (`S.DIM("+")` chord separators inside `S.BR.RED` key caps) straight into `.rodata` with **zero runtime regexes**. Simultaneously, `@cli_command` v2 supports counted `u8` flags (`-vvv` → `3`), optional-value flags via `default_missing: str?` (`--context` → `.Some(3)` vs. `--context=5` → `.Some(5)` vs. omitted → `.None`, matching `clap` v4's `default_missing_value` + `num_args(0..=1)`), and multi-char short aliases (`@flag(short_alias: "ng")` → `-ng`). To keep POSIX single-char clustering (`-vq`, `-j8`) 100% unambiguous alongside multi-char short aliases, `validate_cli_schema[T]()` enforces the **Short-Flag Cluster-Collision Invariant** at `comptime`:

$$\forall m = c_0 c_1 \dots c_{k-1} \in \mathcal{M}_{\text{short}} \;(k \ge 2): \quad \neg\Big(\big(\forall j < k,\; c_j \in \mathcal{S}_{\text{bool}}\big) \;\lor\; \big(\exists r < k:\; (\forall j < r,\; c_j \in \mathcal{S}_{\text{bool}}) \land c_r \in \mathcal{S}_{\text{val}}\big)\Big)$$

rejecting `-ng` at compile time whenever `-n` and `-g` could form a valid single-char POSIX cluster!

---

### 1.5 ADR-STD08-E: Euclidean-Affine Civil Calendar (Neri–Schneider 2023), Cross-OS Local UtcOffset, and Unified RFC 3339 / RFC 9557 / TOML Codec in cx.time

**Decision (`ADR-STD08-E`):** `cx.time` resolves `SW-005` by implementing **Cassio Neri and Lorenz Schneider's (2023) Euclidean Affine Functions (EAF)** over compact `@no_alloc @no_panic` `Copy` structs (`Date` `4 B`, `Time` `8 B`, `UtcOffset` `4 B`, `DateTime` `16 B`), **Drepper–Neri–Schneider's unrolled 32-bit leap-year predicate**, zero-`libc` **RFC 8536 `TZif` v2/v3/v4** and **Win32 `GetTimeZoneInformationForYear`** local-offset resolution (returning deterministic `UTC+0` under `corex test --sim`), and a single non-backtracking **RFC 3339 / RFC 9557 (`IXDTF`) / ISO-8601 / TOML v1.1.0** parser and `FmtSpec` formatter shared directly with `cx.serde.toml`.

> **Visual – Neri–Schneider EAF Doubles Civil-Date Speed Over libc++ While Keeping Freestanding Wasm CLI Binaries at 5.18 KiB:** Top: Published Neri and Schneider speedup factors for EAF to_date (rata die to year-month-day), to_rata_die, and Drepper–Neri–Schneider unrolled leap-year checks relative to standard library baselines; EAF reaches 2.2x over libc++ (Howard Hinnant) and 6.5x over glibc by replacing chained divisions with independent 64-bit reciprocal multiplications. Bottom: Modeled freestanding wasm32 section breakdown for an argv-only cx.cli v2 application; tree-shaking unreferenced Oklab, widget, and Unicode trie symbols keeps the linked binary at 5,308 B (4,932 B headroom below the 10 KiB ceiling).

Howard Hinnant's classic `civil_from_days` algorithm (`yoe = (doe - doe/1460 + doe/36524 - doe/146096) / 365`, followed by `doy` subtraction and `(5*doy + 2) / 153`) executes a serial dependency chain of integer divisions and requires careful floor-division handling for negative dates (a source of repeated copy-paste drift across systems projects, as seen in Apache DataFusion Comet `#6997`). In *Software: Practice and Experience* (2023, adopted in GCC 11+ `libstdc++`, the Linux kernel, and .NET), Neri and Schneider shift the Unix epoch (`1970-01-01`) by `s = 14,694` 400-year eras (`K = 719,468 + 146,097 * 14,694 = 2,147,468,786`, `L = 400 * 14,694 = 5,877,600`) into unsigned March-based years where leap day sits at the very end of the year. Within each century, quarter-days $N_2 = 4 N_C + 3$ split into year-of-century $Z$ and March-based day-of-year $N_Y$ simultaneously via one 64-bit multiplication by $\lceil 2^{32} / 1461 \rceil = 2{,}939{,}745$:

$$P_2 = 2{,}939{,}745 \times N_2, \qquad Z = \left\lfloor \frac{P_2}{2^{32}} \right\rfloor, \qquad N_Y = \left\lfloor \frac{P_2 \bmod 2^{32}}{4 \times 2{,}939{,}745} \right\rfloor$$

while $N_3 = 2{,}141 N_Y + 197{,}913$ yields month $M = N_3 \gg 16$ and day $D = \lfloor (N_3 \bmod 2^{16}) / 2{,}141 \rfloor$ in parallel without data hazards. In Neri and Schneider's published benchmark suite (`cassioneri/calendar`), EAF `to_date` runs **2.2x faster than `libc++` (Hinnant)**, **2.2x faster than OpenJDK**, **3.7x faster than .NET**, and **6.5x faster than `glibc`**, while `to_rata_die` runs **1.7x faster than `libc++` and Boost**. Complementing EAF, Drepper–Neri–Schneider's unrolled 32-bit leap-year test checks divisibility by `25` via modular reciprocal multiplication (`((year as u32) *% 3_264_175_145_u32 +% 85_899_345_u32) < 171_798_691_u32`) to select bitwise mask `15` vs. `3`, holding across the entire signed `i32` range at **3.3x–3.6x** the speed of textbook `% 4 / % 100 / % 400` checks, and non-February month lengths reduce to `30_u8 | (month ^ (month >> 3))` (`100%` exact across `1..=12`, `0 B` LUT).

For local time zones without `libc` `localtime_r` locks, `UtcOffset.local_at_unix_secs`: (1) returns `UtcOffset.UTC` (`+00:00`) deterministically whenever `Context` runs under `corex test --sim`; (2) on POSIX, evaluates `$TZ` proleptic rules (`std offset[dst[offset],Mm.w.d/time,Mm.w.d/time]`, inverting POSIX's west-positive sign) or binary-searches the 64-bit Version 2/3 transition block of `/etc/localtime` (`RFC 8536`, cached in a bounded 4 KiB static buffer keyed by `(mtime_ns, size)`); and (3) on Windows, queries `kernel32!GetTimeZoneInformationForYear` and negates `Bias + StandardBias/DaylightBias` (`UTC = local + Bias`). Finally, `DateTime.parse_rfc3339` unifies RFC 3339, RFC 9557 (`IXDTF` `[TimeZone]` and `[!u-ca=gregorian]` critical `!` flag validation), and `cx.serde.toml`'s TOML v1.1.0 optional-second `HH:MM` datetime rules in one `@no_alloc @no_panic` DFA.

---

## 2. Deliverable 2: Complete Canonical CoreX (.cx) Public API Catalog

All four standard-library modules below follow `AGENTS.md` §6–§7, `DR-24`, `DR-26`, and `DR-27`: top-of-file `/#` module headers, structured type-free `/|` docstrings (`: param:`, `->`, `! Variant:`, `?`, `unsafe:` in exact signature and enum declaration order), 90-character centered section dividers, `=> expr;` single-expression value functions, concrete `&mut cx.io.Writer` handles, descriptive variable names, American English, and zero colored emojis.

### 2.1 stdlib/cx/color.cx: Perceptual Color Spaces, APCA/WCAG Contrast, and Fast Quantization

```cx
/# Perceptual & sRGB Color Science, APCA/WCAG Contrast, and Palette Quantization (`STD-08`)
/#
/# Pure `@no_alloc @no_panic` value types (`Rgba`, `Color`, `Hsla`, `Oklab`, `Oklch`),
/# `comptime`-verified hex constructors, perceptual multi-stop gradient interpolation,
/# APCA (`0.0.98G-4g`) and WCAG 2.1 contrast math, and O(1) Redmean terminal quantization.

use cx.math;

// ---------------------------------------- TYPES ----------------------------------------

/| Discriminant tag for 4-byte terminal [`Color`] values shared by `cx.ansi` and `cx.tui`.
@derive(Copy, Equatable, Comparable, Hash, Debug)
pub enum ColorKind: u8 {
    /| Inherit the terminal emulator's active default foreground, background, or underline color.
    Default = 0,
    /| Standard or bright 4-bit ANSI palette index (`0..=15`).
    Ansi16 = 1,
    /| 8-bit `xterm-256` palette index (`0..=255`).
    Ansi256 = 2,
    /| Direct 24-bit sRGB TrueColor (`red`, `green`, `blue` in `0..=255`).
    Rgb = 3,
}

/| Named 4-bit ANSI-16 color indices (`0..=7` standard, `8..=15` bright).
@derive(Copy, Equatable, Comparable, Hash, Debug)
pub enum Ansi16: u8 {
    Black = 0,
    Red = 1,
    Green = 2,
    Yellow = 3,
    Blue = 4,
    Magenta = 5,
    Cyan = 6,
    White = 7,
    BrightBlack = 8,
    BrightRed = 9,
    BrightGreen = 10,
    BrightYellow = 11,
    BrightBlue = 12,
    BrightMagenta = 13,
    BrightCyan = 14,
    BrightWhite = 15,
}

/| Supported color-depth capability tiers for terminal downsampling.
@derive(Copy, Equatable, Comparable, Hash, Debug)
pub enum ColorDepth: u8 {
    /| Disable all ANSI color emission (`NO_COLOR`, `TERM=dumb`, or `--color=never`).
    None = 0,
    /| 16-color standard + bright ANSI SGR (`30..37`, `90..97`, `40..47`, `100..107`).
    Ansi16 = 1,
    /| 256-color `xterm` indexed SGR (`38;5;n`, `48;5;n`, `58;5;n`).
    Ansi256 = 2,
    /| 24-bit TrueColor RGB SGR (`38;2;r;g;b`, `48;2;r;g;b`, `58;2;r;g;b`).
    TrueColor = 3,
}

/| Exact 4-byte (`align 4`) terminal color shared zero-copy across `cx.ansi.Style` and `cx.tui.Cell`.
@repr(C, align: 4) @derive(Copy, Equatable, Hash, Debug)
pub struct Color {
    /| Encoding family (`Default`, `Ansi16`, `Ansi256`, or `Rgb`).
    pub kind: ColorKind = .Default,
    /| Red channel (`Rgb`), palette index (`Ansi16` / `Ansi256`), or `0` (`Default`).
    pub c0: u8 = 0_u8,
    /| Green channel (`Rgb`) or `0`.
    pub c1: u8 = 0_u8,
    /| Blue channel (`Rgb`) or `0`.
    pub c2: u8 = 0_u8,
}

/| Exact 4-byte 8-bit-per-channel sRGB + straight-alpha color (`alpha == 255` opaque).
@repr(C, align: 4) @derive(Copy, Equatable, Hash, Debug)
pub struct Rgba {
    /| Red channel (`0..=255`).
    pub red: u8,
    /| Green channel (`0..=255`).
    pub green: u8,
    /| Blue channel (`0..=255`).
    pub blue: u8,
    /| Straight alpha channel (`0..=255`, default `255` opaque).
    pub alpha: u8 = 255_u8,
}

/| 16-byte cylindrical HSL + alpha color (`hue` in `[0.0, 360.0)`, `sat`/`light`/`alpha` in `[0.0, 1.0]`).
@repr(C) @derive(Copy, Equatable, Debug)
pub struct Hsla {
    /| Hue angle in degrees (`[0.0, 360.0)`).
    pub hue: f32,
    /| Saturation fraction (`[0.0, 1.0]`).
    pub sat: f32,
    /| Lightness fraction (`[0.0, 1.0]`).
    pub light: f32,
    /| Straight alpha fraction (`[0.0, 1.0]`).
    pub alpha: f32 = 1.0_f32,
}

/| 16-byte Björn Ottosson Oklab perceptual opponent color (`D65` whitepoint).
@repr(C) @derive(Copy, Equatable, Debug)
pub struct Oklab {
    /| Perceived lightness (`0.0` pure black to `1.0` reference white).
    pub lightness: f32,
    /| Green (`< 0`) to red (`> 0`) opponent axis (typically `-0.4..=0.4`).
    pub a: f32,
    /| Blue (`< 0`) to yellow (`> 0`) opponent axis (typically `-0.4..=0.4`).
    pub b: f32,
    /| Straight alpha fraction (`[0.0, 1.0]`).
    pub alpha: f32 = 1.0_f32,
}

/| 16-byte polar Oklch perceptual color (`lightness`, `chroma`, `hue` degrees, `alpha`).
@repr(C) @derive(Copy, Equatable, Debug)
pub struct Oklch {
    /| Perceived lightness (`[0.0, 1.0]`).
    pub lightness: f32,
    /| Chromatic intensity (`>= 0.0`, typically `0.0..=0.37` inside sRGB).
    pub chroma: f32,
    /| Perceptual hue angle in degrees (`[0.0, 360.0)`).
    pub hue: f32,
    /| Straight alpha fraction (`[0.0, 1.0]`).
    pub alpha: f32 = 1.0_f32,
}

/| Color interpolation space for `blend` and multi-stop ANSI gradients.
@derive(Copy, Equatable, Debug)
pub enum ColorSpace: u8 {
    /| Perceptually uniform Cartesian Oklab (default; linear perceived lightness).
    Oklab = 0,
    /| Polar Oklch shortest-arc hue traversal (preserves midpoint chroma).
    Oklch = 1,
    /| Polar Oklch longest-arc hue traversal.
    OklchLong = 2,
    /| Gamma-expanded physical linear sRGB.
    LinearRgb = 3,
    /| Direct gamma-encoded 8-bit sRGB channel lerp.
    Srgb = 4,
    /| Cylindrical HSL shortest-arc hue traversal.
    Hsl = 5,
    /| Cylindrical HSL longest-arc hue traversal.
    HslLong = 6,
}

/| Text contrast evaluation model for `auto_text_fg` and accessibility gates.
@derive(Copy, Equatable, Debug)
pub enum ContrastMethod: u8 {
    /| Accessible Perceptual Contrast Algorithm (`apca-w3` `0.0.98G-4g`, polarity-aware `Lc`).
    Apca = 0,
    /| W3C WCAG 2.1 symmetric relative-luminance ratio (`1.0..=21.0`).
    Wcag21 = 1,
}

/| Normalized color stop pairing an [`Rgba`] color with a clamped `[0.0, 1.0]` position.
@repr(C) @derive(Copy, Equatable, Debug)
pub struct GradientStop {
    /| Stop color at `position`.
    pub color: Rgba,
    /| Normalized stop coordinate in `[0.0, 1.0]`.
    pub position: f32,
}

/| Error returned when parsing a runtime CSS/CLI hex color string fails.
@derive(Copy, Equatable, Debug)
pub enum HexColorError: u8 {
    /| Input length after optional `#` or `0x` was not `3`, `4`, `6`, or `8` bytes.
    InvalidLength = 1,
    /| Input contained a non-hexadecimal byte outside `0-9`, `a-f`, `A-F`.
    InvalidHexDigit = 2,
}

// ------------------------------------- PUBLIC API --------------------------------------

impl Rgba {
    pub const BLACK: Rgba = Rgba { red: 0_u8, green: 0_u8, blue: 0_u8, alpha: 255_u8 };
    pub const WHITE: Rgba = Rgba { red: 255_u8, green: 255_u8, blue: 255_u8, alpha: 255_u8 };

    /| Constructs an opaque or translucent sRGB color from 8-bit channels.
    @no_alloc @no_panic @must_use
    pub comptime fn new(red: u8, green: u8, blue: u8, alpha: u8 = 255_u8) -> Self =>
        Self { red, green, blue, alpha };

    /| Parses `#RGB`, `#RGBA`, `#RRGGBB`, or `#RRGGBBAA` (`#` / `0x` optional) at compile time,
    /| halting compilation via `@compile_error` on malformed hex literals.
    /|
    /| : literal: Compile-time hex color string literal.
    /| -> Validated [`Rgba`] constant folded into `.rodata` or immediate instructions.
    @no_alloc @must_use
    pub comptime fn hex(comptime literal: str, /) -> Self;

    /| Parses `#RGB`, `#RGBA`, `#RRGGBB`, or `#RRGGBBAA` (`#` / `0x` optional) at runtime.
    /|
    /| : raw: Untrusted hex color slice.
    /| -> Parsed [`Rgba`] value.
    /| ! InvalidLength: Trimmed hex payload length is not `3`, `4`, `6`, or `8`.
    /| ! InvalidHexDigit: Encountered a byte outside `[0-9A-Fa-f]`.
    @no_alloc @no_panic @must_use
    pub comptime fn parse_hex(raw: str, /) -> Self!HexColorError;

    /| Unpacks a 24-bit `0xRRGGBB` integer into an opaque [`Rgba`].
    @no_alloc @no_panic @must_use
    pub comptime fn from_u24(rgb_hex: u32, /) -> Self => Self {
        red: ((rgb_hex >> 16) & 0xFF_u32) as u8,
        green: ((rgb_hex >> 8) & 0xFF_u32) as u8,
        blue: (rgb_hex & 0xFF_u32) as u8,
        alpha: 255_u8,
    };

    /| Packs RGB channels into a 24-bit `0x00RRGGBB` integer without leading-zero distortion.
    @no_alloc @no_panic @must_use
    pub fn to_u24(self) -> u32 =>
        ((self.red as u32) << 16) | ((self.green as u32) << 8) | (self.blue as u32);

    /| Converts this sRGB color into [`Hsla`], [`Oklab`], [`Oklch`], or terminal [`Color`].
    @no_alloc @no_panic @must_use pub fn to_hsla(self) -> Hsla;
    @no_alloc @no_panic @must_use pub fn to_oklab(self) -> Oklab;
    @no_alloc @no_panic @must_use pub fn to_oklch(self) -> Oklch;
    @no_alloc @no_panic @must_use pub fn to_color(self) -> Color =>
        Color { kind: .Rgb, c0: self.red, c1: self.green, c2: self.blue };

    /| Perceptual color adjustments operating in polar [`Oklch`] (`amount` clamped to `[0.0, 1.0]`).
    @no_alloc @no_panic @must_use pub fn lighten(self, amount: f32, /) -> Self;
    @no_alloc @no_panic @must_use pub fn darken(self, amount: f32, /) -> Self;
    @no_alloc @no_panic @must_use pub fn saturate(self, amount: f32, /) -> Self;
    @no_alloc @no_panic @must_use pub fn desaturate(self, amount: f32, /) -> Self;
    @no_alloc @no_panic @must_use pub fn rotate_hue(self, degrees: f32, /) -> Self;
    @no_alloc @no_panic @must_use pub fn complementary(self) -> Self => self.rotate_hue(180.0_f32);
    @no_alloc @no_panic @must_use pub fn invert(self, *, invert_alpha: bool = false) -> Self;
    @no_alloc @no_panic @must_use pub fn to_grayscale(self) -> Self;
    @no_alloc @no_panic @must_use pub fn with_alpha(self, alpha: u8, /) -> Self =>
        Self { alpha, ..self };

    /| Blends `self` (`ratio = 0.0`) toward `other` (`ratio = 1.0`) in `space` (default `.Oklab`).
    @no_alloc @no_panic @must_use
    pub fn blend(self, other: Self, /, ratio: f32 = 0.5_f32, *, space: ColorSpace = .Oklab) -> Self;

    /| Computes IEC 61966-2-1 WCAG 2.1 relative luminance `Y` in `[0.0, 1.0]`.
    @no_alloc @no_panic @must_use pub fn wcag21_luminance(self) -> f32;

    /| Computes WCAG 2.1 symmetric contrast ratio in `[1.0, 21.0]` between `self` and `background`.
    @no_alloc @no_panic @must_use pub fn wcag21_contrast(self, background: Self, /) -> f32;

    /| Computes signed APCA (`0.0.98G-4g`) perceptual lightness contrast `Lc` (`~ -108..+106`)
    /| for `self` rendered as text foreground over `background` (`> 0` dark-on-light, `< 0` light-on-dark).
    @no_alloc @no_panic @must_use pub fn apca_contrast(self, background: Self, /) -> f32;

    /| Selects [`Rgba.BLACK`] or [`Rgba.WHITE`] maximizing readability as text over `self` background.
    @no_alloc @no_panic @must_use
    pub fn auto_text_fg(self, *, method: ContrastMethod = .Apca) -> Self;

    /| Quantizes 24-bit sRGB to `xterm-256` (`16..=255`) using `0 B` `.rodata` Redmean cube+gray math.
    @no_alloc @no_panic @must_use pub fn to_ansi256(self) -> u8;

    /| Quantizes 24-bit sRGB to the closest `0..=15` [`Ansi16`] index using Redmean distance.
    @no_alloc @no_panic @must_use pub fn to_ansi16(self) -> Ansi16;
}

impl Hsla {
    @no_alloc @no_panic @must_use pub fn to_rgba(self) -> Rgba;
}

impl Oklab {
    @no_alloc @no_panic @must_use pub fn to_rgba(self) -> Rgba;
    @no_alloc @no_panic @must_use pub fn to_oklch(self) -> Oklch;
    @no_alloc @no_panic @must_use pub fn lerp(self, other: Self, ratio: f32, /) -> Self;
}

impl Oklch {
    @no_alloc @no_panic @must_use pub fn to_oklab(self) -> Oklab;
    @no_alloc @no_panic @must_use pub fn to_rgba(self) -> Rgba => self.to_oklab().to_rgba();
}

impl Color {
    pub const DEFAULT: Color = Color { .. };

    @no_alloc @no_panic @must_use
    pub comptime fn ansi16(idx: Ansi16, /) -> Self =>
        Self { kind: .Ansi16, c0: idx as u8, c1: 0_u8, c2: 0_u8 };

    @no_alloc @no_panic @must_use
    pub comptime fn ansi256(code: u8, /) -> Self =>
        Self { kind: .Ansi256, c0: code, c1: 0_u8, c2: 0_u8 };

    @no_alloc @no_panic @must_use
    pub comptime fn rgb(red: u8, green: u8, blue: u8, /) -> Self =>
        Self { kind: .Rgb, c0: red, c1: green, c2: blue };

    @no_alloc @must_use
    pub comptime fn hex(comptime literal: str, /) -> Self =>
        Rgba.hex(literal).to_color();

    /| Resolves any palette or RGB [`Color`] to sRGB coordinates for contrast and gradient math.
    @no_alloc @no_panic @must_use pub fn to_rgba(self) -> Rgba;

    /| Selects optimal high-contrast black or white [`Color`] against `self` using APCA or WCAG 2.1.
    @no_alloc @no_panic @must_use
    pub fn auto_text_color(self, *, method: ContrastMethod = .Apca) -> Self =>
        self.to_rgba().auto_text_fg(method: method).to_color();

    /| Downsamples `self` cleanly to fit `depth` (`TrueColor -> Ansi256 -> Ansi16 -> Default`).
    @no_alloc @no_panic @must_use pub fn downsample(self, depth: ColorDepth, /) -> Self;
}

/| Evaluates a sorted slice of [`GradientStop`]s at normalized coordinate `position` in `[0.0, 1.0]`.
@no_alloc @no_panic @must_use
pub fn sample_gradient(stops: &[GradientStop], position: f32, /, *, space: ColorSpace = .Oklab) -> Rgba;
```

---

### 2.2 stdlib/cx/ansi.cx: 16-Byte Style, Terse S Builder, Scoped SGR Engine, Layout, and Term Guards

```cx
/# Scoped Nested ANSI SGR Engine (`S`), ANSI-Preserving Layout, and `@linear` `Term` Guards (`STD-08`)
/#
/# Provides the exact 16-byte `Copy` `Style` descriptor shared with `cx.tui`, the zero-allocation
/# `S` operator/fluent styling API, 8-frame inline `StyleStack` SGR restoration, multi-stop 2D
/# gradients, `UAX #29` + `wcwidth` ANSI text layout, and `@linear` terminal restoration guards.

use cx.color.{Ansi16, Color, ColorDepth, ColorSpace, ContrastMethod, GradientStop, Rgba};
use cx.io.{IoError, Writer};
use cx.mem.Arena;
use cx.path.Path;

// ---------------------------------------- TYPES ----------------------------------------

/| User or CLI `--color` preference policy.
@derive(Copy, Equatable, Debug)
pub enum ColorChoice: u8 {
    /| Auto-detect TTY, `NO_COLOR`, `FORCE_COLOR`, `COLORTERM`, and `$TERM`.
    Auto = 0,
    /| Force ANSI emission regardless of TTY redirection (`TrueColor` unless capped).
    Always = 1,
    /| Strip all ANSI SGR and OSC 8 formatting.
    Never = 2,
}

/| Underline decoration geometry (`SGR 4` and Kitty/ECMA sub-parameters `4:1..5`).
@derive(Copy, Equatable, Comparable, Hash, Debug)
pub enum UnderlineKind: u8 {
    None = 0,
    Single = 1,
    Double = 2,
    Curly = 3,
    Dotted = 4,
    Dashed = 5,
}

/| Packed 16-bit SGR attribute flags shared between `cx.ansi.Style` and `Phase 13.3` `cx.tui.Cell`.
@derive(Copy, Equatable, Hash, Debug)
pub bit_field StyleAttrs: u16 {
    /| Bold / increased intensity (`SGR 1`, reset `22`).
    pub bold: bool | 1,
    /| Faint / decreased intensity (`SGR 2`, reset `22`).
    pub dim: bool | 1,
    /| Italicized glyph posture (`SGR 3`, reset `23`).
    pub italic: bool | 1,
    /| Underline style (`0 = None`, `1..=5` = `Single`..`Dashed`, reset `24`).
    pub underline: u8 | 3,
    /| Slow blink (`SGR 5`, reset `25`).
    pub blink: bool | 1,
    /| Reverse video fg/bg swap (`SGR 7`, reset `27`).
    pub inverse: bool | 1,
    /| Concealed / invisible text (`SGR 8`, reset `28`).
    pub hidden: bool | 1,
    /| Crossed-out / strikethrough (`SGR 9`, reset `29`).
    pub strike: bool | 1,
    /| Top overline (`SGR 53`, reset `55`).
    pub overline: bool | 1,
    /| Reserved zero bits for `cx.tui.Cell` parity.
    pub _reserved: u8 | 5,
}

/| Explicit SGR group reset bitmask for open-only / bare reset tokens (`S.RESET_FG`, `S.RESET`).
@derive(Copy, Equatable, Hash, Debug)
pub bit_field ResetMask: u16 {
    pub all: bool | 1,
    pub intensity: bool | 1,
    pub italic: bool | 1,
    pub underline: bool | 1,
    pub blink: bool | 1,
    pub inverse: bool | 1,
    pub hidden: bool | 1,
    pub strike: bool | 1,
    pub overline: bool | 1,
    pub fg: bool | 1,
    pub bg: bool | 1,
    pub ul_color: bool | 1,
    pub _reserved: u8 | 4,
}

/| Exact 16-byte (`align 4`) `Copy` terminal style value (`fg` + `bg` + `ul_color` + `attrs` + `resets`).
@repr(C, align: 4) @derive(Copy, Equatable, Hash, Debug)
pub struct Style {
    /| Foreground text color (`4 B`).
    pub fg: Color = Color.DEFAULT,
    /| Background cell color (`4 B`).
    pub bg: Color = Color.DEFAULT,
    /| Independent underline color (`SGR 58`, `4 B`; `Color.DEFAULT` tracks `fg`).
    pub ul_color: Color = Color.DEFAULT,
    /| Packed boolean and underline-geometry modifiers (`2 B`).
    pub attrs: StyleAttrs = StyleAttrs {
        bold: false, dim: false, italic: false, underline: 0_u8,
        blink: false, inverse: false, hidden: false, strike: false, overline: false, _reserved: 0_u8,
    },
    /| Explicit SGR reset directives (`2 B`).
    pub resets: ResetMask = ResetMask {
        all: false, intensity: false, italic: false, underline: false, blink: false,
        inverse: false, hidden: false, strike: false, overline: false,
        fg: false, bg: false, ul_color: false, _reserved: 0_u8,
    },
}

/| Detected terminal emulator capabilities cached per file descriptor.
@derive(Copy, Equatable, Debug)
pub struct TermCaps {
    pub color_depth: ColorDepth = .None,
    pub is_tty: bool = false,
    pub sync_output_2026: bool = false,
    pub styled_underlines: bool = false,
    pub osc8_hyperlinks: bool = false,
    pub osc52_clipboard: bool = false,
    pub kitty_keyboard: bool = false,
    pub width_cols: u16 = 80_u16,
    pub height_rows: u16 = 24_u16,
}

/| Zero-allocation stack `Display` wrapper applying [`Style`] around `value` with `FmtSpec` forwarding.
@derive(Copy, Debug)
pub struct Styled[T] {
    pub value: T,
    pub style: Style,
}

/| Zero-allocation stack `Display` wrapper emitting an `OSC 8` clickable hyperlink around `value`.
@derive(Copy, Debug)
pub struct Hyperlink[T] {
    pub uri: str,
    pub value: T,
    pub style: Style = Style.PLAIN,
}

/| Granularity unit for 1D/2D terminal text gradients.
@derive(Copy, Equatable, Debug)
pub enum GradientUnit: u8 {
    /| Color every `UAX #29` extended grapheme cluster individually.
    Char = 0,
    /| Color contiguous non-whitespace word runs identically.
    Word = 1,
    /| Color each line uniformly along the 2D projection vector.
    Line = 2,
}

/| Zero-allocation multi-stop 2D gradient descriptor applicable to any `str` payload.
@derive(Copy, Debug)
pub struct GradientSpec {
    pub stops: &[GradientStop],
    pub angle_deg: f32 = 0.0_f32,
    pub space: ColorSpace = .Oklab,
    pub unit: GradientUnit = .Char,
    pub cell_aspect: f32 = 2.0_f32,
    pub is_bg: bool = false,
    pub skip_whitespace: bool = true,
    pub base_style: Style = Style.PLAIN,
}

/| DECSCUSR hardware cursor shapes (`CSI Ps SP q`).
@derive(Copy, Equatable, Debug)
pub enum CursorShape: u8 {
    DefaultUser = 0,
    BlinkingBlock = 1,
    SteadyBlock = 2,
    BlinkingUnderline = 3,
    SteadyUnderline = 4,
    BlinkingBar = 5,
    SteadyBar = 6,
}

/| Error returned when an `OSC 52` clipboard write exceeds safe terminal limits.
@derive(From, Equatable, Debug)
pub enum Osc52Error {
    /| Raw UTF-8 length exceeded `MAX_OSC52_RAW_BYTES` (`74,994` bytes = `100,000` base64 bytes).
    PayloadTooLarge { byte_len: usize, max_bytes: usize },
    /| Underlying `Writer` failed while streaming the escape sequence.
    @from Io(IoError),
}

/| `@linear` RAII guard guaranteeing cursor restoration (`\x1b[?25h`) on scope exit or unwind.
@linear
pub struct HiddenCursorGuard {
    out: &mut Writer,
    active: bool,
}

/| `@linear` RAII guard guaranteeing alternate-screen exit (`\x1b[?1049l`) on scope exit or unwind.
@linear
pub struct AltScreenGuard {
    out: &mut Writer,
    active: bool,
}

/| `@linear` RAII guard bracketing a tear-free `DECSET 2026` synchronized frame (`\x1b[?2026l`).
@linear
pub struct SyncUpdateGuard {
    out: &mut Writer,
    active: bool,
}

/| `@linear` RAII guard restoring POSIX `termios` / Win32 Console modes and Kitty key stack.
@linear
pub struct RawModeGuard {
    fd_or_handle: usize,
    saved_state: [u8; 64],
    kitty_pushed: bool,
    active: bool,
}

// ------------------------------------- PUBLIC API --------------------------------------

impl TermCaps {
    /| Detects terminal capabilities for `stream_fd` (`1` = stdout, `2` = stderr), enabling Win32
    /| VT output mode (`0x0004`) idempotently and honoring `NO_COLOR`, `FORCE_COLOR`, and `$TMUX`.
    /|
    /| : stream_fd: POSIX file descriptor or standard stream index (`0`, `1`, `2`).
    /| : choice: Explicit CLI `--color` override policy.
    /| -> Populated [`TermCaps`] value (deterministic `80x24` `.None` under `corex test --sim`).
    @no_alloc @no_panic @must_use
    pub fn detect(stream_fd: i32 = 1_i32, /, *, choice: ColorChoice = .Auto) -> Self;
}

impl Style {
    pub const PLAIN: Style = Style { .. };

    /| Merges `rhs` over `self` (`self | rhs`, dispatched via `TypeChecker` nominal `.pipe` → `merge`).
    @no_alloc @no_panic @must_use
    pub comptime fn merge(self, rhs: Self, /) -> Self;

    /| Wraps `value` in a zero-allocation [`Styled`] `Display` adapter (`style(value)` dispatches via nominal `call`).
    @no_alloc @no_panic @must_use
    pub fn call[T](self, value: T, /) -> Styled[T] => Styled { value, style: self };

    @no_alloc @no_panic @must_use pub comptime fn bold(self) -> Self;
    @no_alloc @no_panic @must_use pub comptime fn dim(self) -> Self;
    @no_alloc @no_panic @must_use pub comptime fn italic(self) -> Self;
    @no_alloc @no_panic @must_use pub comptime fn underline(self) -> Self;
    @no_alloc @no_panic @must_use pub comptime fn double_underline(self) -> Self;
    @no_alloc @no_panic @must_use pub comptime fn curly(self) -> Self;
    @no_alloc @no_panic @must_use pub comptime fn dotted(self) -> Self;
    @no_alloc @no_panic @must_use pub comptime fn dashed(self) -> Self;
    @no_alloc @no_panic @must_use pub comptime fn blink(self) -> Self;
    @no_alloc @no_panic @must_use pub comptime fn inverse(self) -> Self;
    @no_alloc @no_panic @must_use pub comptime fn hidden(self) -> Self;
    @no_alloc @no_panic @must_use pub comptime fn strike(self) -> Self;
    @no_alloc @no_panic @must_use pub comptime fn overline(self) -> Self;

    @no_alloc @no_panic @must_use pub comptime fn fg_color(self, color: Color, /) -> Self =>
        Self { fg: color, ..self };
    @no_alloc @no_panic @must_use pub comptime fn bg_color(self, color: Color, /) -> Self =>
        Self { bg: color, ..self };
    @no_alloc @no_panic @must_use pub comptime fn ul_rgb(self, red: u8, green: u8, blue: u8, /) -> Self =>
        Self { ul_color: Color.rgb(red, green, blue), ..self };
    @no_alloc @must_use pub comptime fn ul_hex(self, comptime hex_lit: str, /) -> Self =>
        Self { ul_color: Color.hex(hex_lit), ..self };

    /| Swaps foreground and background color roles (`XulbuX` `as_fg` / `as_bg`).
    @no_alloc @no_panic @must_use pub comptime fn as_fg(self) -> Self;
    @no_alloc @no_panic @must_use pub comptime fn as_bg(self) -> Self;

    /| Populates `fg` with optimal black/white text contrast against `self.bg` (`XulbuX` `with_text_fg`).
    @no_alloc @no_panic @must_use
    pub fn with_auto_fg(self, *, method: ContrastMethod = .Apca) -> Self =>
        Self { fg: self.bg.auto_text_color(method: method), ..self };

    /| Populates `bg` with optimal black/white background contrast behind `self.fg` (`with_text_bg`).
    @no_alloc @no_panic @must_use
    pub fn with_auto_bg(self, *, method: ContrastMethod = .Apca) -> Self =>
        Self { bg: self.fg.auto_text_color(method: method), ..self };
}

/| Terse `XulbuX`-compatible static style namespace (`(S.BOLD | S.BR.BLUE)("…")`, `S.hex("#67F")("…")`).
pub mod S {
    use super.{Hyperlink, ResetMask, Style};
    use cx.color.{Ansi16, Color, Rgba};

    pub const RESET: Style = Style { resets: ResetMask { all: true, .. }, .. };
    pub const RESET_INTENSITY: Style = Style { resets: ResetMask { intensity: true, .. }, .. };
    pub const RESET_ITALIC: Style = Style { resets: ResetMask { italic: true, .. }, .. };
    pub const RESET_UNDERLINE: Style = Style { resets: ResetMask { underline: true, .. }, .. };
    pub const RESET_INVERSE: Style = Style { resets: ResetMask { inverse: true, .. }, .. };
    pub const RESET_STRIKE: Style = Style { resets: ResetMask { strike: true, .. }, .. };
    pub const RESET_FG: Style = Style { resets: ResetMask { fg: true, .. }, .. };
    pub const RESET_BG: Style = Style { resets: ResetMask { bg: true, .. }, .. };
    pub const RESET_UL_COLOR: Style = Style { resets: ResetMask { ul_color: true, .. }, .. };

    pub const BOLD: Style = Style.PLAIN.bold();
    pub const DIM: Style = Style.PLAIN.dim();
    pub const ITALIC: Style = Style.PLAIN.italic();
    pub const UNDERLINE: Style = Style.PLAIN.underline();
    pub const DOUBLE_UNDERLINE: Style = Style.PLAIN.double_underline();
    pub const CURLY_UNDERLINE: Style = Style.PLAIN.curly();
    pub const DOTTED_UNDERLINE: Style = Style.PLAIN.dotted();
    pub const DASHED_UNDERLINE: Style = Style.PLAIN.dashed();
    pub const BLINK: Style = Style.PLAIN.blink();
    pub const INVERSE: Style = Style.PLAIN.inverse();
    pub const HIDDEN: Style = Style.PLAIN.hidden();
    pub const STRIKE: Style = Style.PLAIN.strike();
    pub const OVERLINE: Style = Style.PLAIN.overline();

    pub const BLACK: Style = Style.PLAIN.fg_color(Color.ansi16(.Black));
    pub const RED: Style = Style.PLAIN.fg_color(Color.ansi16(.Red));
    pub const GREEN: Style = Style.PLAIN.fg_color(Color.ansi16(.Green));
    pub const YELLOW: Style = Style.PLAIN.fg_color(Color.ansi16(.Yellow));
    pub const BLUE: Style = Style.PLAIN.fg_color(Color.ansi16(.Blue));
    pub const MAGENTA: Style = Style.PLAIN.fg_color(Color.ansi16(.Magenta));
    pub const CYAN: Style = Style.PLAIN.fg_color(Color.ansi16(.Cyan));
    pub const WHITE: Style = Style.PLAIN.fg_color(Color.ansi16(.White));

    pub mod BR {
        use super.{Ansi16, Color, Style};
        pub const BLACK: Style = Style.PLAIN.fg_color(Color.ansi16(.BrightBlack));
        pub const RED: Style = Style.PLAIN.fg_color(Color.ansi16(.BrightRed));
        pub const GREEN: Style = Style.PLAIN.fg_color(Color.ansi16(.BrightGreen));
        pub const YELLOW: Style = Style.PLAIN.fg_color(Color.ansi16(.BrightYellow));
        pub const BLUE: Style = Style.PLAIN.fg_color(Color.ansi16(.BrightBlue));
        pub const MAGENTA: Style = Style.PLAIN.fg_color(Color.ansi16(.BrightMagenta));
        pub const CYAN: Style = Style.PLAIN.fg_color(Color.ansi16(.BrightCyan));
        pub const WHITE: Style = Style.PLAIN.fg_color(Color.ansi16(.BrightWhite));
    }

    pub mod BG {
        use super.{Ansi16, Color, Rgba, Style};
        pub const BLACK: Style = Style.PLAIN.bg_color(Color.ansi16(.Black));
        pub const RED: Style = Style.PLAIN.bg_color(Color.ansi16(.Red));
        pub const GREEN: Style = Style.PLAIN.bg_color(Color.ansi16(.Green));
        pub const YELLOW: Style = Style.PLAIN.bg_color(Color.ansi16(.Yellow));
        pub const BLUE: Style = Style.PLAIN.bg_color(Color.ansi16(.Blue));
        pub const MAGENTA: Style = Style.PLAIN.bg_color(Color.ansi16(.Magenta));
        pub const CYAN: Style = Style.PLAIN.bg_color(Color.ansi16(.Cyan));
        pub const WHITE: Style = Style.PLAIN.bg_color(Color.ansi16(.White));

        pub mod BR {
            use super.{Ansi16, Color, Style};
            pub const BLACK: Style = Style.PLAIN.bg_color(Color.ansi16(.BrightBlack));
            pub const RED: Style = Style.PLAIN.bg_color(Color.ansi16(.BrightRed));
            pub const GREEN: Style = Style.PLAIN.bg_color(Color.ansi16(.BrightGreen));
            pub const YELLOW: Style = Style.PLAIN.bg_color(Color.ansi16(.BrightYellow));
            pub const BLUE: Style = Style.PLAIN.bg_color(Color.ansi16(.BrightBlue));
            pub const MAGENTA: Style = Style.PLAIN.bg_color(Color.ansi16(.BrightMagenta));
            pub const CYAN: Style = Style.PLAIN.bg_color(Color.ansi16(.BrightCyan));
            pub const WHITE: Style = Style.PLAIN.bg_color(Color.ansi16(.BrightWhite));
        }

        @no_alloc @no_panic @must_use
        pub comptime fn rgb(red: u8, green: u8, blue: u8, /) -> Style =>
            Style.PLAIN.bg_color(Color.rgb(red, green, blue));

        @no_alloc @no_panic @must_use
        pub comptime fn rgba(color: Rgba, /) -> Style => Style.PLAIN.bg_color(color.to_color());

        @no_alloc @must_use
        pub comptime fn hex(comptime literal: str, /) -> Style =>
            Style.PLAIN.bg_color(Color.hex(literal));

        @no_alloc @no_panic @must_use
        pub comptime fn color256(code: u8, /) -> Style =>
            Style.PLAIN.bg_color(Color.ansi256(code));
    }

    @no_alloc @no_panic @must_use
    pub comptime fn rgb(red: u8, green: u8, blue: u8, /) -> Style =>
        Style.PLAIN.fg_color(Color.rgb(red, green, blue));

    @no_alloc @no_panic @must_use
    pub comptime fn rgba(color: Rgba, /) -> Style => Style.PLAIN.fg_color(color.to_color());

    @no_alloc @must_use
    pub comptime fn hex(comptime literal: str, /) -> Style =>
        Style.PLAIN.fg_color(Color.hex(literal));

    @no_alloc @no_panic @must_use
    pub comptime fn color256(code: u8, /) -> Style =>
        Style.PLAIN.fg_color(Color.ansi256(code));

    /| Wraps `value` in an `OSC 8` clickable hyperlink (`TermCaps.osc8_hyperlinks`-gated).
    @no_alloc @no_panic @must_use
    pub fn link[T](uri: str, value: T, /, *, style: Style = Style.PLAIN) -> Hyperlink[T] =>
        Hyperlink { uri, value, style };

    /| Folds a static [`Style`] and literal string into a `.rodata` ANSI `str` at compile time.
    @must_use
    pub comptime fn const_str(style: Style, text: str, /) -> str;
}

// --- ANSI-Preserving `UAX #29` + `wcwidth` Text Measurement & Streaming Layout ---

/| Computes visible terminal column width (`wcwidth`), skipping all CSI/OSC/single-char escapes.
@no_alloc @no_panic @must_use
pub fn visible_width(ansi_text: str, /) -> usize;

/| Strips all ANSI escape sequences from `ansi_text` into `out` with zero heap allocations.
@no_alloc
pub fn write_stripped_ansi(out: &mut Writer, ansi_text: str, /) -> unit!IoError;

/| Strips all ANSI escape sequences from `ansi_text` into an arena-backed `str`.
@must_use
pub fn strip_ansi_in(arena: &mut Arena, ansi_text: str, /) -> str;

/| Streams the visible column sub-range `[start_col .. end_col)` of `ansi_text` into `out`,
/| preserving active SGR/OSC prefixes and emitting balanced reset sequences at `end_col`.
@no_alloc
pub fn write_visible_slice(
    out: &mut Writer,
    ansi_text: str,
    start_col: usize,
    end_col: usize,
    /,
) -> unit!IoError;

/| Truncates `ansi_text` to `max_cols` visible columns, appending Unicode `…` (`ellipsis`)
/| before closing active SGR/OSC sequences so trailing styles never bleed.
@no_alloc
pub fn write_truncated(
    out: &mut Writer,
    ansi_text: str,
    max_cols: usize,
    /,
    *,
    ellipsis: str = "…",
) -> unit!IoError;

/| Word-wraps `ansi_text` to `max_cols` visible columns, carrying active SGR state cleanly
/| across line breaks with zero heap allocations.
@no_alloc
pub fn wrap_ansi_streaming(
    out: &mut Writer,
    ansi_text: str,
    max_cols: usize,
    line_prefix: str,
    line_suffix: str,
    /,
) -> unit!IoError;

/| Pads `ansi_text` to `target_cols` visible columns (`pad_left` = right-align, `pad_right` = left-align).
@no_alloc pub fn write_padded_right(out: &mut Writer, ansi_text: str, target_cols: usize, /, *, fill: char = ' ') -> unit!IoError;
@no_alloc pub fn write_padded_left(out: &mut Writer, ansi_text: str, target_cols: usize, /, *, fill: char = ' ') -> unit!IoError;
@no_alloc pub fn write_padded_center(out: &mut Writer, ansi_text: str, target_cols: usize, /, *, fill: char = ' ') -> unit!IoError;

/| Streams `text` colored across `spec` (1D/2D `.Oklab`/`.Oklch` gradient) directly into `out`.
@no_alloc
pub fn write_gradient(
    out: &mut Writer,
    text: str,
    spec: &GradientSpec,
    /,
    *,
    caps: TermCaps,
) -> unit!IoError;

// --- Terminal Control Primitives & `@linear` Restoration Guards (`Term`) ---

pub mod Term {
    use super.{
        AltScreenGuard, CursorShape, HiddenCursorGuard, Osc52Error,
        RawModeGuard, SyncUpdateGuard, TermCaps,
    };
    use cx.io.{IoError, Writer};
    use cx.path.Path;

    pub const MAX_OSC52_RAW_BYTES: usize = 74_994_usize;

    pub const BELL: str = "\x07";
    pub const CLEAR_LINE: str = "\x1b[2K";
    pub const CLEAR_LINE_TO_END: str = "\x1b[0K";
    pub const CLEAR_LINE_TO_START: str = "\x1b[1K";
    pub const CLEAR_SCREEN: str = "\x1b[2J";
    pub const CLEAR_SCROLLBACK: str = "\x1b[3J";
    pub const CUR_HIDE: str = "\x1b[?25l";
    pub const CUR_SHOW: str = "\x1b[?25h";
    pub const CUR_HOME: str = "\x1b[H";
    pub const CUR_SAVE_DEC: str = "\x1b7";
    pub const CUR_RESTORE_DEC: str = "\x1b8";
    pub const ALT_SCREEN_ENTER: str = "\x1b[?1049h";
    pub const ALT_SCREEN_EXIT: str = "\x1b[?1049l";
    pub const SYNC_BEGIN: str = "\x1b[?2026h";
    pub const SYNC_END: str = "\x1b[?2026l";
    pub const BRACKETED_PASTE_ON: str = "\x1b[?2004h";
    pub const BRACKETED_PASTE_OFF: str = "\x1b[?2004l";

    @no_alloc pub fn move_up(out: &mut Writer, rows: u16 = 1_u16, /) -> unit!IoError;
    @no_alloc pub fn move_down(out: &mut Writer, rows: u16 = 1_u16, /) -> unit!IoError;
    @no_alloc pub fn move_right(out: &mut Writer, cols: u16 = 1_u16, /) -> unit!IoError;
    @no_alloc pub fn move_left(out: &mut Writer, cols: u16 = 1_u16, /) -> unit!IoError;
    @no_alloc pub fn move_to(out: &mut Writer, row_1based: u16, col_1based: u16, /) -> unit!IoError;
    @no_alloc pub fn move_to_col(out: &mut Writer, col_1based: u16, /) -> unit!IoError;
    @no_alloc pub fn set_cursor_shape(out: &mut Writer, shape: CursorShape, /) -> unit!IoError;
    @no_alloc pub fn set_title_osc2(out: &mut Writer, title: str, /) -> unit!IoError;
    @no_alloc pub fn notify_cwd_osc7(out: &mut Writer, host: str, abs_path: &Path, /) -> unit!IoError;

    /| Streams base64-encoded `text` via `OSC 52` in 57-byte stack chunks (`0` heap allocations).
    /|
    /| : out: Target terminal [`Writer`].
    /| : text: UTF-8 payload to copy into the system clipboard (`<= 74,994` bytes).
    /| ! PayloadTooLarge: `text.len()` exceeds `74,994` bytes (`100,000` base64 bytes).
    /| ! Io: Underlying write or flush failed.
    @no_alloc
    pub fn copy_clipboard_osc52(out: &mut Writer, text: str, /) -> unit!Osc52Error;

    /| Hides the cursor and returns a `@linear` guard that must be restored via `.restore()`.
    @no_alloc @must_use
    pub fn hide_cursor(out: &mut Writer, /, *, caps: TermCaps) -> HiddenCursorGuard!IoError;

    /| Enters alternate screen (`1049h`) and returns a `@linear` restoration guard.
    @no_alloc @must_use
    pub fn enter_alt_screen(out: &mut Writer, /, *, caps: TermCaps) -> AltScreenGuard!IoError;

    /| Begins a `DECSET 2026` synchronized frame (`2026h`) when `caps.sync_output_2026` is true.
    @no_alloc @must_use
    pub fn begin_sync_update(out: &mut Writer, /, *, caps: TermCaps) -> SyncUpdateGuard!IoError;

    /| Enters unbuffered raw input mode (`termios` / Win32 Console) with `@linear` restoration.
    @no_alloc @must_use
    pub fn enter_raw_mode(stdin_fd: i32 = 0_i32, /, *, caps: TermCaps) -> RawModeGuard!IoError;
}

impl HiddenCursorGuard {
    @no_alloc pub fn restore(own self) -> unit!IoError;
    @no_alloc @no_panic pub fn discard_on_err(own self);
}

impl AltScreenGuard {
    @no_alloc pub fn restore(own self) -> unit!IoError;
    @no_alloc @no_panic pub fn discard_on_err(own self);
}

impl SyncUpdateGuard {
    @no_alloc pub fn end_frame(own self) -> unit!IoError;
    @no_alloc @no_panic pub fn discard_on_err(own self);
}

impl RawModeGuard {
    @no_alloc pub fn restore(own self) -> unit!IoError;
    @no_alloc @no_panic pub fn discard_on_err(own self);
}
```

---

### 2.3 stdlib/cx/cli.cx (v2): Console Widgets, Tear-Free Progress, Raw Keys, and Declarative CLI v2

```cx
/# Declarative CLI v2, Console Widgets, Tear-Free Live Progress, and Interactive Prompts (`STD-08`)
/#
/# Elevates `STD-04` `cx.cli` with `XulbuX`-grade filled half-block `banner`s, `{hr}` `box`es,
/# badge/compact `log`gers, `DECSET 2026` stdout-intercepting `ProgressBarGuard` and `ThrobberGuard`
/# `@linear` types, cross-OS `read_key` prompts, and `@cli_command` v2 (`comptime`-highlighted
/# `{cmd}` examples, counted `-vvv`, optional-value `NUM?` flags, and `-ng` short aliases).

use cx.ansi.{ColorChoice, S, Style, TermCaps};
use cx.color.Color;
use cx.io.{IoError, Writer};
use cx.str.String;
use cx.time.Duration;

// ---------------------------------------- TYPES ----------------------------------------

/| Horizontal alignment inside `banner`, `box`, and `TableRenderer` cells.
@derive(Copy, Equatable, Debug)
pub enum Align: u8 {
    Left = 0,
    Center = 1,
    Right = 2,
}

/| Outer width policy for `banner` and `box` widgets.
@derive(Copy, Equatable, Debug)
pub enum BoxWidth: u8 {
    Shrink = 0,
    Full = 1,
    Fixed = 2,
}

/| Canonical 11-glyph monochrome Unicode border presets (`AGENTS.md` §5 compliant).
@derive(Copy, Equatable, Debug)
pub enum BorderKind: u8 {
    None = 0,
    Rounded = 1,
    Standard = 2,
    Strong = 3,
    Double = 4,
}

/| Streaming configuration for [`write_banner`] (`▄`/`▀` half-block caps + `█` side guards).
@derive(Copy, Debug)
pub struct BannerOptions {
    pub bg: Color = Color.DEFAULT,
    pub fg_override: Color = Color.DEFAULT,
    pub inline_subtitle: bool = false,
    pub width_mode: BoxWidth = .Full,
    pub fixed_width: u16 = 80_u16,
    pub align: Align = .Left,
    pub indent: u16 = 0_u16,
}

/| Streaming configuration for [`write_box`] (bordered, background-filled, or plain).
@derive(Copy, Debug)
pub struct BoxOptions {
    pub border: BorderKind = .Rounded,
    pub border_style: Style = Style.PLAIN,
    pub bg: Color = Color.DEFAULT,
    pub content_style: Style = Style.PLAIN,
    pub width_mode: BoxWidth = .Shrink,
    pub fixed_width: u16 = 80_u16,
    pub align: Align = .Left,
    pub indent: u16 = 0_u16,
}

/| Preset severity levels for [`write_log`] (`badge` vs. `compact` monochrome icon modes).
@derive(Copy, Equatable, Debug)
pub enum LogLevel: u8 {
    /| `DEBUG` badge / `›` compact icon (`S.BR.BLACK`).
    Debug = 0,
    /| `INFO` badge / `•` compact icon (`S.BR.BLUE`).
    Info = 1,
    /| `OKAY` badge / `✓` compact icon (`S.BR.GREEN`).
    Success = 2,
    /| `WARN` badge / `⚠\u{FE0E}` compact icon (`S.BR.YELLOW`).
    Warn = 3,
    /| `ERROR` badge / `✗` compact icon (`S.BR.RED`).
    Error = 4,
}

/| Configuration for smooth sub-cell Unicode [`ProgressBarGuard`] displays.
@derive(Copy, Debug)
pub struct ProgressOptions {
    pub min_bar_width: u16 = 10_u16,
    pub max_bar_width: u16 = 25_u16,
    pub min_interval_ns: u64 = 25_000_000_u64,
    pub bar_style: Style = S.BR.MAGENTA | S.BG.BLACK,
    pub show_eta: bool = true,
}

/| `@linear` active progress bar intercepting concurrent `cx.io` stdout/stderr writes cleanly.
@linear
pub struct ProgressBarGuard {
    total: u64,
    current: u64,
    started_ns: u64,
    last_draw_ns: u64,
    ewma_rate_per_sec: f64,
    opts: ProgressOptions,
    caps: TermCaps,
    hook_slot_id: u32,
}

/| `@linear` indeterminate Braille spinner (`FRAMES_STANDARD` / `FRAMES_WINDMILL`) with stdout intercept.
@linear
pub struct ThrobberGuard {
    frames: &[str],
    frame_idx: u32,
    interval_ns: u64,
    last_draw_ns: u64,
    spinner_style: Style,
    caps: TermCaps,
    hook_slot_id: u32,
}

/| Modifier key bitmask reported inside [`KeyEvent`].
@derive(Copy, Equatable, Hash, Debug)
pub bit_field KeyMods: u8 {
    pub shift: bool | 1,
    pub alt: bool | 1,
    pub ctrl: bool | 1,
    pub super_key: bool | 1,
    pub _reserved: u8 | 4,
}

/| Normalized cross-OS logical key code decoded by [`read_key`].
@derive(Copy, Equatable, Debug)
pub enum KeyCode {
    Char(char),
    Enter,
    Escape,
    Backspace,
    Tab,
    BackTab,
    Delete,
    Insert,
    Home,
    End,
    PageUp,
    PageDown,
    Up,
    Down,
    Left,
    Right,
    F(u8),
    Eof,
}

/| Decoded single keystroke event returned by [`read_key`].
@derive(Copy, Equatable, Debug)
pub struct KeyEvent {
    pub code: KeyCode,
    pub mods: KeyMods = KeyMods { shift: false, alt: false, ctrl: false, super_key: false, _reserved: 0_u8 },
}

/| Error returned by interactive terminal prompts (`confirm`, `select`, `prompt_input`, `password`).
@derive(From, Equatable, Debug)
pub enum PromptError {
    /| User pressed `Ctrl+C` or `Escape` to abort interactive input.
    Canceled,
    /| Standard input reached `EOF` without a fallback default value.
    NonInteractiveEof,
    /| Underlying console/TTY I/O error.
    @from Io(IoError),
}

/| Validation and masking options for [`prompt_input`] and [`prompt_parsed`].
pub struct InputOptions[T] {
    pub placeholder: str = "",
    pub mask_char: char? = .None,
    pub min_len: usize = 0_usize,
    pub max_len: usize = usize.MAX,
    pub allowed_chars: str = "",
    pub allow_paste: bool = true,
    pub default_val: T? = .None,
}

// --- Declarative `@cli_command` v2 Attribute Schemas (`STD-04` + `XulbuX` Elevation) ---

@attribute_schema(targets: .Struct | .Enum)
pub struct CliCommandAttr {
    pub name: str,
    pub version: str = "0.0.1",
    pub about: str = "",
    pub subtitle: str = "",
    pub banner: bool = false,
    pub notice: str = "",
    pub controls: &[(str, str)] = &[],
    pub examples: &[(str, str)] = &[],
    pub epilog: str = "",
    pub intermixed: bool = true,
    pub override_builtin_help: bool = false,
}

@attribute_schema(targets: .EnumVariant)
pub struct CliSubcommandAttr {
    pub name: str,
    pub alias: str? = .None,
    pub about: str = "",
}

@attribute_schema(targets: .StructField)
pub struct ArgAttr {
    pub short: char? = .None,
    pub short_alias: str = "",
    pub long: str = "",
    pub value_name: str = "VAL",
    pub default_missing: str? = .None,
    pub choices: &[str] = &[],
    pub help: str = "",
    pub env: str? = .None,
    pub positional: bool = false,
}

@attribute_schema(targets: .StructField)
pub struct FlagAttr {
    pub short: char? = .None,
    pub short_alias: str = "",
    pub long: str,
    pub help: str = "",
    pub negatable: bool = false,
}

// --------------------------------------- CONSTS ----------------------------------------

pub const FRAMES_STANDARD: [str; 10] = ["⠋", "⠙", "⠹", "⠸", "⠼", "⠴", "⠦", "⠧", "⠇", "⠏"];
pub const FRAMES_WINDMILL: [str; 16] = [
    "⠓⠆", "⠳⠄", "⠹⠄", "⠽ ", "⠼⠁", "⠞⠁", "⠖⠃", "⠓⠃",
    "⠓⠆", "⠙⠆", "⠹⠄", "⠸⠅", "⠼⠁", "⠴⠃", "⠖⠃", "⠖⠆",
];
pub const BAR_CHARS_SMOOTH: [str; 9] = ["█", "▉", "▊", "▋", "▌", "▍", "▎", "▏", " "];

// ------------------------------------- PUBLIC API --------------------------------------

/| Streams a `XulbuX`-style filled half-block (`▄`/`▀`) banner with `█` side guards and `{hr}` rules.
@no_alloc
pub fn write_banner(
    out: &mut Writer,
    title: FmtArgs,
    subtitle: FmtArgs = "",
    /,
    *,
    opts: BannerOptions = BannerOptions { .. },
    caps: TermCaps,
) -> unit!IoError;

/| Streams a bordered (`╭─╮`), background-filled, or plain box supporting `{hr}` divider lines.
@no_alloc
pub fn write_box(
    out: &mut Writer,
    lines: &[str],
    /,
    *,
    opts: BoxOptions = BoxOptions { .. },
    caps: TermCaps,
) -> unit!IoError;

/| Streams a badge (` WARN `) or compact (`⚠`) log entry wrapped cleanly to terminal tab stops.
@no_alloc
pub fn write_log(
    out: &mut Writer,
    level: LogLevel,
    message: FmtArgs,
    /,
    *,
    compact: bool = false,
    indent: u16 = 0_u16,
    caps: TermCaps,
) -> unit!IoError;

impl ProgressBarGuard {
    @no_alloc @must_use
    pub fn start(
        total: u64,
        label: str = "",
        /,
        *,
        opts: ProgressOptions = ProgressOptions { .. },
        caps: TermCaps,
    ) -> Self!IoError;

    @no_alloc pub fn update(&mut self, current: u64, /, *, label: str = "") -> unit!IoError;
    @no_alloc pub fn inc(&mut self, delta: u64 = 1_u64, /, *, label: str = "") -> unit!IoError =>
        self.update(self.current +| delta, label: label);
    @no_alloc pub fn finish_and_clear(own self) -> unit!IoError;
    @no_alloc pub fn finish_with_summary(own self, summary: FmtArgs, /, *, ok: bool = true) -> unit!IoError;
    @no_alloc @no_panic pub fn discard_on_err(own self);
}

impl ThrobberGuard {
    @no_alloc @must_use
    pub fn start(
        label: str,
        /,
        *,
        frames: &[str] = &FRAMES_STANDARD,
        interval: Duration = Duration.from_millis(80_u64),
        style: Style = S.BR.MAGENTA,
        caps: TermCaps,
    ) -> Self!IoError;

    @no_alloc pub fn tick(&mut self, *, label: str = "") -> unit!IoError;
    @no_alloc pub fn finish_and_clear(own self) -> unit!IoError;
    @no_alloc pub fn finish_with_summary(own self, summary: FmtArgs, /, *, ok: bool = true) -> unit!IoError;
    @no_alloc @no_panic pub fn discard_on_err(own self);
}

/| Reads a single decoded [`KeyEvent`] from the active console/TTY without `ncurses` or `libc`.
@no_alloc
pub fn read_key(*, auto_raw_mode: bool = true, caps: TermCaps) -> KeyEvent!IoError;

@no_alloc
pub fn confirm(prompt: FmtArgs, /, *, default_yes: bool = true, caps: TermCaps) -> bool!PromptError;

@no_alloc
pub fn select(prompt: FmtArgs, items: &[str], /, *, default_idx: usize = 0_usize, caps: TermCaps) -> usize!PromptError;

pub fn prompt_input(
    prompt: FmtArgs,
    /,
    *,
    opts: InputOptions[str] = InputOptions[str] { .. },
    validator: (|str| -> str?)? = .None,
    caps: TermCaps,
) -> String!PromptError;

pub fn prompt_parsed[T: FromCliStr](
    prompt: FmtArgs,
    /,
    *,
    opts: InputOptions[T] = InputOptions[T] { .. },
    validator: (|str| -> str?)? = .None,
    caps: TermCaps,
) -> T!PromptError;

pub fn password(
    prompt: FmtArgs = "Password: ",
    /,
    *,
    min_len: usize = 1_usize,
    mask_char: char = '•',
    caps: TermCaps,
) -> String!PromptError;
```

---

### 2.4 stdlib/cx/time.cx (Civil Calendar & RFC 3339 / RFC 9557 Extension, Resolving SW-005)

```cx
/# Monotonic Clocks, Euclidean-Affine Civil Calendar, Local `UtcOffset`, and RFC 3339/9557 (`STD-08`)
/#
/# Extends `STD-02` `cx.time` (`Duration`, `Instant`, `SystemTime`) with zero-allocation `Copy`
/# civil calendar types (`Date`, `Time`, `UtcOffset`, `DateTime`, `Weekday`) powered by Neri &
/# Schneider's (2023) Euclidean Affine Functions, cross-OS `TZif` / Win32 local-offset lookup,
/# and a unified RFC 3339 / RFC 9557 (`IXDTF`) / ISO-8601 / TOML v1.1.0 parser and `FmtSpec` codec.

// ---------------------------------------- TYPES ----------------------------------------

/| ISO-8601 day of the week (`Monday = 1` .. `Sunday = 7`).
@derive(Copy, Equatable, Comparable, Hash, Debug)
pub enum Weekday: u8 {
    Monday = 1,
    Tuesday = 2,
    Wednesday = 3,
    Thursday = 4,
    Friday = 5,
    Saturday = 6,
    Sunday = 7,
}

/| Exact 4-byte (`@repr(C)`) proleptic Gregorian calendar date (`-32_767..=32_767`).
@repr(C, align: 2) @derive(Copy, Equatable, Comparable, Hash, Debug)
pub struct Date {
    pub year: i16,
    pub month: u8,
    pub day: u8,
}

/| Exact 8-byte (`@repr(C)`) wall-clock time within a day with nanosecond resolution.
@repr(C, align: 4, zero_pad: true) @derive(Copy, Equatable, Comparable, Hash, Debug)
pub struct Time {
    pub hour: u8,
    pub minute: u8,
    pub second: u8,
    _pad: u8 = 0_u8,
    pub nanosecond: u32 = 0_u32,
}

/| Exact 4-byte signed offset east of Coordinated Universal Time (`local - UTC` in seconds).
@repr(C, align: 4) @derive(Copy, Equatable, Comparable, Hash, Debug)
pub struct UtcOffset {
    seconds: i32,
}

/| Exact 16-byte (`@repr(C)`) GPR-pair civil timestamp pairing [`Date`], [`UtcOffset`], and [`Time`].
@repr(C, align: 4) @derive(Copy, Equatable, Hash, Debug)
pub struct DateTime {
    pub date: Date,
    pub offset: UtcOffset,
    pub time: Time,
}

/| Dialect rules for timestamp parsing (`Rfc9557`, `Rfc9557Strict`, `TomlV1_1`, `TomlV1_0`).
@derive(Copy, Equatable, Debug)
pub enum DateTimeFormat: u8 {
    Rfc9557 = 0,
    Rfc9557Strict = 1,
    TomlV1_1 = 2,
    TomlV1_0 = 3,
}

/| Error returned when constructing or parsing a civil date, time, offset, or RFC 3339/9557 string.
@derive(Copy, Equatable, Debug)
pub enum TimeParseError: u8 {
    UnexpectedEof = 1,
    InvalidSyntax = 2,
    MonthOutOfRange = 3,
    DayOutOfRange = 4,
    TimeOutOfRange = 5,
    OffsetOutOfRange = 6,
    InvalidIxdtfSuffix = 7,
    CriticalExtensionRejected = 8,
    YearOverflow = 9,
}

// ------------------------------------- PUBLIC API --------------------------------------

/| Determines whether `year` is a proleptic Gregorian leap year using the unrolled 32-bit
/| Drepper–Neri–Schneider multiplicative check (`3.6x` faster than `% 4 / % 100 / % 400`).
@no_alloc @no_panic @must_use
pub comptime fn is_leap_year(year: i32, /) -> bool {
    let prod = ((year as u32) *% 3_264_175_145_u32) +% 85_899_345_u32;
    let mask = if prod < 171_798_691_u32 => 15_i32 else 3_i32;
    (year & mask) == 0_i32
}

/| Returns the exact number of days (`28..=31`) in `month` (`1..=12`) of `year`.
@no_alloc @no_panic @must_use
pub comptime fn days_in_month(year: i32, month: u8, /) -> u8 =>
    if month == 2_u8 => (if is_leap_year(year) => 29_u8 else 28_u8)
    else (30_u8 | (month ^ (month >> 3)));

impl Weekday {
    @no_alloc @no_panic @must_use
    pub fn days_from_sunday(self) -> u8 => if self == .Sunday => 0_u8 else (self as u8);

    @no_alloc @no_panic @must_use
    pub fn short_name(self) -> str;
}

impl Date {
    pub const UNIX_EPOCH: Date = Date { year: 1970_i16, month: 1_u8, day: 1_u8 };

    /| Validates `(year, month, day)` against proleptic Gregorian calendar bounds.
    /|
    /| : year: Proleptic Gregorian year (`-32_767..=32_767`).
    /| : month: Month number (`1..=12`).
    /| : day: Day of month (`1..=days_in_month(year, month)`).
    /| -> Validated 4-byte [`Date`].
    /| ! MonthOutOfRange: `month` was `0` or `> 12`.
    /| ! DayOutOfRange: `day` was `0` or exceeded `days_in_month(year, month)`.
    /| ! YearOverflow: `year` fell outside `-32_767..=32_767`.
    @no_alloc @no_panic @must_use
    pub comptime fn new(year: i32, month: u8, day: u8, /) -> Self!TimeParseError;

    /| Converts signed days since `1970-01-01` into [`Date`] via Neri–Schneider (2023) EAF.
    @no_alloc @no_panic @must_use
    pub comptime fn from_epoch_days(epoch_days: i32, /) -> Self!TimeParseError;

    /| Converts [`Date`] to signed days since `1970-01-01` via Neri–Schneider (2023) EAF.
    @no_alloc @no_panic @must_use
    pub comptime fn to_epoch_days(self) -> i32;

    @no_alloc @no_panic @must_use pub comptime fn weekday(self) -> Weekday;
    @no_alloc @no_panic @must_use pub comptime fn ordinal_day(self) -> u16;
    @no_alloc @no_panic @must_use pub fn parse_iso(input: str, /) -> Self!TimeParseError;
}

impl Time {
    pub const MIDNIGHT: Time = Time { hour: 0_u8, minute: 0_u8, second: 0_u8, _pad: 0_u8, nanosecond: 0_u32 };

    @no_alloc @no_panic @must_use
    pub comptime fn new(hour: u8, minute: u8, second: u8, nanosecond: u32 = 0_u32, /) -> Self!TimeParseError;

    @no_alloc @no_panic @must_use
    pub fn parse_iso(input: str, /, *, allow_missing_seconds: bool = false) -> Self!TimeParseError;
}

impl UtcOffset {
    pub const UTC: UtcOffset = UtcOffset { seconds: 0_i32 };

    @no_alloc @no_panic @must_use
    pub comptime fn from_seconds(seconds: i32, /) -> Self!TimeParseError;

    @no_alloc @no_panic @must_use
    pub comptime fn from_hms(sign: i8, hours: u8, minutes: u8, seconds: u8 = 0_u8, /) -> Self!TimeParseError;

    @no_alloc @no_panic @must_use
    pub fn total_seconds(self) -> i32 => self.seconds;

    /| Queries the host OS local UTC offset (`TZ` / RFC 8536 `TZif` v2/v3 on POSIX;
    /| `GetTimeZoneInformationForYear` on Windows), returning `UtcOffset.UTC` deterministically
    /| whenever running inside `corex test --sim` (`Context` simulation mode).
    @no_alloc @no_panic @must_use
    pub fn local_at_unix_secs(unix_secs: i64, /) -> Self;
}

impl DateTime {
    @no_alloc @no_panic @must_use
    pub fn from_unix_timestamp(unix_secs: i64, nanosecond: u32 = 0_u32, /) -> Self!TimeParseError;

    @no_alloc @no_panic @must_use pub fn now_utc() -> Self;
    @no_alloc @no_panic @must_use pub fn now_local() -> Self;

    @no_alloc @no_panic @must_use
    pub fn with_offset(self, target_offset: UtcOffset, /) -> Self!TimeParseError;

    @no_alloc @no_panic @must_use
    pub fn to_unix_timestamp(self) -> (i64, u32);

    /| Parses RFC 3339, RFC 9557 (`IXDTF`), and TOML v1.1.0 offset timestamps (`@no_alloc @no_panic`).
    @no_alloc @no_panic @must_use
    pub fn parse_rfc3339(input: str, /, *, format: DateTimeFormat = .Rfc9557) -> Self!TimeParseError;

    /| Formats `self` as RFC 3339 into a fixed stack buffer (`<= 35 B`, `0` heap allocations).
    @no_alloc @no_panic
    pub fn format_rfc3339_into(self, buf: &mut [u8; 40], /, *, frac_digits: u8? = .None) -> str;
}
```

---

## 3. Deliverable 3: Concrete Reference Implementations

### 3.1 Oklab/Oklch Interpolation, Perceptual Adjustments, Dual APCA + WCAG 2.1 Auto-Contrast, and Zero-LUT xterm-256 Quantization (stdlib/cx/color.cx)

```cx
/# Reference Implementation: Oklab/Oklch, Adjustments, APCA 0.0.98G-4g, and Redmean Quantization

use cx.color.{
    Ansi16, ColorSpace, ContrastMethod, HexColorError, Oklab, Oklch, Rgba,
};
use cx.math;

// --------------------------------------- CONSTS ----------------------------------------

const SRGB_TO_LINEAR_LUT: [f32; 256] = comptime build_srgb_linear_lut();

const ANSI16_RGB_PALETTE: [(u8, u8, u8); 16] = [
    (0_u8, 0_u8, 0_u8),       (205_u8, 49_u8, 49_u8),   (13_u8, 188_u8, 121_u8),  (229_u8, 229_u8, 16_u8),
    (36_u8, 114_u8, 200_u8),  (188_u8, 63_u8, 188_u8),  (17_u8, 168_u8, 205_u8),  (229_u8, 229_u8, 229_u8),
    (102_u8, 102_u8, 102_u8), (241_u8, 76_u8, 76_u8),   (35_u8, 209_u8, 139_u8),  (245_u8, 245_u8, 67_u8),
    (59_u8, 142_u8, 234_u8),  (214_u8, 112_u8, 214_u8), (41_u8, 184_u8, 219_u8),  (255_u8, 255_u8, 255_u8),
];

const XTERM_CUBE_STEPS: [u8; 6] = [0_u8, 95_u8, 135_u8, 175_u8, 215_u8, 255_u8];

// -------------------------------------- INTERNALS --------------------------------------

comptime fn build_srgb_linear_lut() -> [f32; 256] {
    var table = [0.0_f32; 256];
    var idx: usize = 0_usize;
    while idx < 256_usize {
        let norm = (idx as f64) / 255.0_f64;
        table[idx] = (if norm <= 0.04045_f64 => norm / 12.92_f64
            else math.powf((norm + 0.055_f64) / 1.055_f64, 2.4_f64)) as f32;
        idx += 1_usize;
    }
    table
}

@no_alloc @no_panic
fn linear_to_srgb_u8(linear_val: f32, /) -> u8 {
    let clamped = math.clamp(linear_val, 0.0_f32, 1.0_f32);
    let encoded = if clamped <= 0.0031308_f32 => clamped * 12.92_f32
        else 1.055_f32 * math.powf(clamped, 1.0_f32 / 2.4_f32) - 0.055_f32;
    math.clamp(encoded * 255.0_f32 + 0.5_f32, 0.0_f32, 255.0_f32) as u8
}

@no_alloc @no_panic
comptime fn decode_hex_nibble(byte: u8, /) -> u8? =>
    if byte >= b'0' and byte <= b'9' => .Some(byte - b'0')
    else if byte >= b'a' and byte <= b'f' => .Some(byte - b'a' + 10_u8)
    else if byte >= b'A' and byte <= b'F' => .Some(byte - b'A' + 10_u8)
    else .None;

@no_alloc @no_panic
fn cube_step_index(channel: u8, /) -> usize =>
    if channel < 48_u8 => 0_usize
    else if channel < 115_u8 => 1_usize
    else if channel < 155_u8 => 2_usize
    else if channel < 195_u8 => 3_usize
    else if channel < 235_u8 => 4_usize
    else 5_usize;

/| O(1) integer perceptual Redmean squared distance (`0` floats, `0 B` `.rodata`).
@no_alloc @no_panic
fn redmean_dist_sq(r1: u8, g1: u8, b1: u8, r2: u8, g2: u8, b2: u8, /) -> u32 {
    let r_mean = ((r1 as i32) + (r2 as i32)) >> 1;
    let dr = (r1 as i32) - (r2 as i32);
    let dg = (g1 as i32) - (g2 as i32);
    let db = (b1 as i32) - (b2 as i32);
    ((((512_i32 + r_mean) * dr * dr) >> 8) + 4_i32 * dg * dg + (((767_i32 - r_mean) * db * db) >> 8)) as u32
}

// ------------------------------------- PUBLIC API --------------------------------------

impl Rgba {
    @no_alloc @no_panic @must_use
    pub comptime fn parse_hex(raw: str, /) -> Self!HexColorError {
        let trimmed = if raw.strip_prefix("#") is .Some(rest) => rest
            else if raw.strip_prefix("0x") is .Some(rest) => rest
            else if raw.strip_prefix("0X") is .Some(rest) => rest
            else raw;
        let bytes = trimmed.as_bytes();
        match bytes.len() {
            3_usize | 4_usize => {
                let r_nib = decode_hex_nibble(bytes[0]) orelse return .Err(.InvalidHexDigit);
                let g_nib = decode_hex_nibble(bytes[1]) orelse return .Err(.InvalidHexDigit);
                let b_nib = decode_hex_nibble(bytes[2]) orelse return .Err(.InvalidHexDigit);
                let a_byte = if bytes.len() == 4_usize {
                    let a_nib = decode_hex_nibble(bytes[3]) orelse return .Err(.InvalidHexDigit);
                    (a_nib << 4) | a_nib
                } else {
                    255_u8
                };
                .Ok(Self {
                    red: (r_nib << 4) | r_nib,
                    green: (g_nib << 4) | g_nib,
                    blue: (b_nib << 4) | b_nib,
                    alpha: a_byte,
                })
            }
            6_usize | 8_usize => {
                let r_hi = decode_hex_nibble(bytes[0]) orelse return .Err(.InvalidHexDigit);
                let r_lo = decode_hex_nibble(bytes[1]) orelse return .Err(.InvalidHexDigit);
                let g_hi = decode_hex_nibble(bytes[2]) orelse return .Err(.InvalidHexDigit);
                let g_lo = decode_hex_nibble(bytes[3]) orelse return .Err(.InvalidHexDigit);
                let b_hi = decode_hex_nibble(bytes[4]) orelse return .Err(.InvalidHexDigit);
                let b_lo = decode_hex_nibble(bytes[5]) orelse return .Err(.InvalidHexDigit);
                let a_byte = if bytes.len() == 8_usize {
                    let a_hi = decode_hex_nibble(bytes[6]) orelse return .Err(.InvalidHexDigit);
                    let a_lo = decode_hex_nibble(bytes[7]) orelse return .Err(.InvalidHexDigit);
                    (a_hi << 4) | a_lo
                } else {
                    255_u8
                };
                .Ok(Self {
                    red: (r_hi << 4) | r_lo,
                    green: (g_hi << 4) | g_lo,
                    blue: (b_hi << 4) | b_lo,
                    alpha: a_byte,
                })
            }
            _ => .Err(.InvalidLength),
        }
    }

    @no_alloc @must_use
    pub comptime fn hex(comptime literal: str, /) -> Self =>
        Self.parse_hex(literal) catch |err| match err {
            .InvalidLength => @compile_error("hex color literal must have 3, 4, 6, or 8 hex digits"),
            .InvalidHexDigit => @compile_error("hex color literal contains non-hexadecimal character"),
        };

    @no_alloc @no_panic @must_use
    pub fn to_oklab(self) -> Oklab {
        let lin_r = SRGB_TO_LINEAR_LUT[self.red as usize];
        let lin_g = SRGB_TO_LINEAR_LUT[self.green as usize];
        let lin_b = SRGB_TO_LINEAR_LUT[self.blue as usize];

        let lms_l = 0.4122214708_f32 * lin_r + 0.5363325363_f32 * lin_g + 0.0514459929_f32 * lin_b;
        let lms_m = 0.2119034982_f32 * lin_r + 0.6806995451_f32 * lin_g + 0.1073969566_f32 * lin_b;
        let lms_s = 0.0883024619_f32 * lin_r + 0.2817188376_f32 * lin_g + 0.6299787005_f32 * lin_b;

        let l_root = math.cbrt(lms_l);
        let m_root = math.cbrt(lms_m);
        let s_root = math.cbrt(lms_s);

        Oklab {
            lightness: 0.2104542553_f32 * l_root + 0.7936177850_f32 * m_root - 0.0040720468_f32 * s_root,
            a: 1.9779984951_f32 * l_root - 2.4285922050_f32 * m_root + 0.4505937099_f32 * s_root,
            b: 0.0259040371_f32 * l_root + 0.7827717662_f32 * m_root - 0.8086757660_f32 * s_root,
            alpha: (self.alpha as f32) / 255.0_f32,
        }
    }

    @no_alloc @no_panic @must_use
    pub fn to_oklch(self) -> Oklch => self.to_oklab().to_oklch();

    @no_alloc @no_panic @must_use
    pub fn lighten(self, amount: f32, /) -> Self {
        let amt = math.clamp(amount, 0.0_f32, 1.0_f32);
        var lch = self.to_oklch();
        lch.lightness = math.clamp(lch.lightness + (1.0_f32 - lch.lightness) * amt, 0.0_f32, 1.0_f32);
        lch.to_rgba()
    }

    @no_alloc @no_panic @must_use
    pub fn darken(self, amount: f32, /) -> Self {
        let amt = math.clamp(amount, 0.0_f32, 1.0_f32);
        var lch = self.to_oklch();
        lch.lightness = math.clamp(lch.lightness * (1.0_f32 - amt), 0.0_f32, 1.0_f32);
        lch.to_rgba()
    }

    @no_alloc @no_panic @must_use
    pub fn saturate(self, amount: f32, /) -> Self {
        let amt = math.clamp(amount, 0.0_f32, 1.0_f32);
        var lch = self.to_oklch();
        lch.chroma = math.clamp(lch.chroma + (0.37_f32 - lch.chroma) * amt, 0.0_f32, 0.40_f32);
        lch.to_rgba()
    }

    @no_alloc @no_panic @must_use
    pub fn desaturate(self, amount: f32, /) -> Self {
        let amt = math.clamp(amount, 0.0_f32, 1.0_f32);
        var lch = self.to_oklch();
        lch.chroma = math.max(0.0_f32, lch.chroma * (1.0_f32 - amt));
        lch.to_rgba()
    }

    @no_alloc @no_panic @must_use
    pub fn rotate_hue(self, degrees: f32, /) -> Self {
        var lch = self.to_oklch();
        let raw_h = (lch.hue + degrees) % 360.0_f32;
        lch.hue = if raw_h < 0.0_f32 => raw_h + 360.0_f32 else raw_h;
        lch.to_rgba()
    }

    @no_alloc @no_panic @must_use
    pub fn invert(self, *, invert_alpha: bool = false) -> Self => Self {
        red: 255_u8 - self.red,
        green: 255_u8 - self.green,
        blue: 255_u8 - self.blue,
        alpha: if invert_alpha => 255_u8 - self.alpha else self.alpha,
    };

    @no_alloc @no_panic @must_use
    pub fn to_grayscale(self) -> Self {
        let lab = self.to_oklab();
        Oklab { lightness: lab.lightness, a: 0.0_f32, b: 0.0_f32, alpha: lab.alpha }.to_rgba()
    }

    @no_alloc @no_panic @must_use
    pub fn blend(self, other: Self, /, ratio: f32 = 0.5_f32, *, space: ColorSpace = .Oklab) -> Self {
        let clamped_ratio = math.clamp(ratio, 0.0_f32, 1.0_f32);
        let inv = 1.0_f32 - clamped_ratio;
        let out_alpha = math.clamp(
            (self.alpha as f32) * inv + (other.alpha as f32) * clamped_ratio + 0.5_f32,
            0.0_f32,
            255.0_f32,
        ) as u8;

        match space {
            .Oklab => self.to_oklab().lerp(other.to_oklab(), clamped_ratio).to_rgba().with_alpha(out_alpha),
            .Oklch | .OklchLong => {
                let c1 = self.to_oklch();
                let c2 = other.to_oklch();
                let h1 = if c1.chroma < 1.0e-5_f32 => c2.hue else c1.hue;
                let h2 = if c2.chroma < 1.0e-5_f32 => h1 else c2.hue;
                var dh = h2 - h1;
                if space == .Oklch {
                    if dh > 180.0_f32 { dh -= 360.0_f32; } else if dh < -180.0_f32 { dh += 360.0_f32; }
                } else {
                    if dh > 0.0_f32 and dh < 180.0_f32 { dh -= 360.0_f32; }
                    else if dh > -180.0_f32 and dh <= 0.0_f32 { dh += 360.0_f32; }
                }
                let h_rad = math.degrees_to_radians(h1 + dh * clamped_ratio);
                let chroma = c1.chroma * inv + c2.chroma * clamped_ratio;
                Oklab {
                    lightness: c1.lightness * inv + c2.lightness * clamped_ratio,
                    a: chroma * math.cos(h_rad),
                    b: chroma * math.sin(h_rad),
                    alpha: (out_alpha as f32) / 255.0_f32,
                }.to_rgba()
            }
            .LinearRgb => Self {
                red: linear_to_srgb_u8(SRGB_TO_LINEAR_LUT[self.red as usize] * inv + SRGB_TO_LINEAR_LUT[other.red as usize] * clamped_ratio),
                green: linear_to_srgb_u8(SRGB_TO_LINEAR_LUT[self.green as usize] * inv + SRGB_TO_LINEAR_LUT[other.green as usize] * clamped_ratio),
                blue: linear_to_srgb_u8(SRGB_TO_LINEAR_LUT[self.blue as usize] * inv + SRGB_TO_LINEAR_LUT[other.blue as usize] * clamped_ratio),
                alpha: out_alpha,
            },
            .Srgb | _ => Self {
                red: ((self.red as f32) * inv + (other.red as f32) * clamped_ratio + 0.5_f32) as u8,
                green: ((self.green as f32) * inv + (other.green as f32) * clamped_ratio + 0.5_f32) as u8,
                blue: ((self.blue as f32) * inv + (other.blue as f32) * clamped_ratio + 0.5_f32) as u8,
                alpha: out_alpha,
            },
        }
    }

    @no_alloc @no_panic @must_use
    pub fn wcag21_luminance(self) -> f32 =>
        0.2126_f32 * SRGB_TO_LINEAR_LUT[self.red as usize]
            + 0.7152_f32 * SRGB_TO_LINEAR_LUT[self.green as usize]
            + 0.0722_f32 * SRGB_TO_LINEAR_LUT[self.blue as usize];

    @no_alloc @no_panic @must_use
    pub fn wcag21_contrast(self, background: Self, /) -> f32 {
        let l1 = self.wcag21_luminance();
        let l2 = background.wcag21_luminance();
        let (lighter, darker) = if l1 >= l2 => (l1, l2) else (l2, l1);
        (lighter + 0.05_f32) / (darker + 0.05_f32)
    }

    /| Exact APCA `0.0.98G-4g` (`apca-w3`) signed contrast `Lc` (`#888/#FFF -> +63.0565`, `#def/#123 -> -93.0677`).
    @no_alloc @no_panic @must_use
    pub fn apca_contrast(self, background: Self, /) -> f32 {
        let srgb_to_y = |color: Rgba| -> f64 {
            0.2126729_f64 * math.powf((color.red as f64) / 255.0_f64, 2.4_f64)
                + 0.7151522_f64 * math.powf((color.green as f64) / 255.0_f64, 2.4_f64)
                + 0.0721750_f64 * math.powf((color.blue as f64) / 255.0_f64, 2.4_f64)
        };
        var txt_y = srgb_to_y(self);
        var bg_y = srgb_to_y(background);

        if txt_y <= 0.022_f64 { txt_y += math.powf(0.022_f64 - txt_y, 1.414_f64); }
        if bg_y <= 0.022_f64 { bg_y += math.powf(0.022_f64 - bg_y, 1.414_f64); }
        if math.abs(bg_y - txt_y) < 0.0005_f64 { return 0.0_f32; }

        let scaled = if bg_y > txt_y {
            let sapc = (math.powf(bg_y, 0.56_f64) - math.powf(txt_y, 0.57_f64)) * 1.14_f64;
            if sapc < 0.1_f64 => 0.0_f64 else sapc - 0.027_f64
        } else {
            let sapc = (math.powf(bg_y, 0.65_f64) - math.powf(txt_y, 0.62_f64)) * 1.14_f64;
            if sapc > -0.1_f64 => 0.0_f64 else sapc + 0.027_f64
        };
        (scaled * 100.0_f64) as f32
    }

    @no_alloc @no_panic @must_use
    pub fn auto_text_fg(self, *, method: ContrastMethod = .Apca) -> Self =>
        match method {
            .Apca => {
                let lc_black = math.abs(Self.BLACK.apca_contrast(self));
                let lc_white = math.abs(Self.WHITE.apca_contrast(self));
                if lc_white > lc_black => Self.WHITE else Self.BLACK
            }
            .Wcag21 => {
                let cr_black = Self.BLACK.wcag21_contrast(self);
                let cr_white = Self.WHITE.wcag21_contrast(self);
                if cr_white >= cr_black => Self.WHITE else Self.BLACK
            }
        };

    @no_alloc @no_panic @must_use
    pub fn to_ansi256(self) -> u8 {
        let ir = cube_step_index(self.red);
        let ig = cube_step_index(self.green);
        let ib = cube_step_index(self.blue);
        var best_idx = (16_usize + 36_usize * ir + 6_usize * ig + ib) as u8;
        let best_d = redmean_dist_sq(
            self.red, self.green, self.blue,
            XTERM_CUBE_STEPS[ir], XTERM_CUBE_STEPS[ig], XTERM_CUBE_STEPS[ib],
        );

        let luma = (54_i32 * (self.red as i32) + 183_i32 * (self.green as i32) + 19_i32 * (self.blue as i32) + 128_i32) >> 8;
        let gray_i = math.clamp((luma - 3_i32) / 10_i32, 0_i32, 23_i32) as u8;
        let gray_v = 8_u8 + gray_i * 10_u8;
        let gray_d = redmean_dist_sq(self.red, self.green, self.blue, gray_v, gray_v, gray_v);

        if gray_d < best_d {
            best_idx = 232_u8 + gray_i;
        }
        best_idx
    }

    @no_alloc @no_panic @must_use
    pub fn to_ansi16(self) -> Ansi16 {
        var best_idx: u8 = 0_u8;
        var best_dist: u32 = u32.MAX;
        for (pr, pg, pb), i in ANSI16_RGB_PALETTE {
            let dist = redmean_dist_sq(self.red, self.green, self.blue, pr, pg, pb);
            if dist < best_dist {
                best_dist = dist;
                best_idx = i as u8;
            }
        }
        best_idx as Ansi16
    }
}

impl Oklab {
    @no_alloc @no_panic @must_use
    pub fn lerp(self, other: Self, ratio: f32, /) -> Self {
        let inv = 1.0_f32 - ratio;
        Self {
            lightness: self.lightness * inv + other.lightness * ratio,
            a: self.a * inv + other.a * ratio,
            b: self.b * inv + other.b * ratio,
            alpha: self.alpha * inv + other.alpha * ratio,
        }
    }

    @no_alloc @no_panic @must_use
    pub fn to_oklch(self) -> Oklch {
        let chroma = math.hypot(self.a, self.b);
        let raw_deg = math.radians_to_degrees(math.atan2(self.b, self.a));
        Oklch {
            lightness: self.lightness,
            chroma,
            hue: if raw_deg < 0.0_f32 => raw_deg + 360.0_f32 else raw_deg,
            alpha: self.alpha,
        }
    }

    @no_alloc @no_panic @must_use
    pub fn to_rgba(self) -> Rgba {
        let l_root = self.lightness + 0.3963377774_f32 * self.a + 0.2158037573_f32 * self.b;
        let m_root = self.lightness - 0.1055613458_f32 * self.a - 0.0638541728_f32 * self.b;
        let s_root = self.lightness - 0.0894841775_f32 * self.a - 1.2914855480_f32 * self.b;

        let lms_l = l_root * l_root * l_root;
        let lms_m = m_root * m_root * m_root;
        let lms_s = s_root * s_root * s_root;

        let lin_r = +4.0767416621_f32 * lms_l - 3.3077115913_f32 * lms_m + 0.2309699292_f32 * lms_s;
        let lin_g = -1.2684380046_f32 * lms_l + 2.6097574011_f32 * lms_m - 0.3413193965_f32 * lms_s;
        let lin_b = -0.0041960863_f32 * lms_l - 0.7034186147_f32 * lms_m + 1.7076147010_f32 * lms_s;

        Rgba {
            red: linear_to_srgb_u8(lin_r),
            green: linear_to_srgb_u8(lin_g),
            blue: linear_to_srgb_u8(lin_b),
            alpha: math.clamp(self.alpha * 255.0_f32 + 0.5_f32, 0.0_f32, 255.0_f32) as u8,
        }
    }
}
```

---

### 3.2 Zero-Heap Scoped Nested SGR Reset/Restore Engine & ANSI-Preserving Slice/Truncate/Wrap (stdlib/cx/ansi.cx)

```cx
/# Reference Implementation: 8-Frame Scoped Nested SGR `StyleStack` & ANSI-Preserving Text Layout

use cx.ansi.{Style, TermCaps};
use cx.color.Color;
use cx.io.{IoError, Writer};
use cx.str.char_width;

// --------------------------------------- CONSTS ----------------------------------------

pub const MAX_STYLE_STACK_DEPTH: usize = 8_usize;

// ---------------------------------------- TYPES ----------------------------------------

/| Fixed 132-byte (`128 B` frames + `4 B` aligned index) inline stack tracking nested SGR scopes.
@repr(C, align: 4)
pub struct StyleStack {
    frames: [Style; MAX_STYLE_STACK_DEPTH] = [Style.PLAIN; MAX_STYLE_STACK_DEPTH],
    depth: u8 = 0_u8,
    _pad: [u8; 3] = [0_u8; 3],
}

// -------------------------------------- INTERNALS --------------------------------------

@no_alloc @no_panic
fn append_u8_dec(buf: &mut [u8; 64], len: &mut usize, val: u8, /) {
    if val >= 100_u8 {
        buf[len.*] = b'0' + (val / 100_u8);
        buf[len.* + 1_usize] = b'0' + ((val / 10_u8) % 10_u8);
        buf[len.* + 2_usize] = b'0' + (val % 10_u8);
        len.* += 3_usize;
    } else if val >= 10_u8 {
        buf[len.*] = b'0' + (val / 10_u8);
        buf[len.* + 1_usize] = b'0' + (val % 10_u8);
        len.* += 2_usize;
    } else {
        buf[len.*] = b'0' + val;
        len.* += 1_usize;
    }
}

@no_alloc @no_panic
fn append_param(buf: &mut [u8; 64], len: &mut usize, first: &mut bool, code: u8, /) {
    if not first.* {
        buf[len.*] = b';';
        len.* += 1_usize;
    }
    first.* = false;
    append_u8_dec(buf, len, code);
}

@no_alloc @no_panic
fn append_color_sgr(
    buf: &mut [u8; 64],
    len: &mut usize,
    first: &mut bool,
    role: u8, // 0 = FG (38/39), 1 = BG (48/49), 2 = UL (58/59)
    raw_color: Color,
    caps: TermCaps,
    /,
) {
    let color = raw_color.downsample(caps.color_depth);
    match color.kind {
        .Default => {
            let reset_code: u8 = if role == 0_u8 => 39_u8 else if role == 1_u8 => 49_u8 else 59_u8;
            append_param(buf, len, first, reset_code);
        }
        .Ansi16 => {
            let idx = color.c0;
            if role == 2_u8 {
                append_param(buf, len, first, 58_u8);
                append_param(buf, len, first, 5_u8);
                append_param(buf, len, first, idx);
            } else {
                let base: u8 = if idx < 8_u8 => (if role == 0_u8 => 30_u8 else 40_u8) + idx
                    else (if role == 0_u8 => 90_u8 else 100_u8) + (idx - 8_u8);
                append_param(buf, len, first, base);
            }
        }
        .Ansi256 => {
            let ext: u8 = if role == 0_u8 => 38_u8 else if role == 1_u8 => 48_u8 else 58_u8;
            append_param(buf, len, first, ext);
            append_param(buf, len, first, 5_u8);
            append_param(buf, len, first, color.c0);
        }
        .Rgb => {
            let ext: u8 = if role == 0_u8 => 38_u8 else if role == 1_u8 => 48_u8 else 58_u8;
            append_param(buf, len, first, ext);
            append_param(buf, len, first, 2_u8);
            append_param(buf, len, first, color.c0);
            append_param(buf, len, first, color.c1);
            append_param(buf, len, first, color.c2);
        }
    }
}

/| Emits the minimal SGR delta transitioning from `prev` to `next` in one CSI sequence,
/| restoring outer `bold`/`dim` after `SGR 22` and outer colors/underlines automatically!
@no_alloc
pub fn emit_sgr_transition(
    out: &mut Writer,
    prev: Style,
    next: Style,
    caps: TermCaps,
    /,
) -> unit!IoError {
    if caps.color_depth == .None or prev == next {
        return .Ok(());
    }
    var buf: [u8; 64] = [0_u8; 64];
    buf[0] = 0x1B_u8;
    buf[1] = b'[';
    var len: usize = 2_usize;
    var first = true;

    // 1. Shared intensity group (`SGR 1` bold + `SGR 2` dim share reset `SGR 22`):
    let lost_bold = prev.attrs.bold and not next.attrs.bold;
    let lost_dim = prev.attrs.dim and not next.attrs.dim;
    if lost_bold or lost_dim {
        append_param(&mut buf, &mut len, &mut first, 22_u8);
        if next.attrs.bold { append_param(&mut buf, &mut len, &mut first, 1_u8); }
        if next.attrs.dim { append_param(&mut buf, &mut len, &mut first, 2_u8); }
    } else {
        if not prev.attrs.bold and next.attrs.bold { append_param(&mut buf, &mut len, &mut first, 1_u8); }
        if not prev.attrs.dim and next.attrs.dim { append_param(&mut buf, &mut len, &mut first, 2_u8); }
    }

    // 2. Independent boolean SGR modifiers (`23`, `25`, `27`, `28`, `29`, `55`):
    if prev.attrs.italic != next.attrs.italic {
        append_param(&mut buf, &mut len, &mut first, if next.attrs.italic => 3_u8 else 23_u8);
    }
    if prev.attrs.blink != next.attrs.blink {
        append_param(&mut buf, &mut len, &mut first, if next.attrs.blink => 5_u8 else 25_u8);
    }
    if prev.attrs.inverse != next.attrs.inverse {
        append_param(&mut buf, &mut len, &mut first, if next.attrs.inverse => 7_u8 else 27_u8);
    }
    if prev.attrs.hidden != next.attrs.hidden {
        append_param(&mut buf, &mut len, &mut first, if next.attrs.hidden => 8_u8 else 28_u8);
    }
    if prev.attrs.strike != next.attrs.strike {
        append_param(&mut buf, &mut len, &mut first, if next.attrs.strike => 9_u8 else 29_u8);
    }
    if prev.attrs.overline != next.attrs.overline {
        append_param(&mut buf, &mut len, &mut first, if next.attrs.overline => 53_u8 else 55_u8);
    }

    // 3. Underline geometry (`0 = SGR 24`, `1 = SGR 4`, `2..=5 = SGR 4:k` or fallback `4`):
    if prev.attrs.underline != next.attrs.underline {
        if next.attrs.underline == 0_u8 {
            append_param(&mut buf, &mut len, &mut first, 24_u8);
        } else if next.attrs.underline == 1_u8 or not caps.styled_underlines {
            append_param(&mut buf, &mut len, &mut first, 4_u8);
        } else {
            if not first { buf[len] = b';'; len += 1_usize; }
            first = false;
            buf[len] = b'4';
            buf[len + 1_usize] = b':';
            buf[len + 2_usize] = b'0' + next.attrs.underline;
            len += 3_usize;
        }
    }

    // 4. Foreground (`38`/`39`), Background (`48`/`49`), and Underline Color (`58`/`59`):
    if prev.fg != next.fg {
        append_color_sgr(&mut buf, &mut len, &mut first, 0_u8, next.fg, caps);
    }
    if prev.bg != next.bg {
        append_color_sgr(&mut buf, &mut len, &mut first, 1_u8, next.bg, caps);
    }
    if prev.ul_color != next.ul_color and caps.styled_underlines {
        append_color_sgr(&mut buf, &mut len, &mut first, 2_u8, next.ul_color, caps);
    }

    if not first {
        buf[len] = b'm';
        len += 1_usize;
        out.write_all(buf[0..len])?;
    }
    .Ok(())
}

impl StyleStack {
    @no_alloc @no_panic
    pub fn current(&self) -> Style =>
        if self.depth == 0_u8 => Style.PLAIN else self.frames[(self.depth - 1_u8) as usize];

    @no_alloc
    pub fn push(&mut self, out: &mut Writer, delta: Style, caps: TermCaps, /) -> unit!IoError {
        let prev = self.current();
        let merged = prev.merge(delta);
        if (self.depth as usize) < MAX_STYLE_STACK_DEPTH {
            self.frames[self.depth as usize] = merged;
            self.depth += 1_u8;
        }
        emit_sgr_transition(out, prev, merged, caps)
    }

    @no_alloc
    pub fn pop(&mut self, out: &mut Writer, caps: TermCaps, /) -> unit!IoError {
        if self.depth == 0_u8 { return .Ok(()); }
        let leaving = self.frames[(self.depth - 1_u8) as usize];
        self.depth -= 1_u8;
        let restored = self.current();
        emit_sgr_transition(out, leaving, restored, caps)
    }
}

/| Non-backtracking O(N) ANSI escape sequence length scanner (CSI, OSC `BEL`/`ST`, single-char ESC).
@no_alloc @no_panic
fn scan_ansi_escape_len(bytes: &[u8], start: usize, /) -> usize {
    if start + 1_usize >= bytes.len() or bytes[start] != 0x1B_u8 { return 0_usize; }
    let second = bytes[start + 1_usize];
    if second == b'[' {
        var cursor = start + 2_usize;
        while cursor < bytes.len() {
            let byte = bytes[cursor];
            cursor += 1_usize;
            if byte >= 0x40_u8 and byte <= 0x7E_u8 { return cursor - start; }
        }
        return bytes.len() - start;
    } else if second == b']' {
        var cursor = start + 2_usize;
        while cursor < bytes.len() {
            if bytes[cursor] == 0x07_u8 { return (cursor + 1_usize) - start; }
            if bytes[cursor] == 0x1B_u8 and cursor + 1_usize < bytes.len() and bytes[cursor + 1_usize] == b'\\' {
                return (cursor + 2_usize) - start;
            }
            cursor += 1_usize;
        }
        return bytes.len() - start;
    }
    2_usize
}

@no_alloc @no_panic
fn decode_utf8_step(bytes: &[u8], pos: usize, /) -> (char, usize) {
    let b0 = bytes[pos];
    if b0 < 0x80_u8 { return (b0 as char, 1_usize); }
    if b0 < 0xE0_u8 and pos + 1_usize < bytes.len() {
        let cp = (((b0 & 0x1F_u8) as u32) << 6) | ((bytes[pos + 1_usize] & 0x3F_u8) as u32);
        return (cp as char, 2_usize);
    }
    if b0 < 0xF0_u8 and pos + 2_usize < bytes.len() {
        let cp = (((b0 & 0x0F_u8) as u32) << 12)
            | (((bytes[pos + 1_usize] & 0x3F_u8) as u32) << 6)
            | ((bytes[pos + 2_usize] & 0x3F_u8) as u32);
        return (cp as char, 3_usize);
    }
    if pos + 3_usize < bytes.len() {
        let cp = (((b0 & 0x07_u8) as u32) << 18)
            | (((bytes[pos + 1_usize] & 0x3F_u8) as u32) << 12)
            | (((bytes[pos + 2_usize] & 0x3F_u8) as u32) << 6)
            | ((bytes[pos + 3_usize] & 0x3F_u8) as u32);
        return (cp as char, 4_usize);
    }
    ('\u{FFFD}', 1_usize)
}

// ------------------------------------- PUBLIC API --------------------------------------

@no_alloc @no_panic @must_use
pub fn visible_width(ansi_text: str, /) -> usize {
    let bytes = ansi_text.as_bytes();
    var pos: usize = 0_usize;
    var cols: usize = 0_usize;
    while pos < bytes.len() {
        if bytes[pos] == 0x1B_u8 {
            let esc_len = scan_ansi_escape_len(bytes, pos);
            pos += if esc_len > 0_usize => esc_len else 1_usize;
            continue;
        }
        let (scalar, step) = decode_utf8_step(bytes, pos);
        let width = char_width(scalar);
        if width > 0_i8 { cols += width as usize; }
        pos += step;
    }
    cols
}

@no_alloc
pub fn write_visible_slice(
    out: &mut Writer,
    ansi_text: str,
    start_col: usize,
    end_col: usize,
    /,
) -> unit!IoError {
    if start_col >= end_col { return .Ok(()); }
    let bytes = ansi_text.as_bytes();
    var pos: usize = 0_usize;
    var cols: usize = 0_usize;
    var saw_sgr = false;
    var saw_osc8 = false;

    while pos < bytes.len() {
        if bytes[pos] == 0x1B_u8 {
            let esc_len = scan_ansi_escape_len(bytes, pos);
            let seq = bytes[pos .. pos + esc_len];
            if esc_len >= 4_usize and seq[1] == b']' and seq[2] == b'8' {
                saw_osc8 = esc_len > 6_usize;
            } else if esc_len >= 3_usize and seq[1] == b'[' {
                saw_sgr = seq != b"\x1b[0m";
            }
            if cols < end_col { out.write_all(seq)?; }
            pos += esc_len;
            continue;
        }
        let (scalar, step) = decode_utf8_step(bytes, pos);
        let cw = char_width(scalar);
        let add_w: usize = if cw > 0_i8 => (cw as usize) else 0_usize;
        if cols + add_w > end_col { break; }
        if cols >= start_col {
            out.write_all(bytes[pos .. pos + step])?;
        }
        cols += add_w;
        pos += step;
    }
    if saw_osc8 { out.write_all(b"\x1b]8;;\x1b\\")?; }
    if saw_sgr { out.write_all(b"\x1b[0m")?; }
    .Ok(())
}

@no_alloc
pub fn write_truncated(
    out: &mut Writer,
    ansi_text: str,
    max_cols: usize,
    /,
    *,
    ellipsis: str = "…",
) -> unit!IoError {
    if visible_width(ansi_text) <= max_cols {
        return out.write_all(ansi_text.as_bytes());
    }
    let ell_cols = visible_width(ellipsis);
    if max_cols <= ell_cols {
        return if max_cols == 0_usize => .Ok(()) else out.write_all(ellipsis.as_bytes());
    }
    let budget = max_cols - ell_cols;
    let bytes = ansi_text.as_bytes();
    var pos: usize = 0_usize;
    var cols: usize = 0_usize;
    var saw_sgr = false;
    var saw_osc8 = false;

    while pos < bytes.len() {
        if bytes[pos] == 0x1B_u8 {
            let esc_len = scan_ansi_escape_len(bytes, pos);
            if esc_len >= 4_usize and bytes[pos + 1_usize] == b']' and bytes[pos + 2_usize] == b'8' {
                saw_osc8 = esc_len > 6_usize;
            } else if esc_len >= 3_usize and bytes[pos + 1_usize] == b'[' {
                saw_sgr = true;
            }
            out.write_all(bytes[pos .. pos + esc_len])?;
            pos += esc_len;
            continue;
        }
        let (scalar, step) = decode_utf8_step(bytes, pos);
        let cw = char_width(scalar);
        let add_w: usize = if cw > 0_i8 => (cw as usize) else 0_usize;
        if cols + add_w > budget { break; }
        out.write_all(bytes[pos .. pos + step])?;
        cols += add_w;
        pos += step;
    }
    out.write_all(ellipsis.as_bytes())?;
    if saw_osc8 { out.write_all(b"\x1b]8;;\x1b\\")?; }
    if saw_sgr { out.write_all(b"\x1b[0m")?; }
    .Ok(())
}

@no_alloc
pub fn wrap_ansi_streaming(
    out: &mut Writer,
    ansi_text: str,
    max_cols: usize,
    line_prefix: str,
    line_suffix: str,
    /,
) -> unit!IoError {
    let eff_max = if max_cols == 0_usize => 1_usize else max_cols;
    for raw_line, line_idx in ansi_text.lines() {
        if line_idx > 0_usize { out.write_all(b"\n")?; }
        if raw_line.is_empty() {
            out.write_all(line_prefix.as_bytes())?;
            out.write_all(line_suffix.as_bytes())?;
            continue;
        }
        let bytes = raw_line.as_bytes();
        var pos: usize = 0_usize;
        var cur_cols: usize = 0_usize;
        var active_sgr_buf: [u8; 64] = [0_u8; 64];
        var active_sgr_len: usize = 0_usize;

        out.write_all(line_prefix.as_bytes())?;
        while pos < bytes.len() {
            if bytes[pos] == 0x1B_u8 {
                let esc_len = scan_ansi_escape_len(bytes, pos);
                let seq = bytes[pos .. pos + esc_len];
                if esc_len == 4_usize and seq == b"\x1b[0m" {
                    active_sgr_len = 0_usize;
                } else if esc_len <= 64_usize - active_sgr_len {
                    for byte, k in seq { active_sgr_buf[active_sgr_len + k] = byte; }
                    active_sgr_len += esc_len;
                }
                out.write_all(seq)?;
                pos += esc_len;
                continue;
            }
            if bytes[pos] != b' ' {
                var scan_p = pos;
                var word_w: usize = 0_usize;
                while scan_p < bytes.len() and bytes[scan_p] != b' ' {
                    if bytes[scan_p] == 0x1B_u8 {
                        scan_p += scan_ansi_escape_len(bytes, scan_p);
                        continue;
                    }
                    let (word_ch, word_step) = decode_utf8_step(bytes, scan_p);
                    let cw = char_width(word_ch);
                    if cw > 0_i8 { word_w += cw as usize; }
                    scan_p += word_step;
                }
                if cur_cols > 0_usize and cur_cols + word_w > eff_max {
                    if active_sgr_len > 0_usize { out.write_all(b"\x1b[0m")?; }
                    out.write_all(line_suffix.as_bytes())?;
                    out.write_all(b"\n")?;
                    out.write_all(line_prefix.as_bytes())?;
                    if active_sgr_len > 0_usize { out.write_all(active_sgr_buf[0..active_sgr_len])?; }
                    cur_cols = 0_usize;
                }
            }
            let (scalar, step) = decode_utf8_step(bytes, pos);
            let cw = char_width(scalar);
            let add_w: usize = if cw > 0_i8 => (cw as usize) else 0_usize;
            if cur_cols + add_w > eff_max and cur_cols > 0_usize {
                if active_sgr_len > 0_usize { out.write_all(b"\x1b[0m")?; }
                out.write_all(line_suffix.as_bytes())?;
                out.write_all(b"\n")?;
                out.write_all(line_prefix.as_bytes())?;
                if active_sgr_len > 0_usize { out.write_all(active_sgr_buf[0..active_sgr_len])?; }
                cur_cols = 0_usize;
                if bytes[pos] == b' ' { pos += 1_usize; continue; }
            }
            out.write_all(bytes[pos .. pos + step])?;
            cur_cols += add_w;
            pos += step;
        }
        if active_sgr_len > 0_usize { out.write_all(b"\x1b[0m")?; }
        out.write_all(line_suffix.as_bytes())?;
    }
    .Ok(())
}
```

---

### 3.3 Half-Block Filled Banner & Context-Aware DECSET 2026 Stdout-Intercepting ProgressBar / Throbber (stdlib/cx/cli.cx)

```cx
/# Reference Implementation: Half-Block `▄`/`▀` Banner & `DECSET 2026` Stdout-Intercepting Progress

use cx.ansi.{S, Style, Term, TermCaps, emit_sgr_transition, visible_width};
use cx.cli.{
    Align, BAR_CHARS_SMOOTH, BannerOptions, BoxWidth,
    ProgressBarGuard, ProgressOptions,
};
use cx.color.Color;
use cx.io.{IoError, Writer};
use cx.math;
use cx.time.Instant;

// ---------------------------------------- TYPES ----------------------------------------

/| Fixed-capacity 520-byte live indicator slot bound via `cx.io`'s locked stdio / `Context` hook.
pub(pkg) struct LiveIndicatorSlot {
    pub active: bool = false,
    pub sync_2026: bool = false,
    pub rendered_buf: [u8; 512] = [0_u8; 512],
    pub rendered_len: usize = 0_usize,
}

// -------------------------------------- INTERNALS --------------------------------------

var PROCESS_LIVE_SLOT: LiveIndicatorSlot = LiveIndicatorSlot { .. };

/| Resolves the active `LiveIndicatorSlot` (`Context`-local under `--sim`, process-locked otherwise).
@no_alloc @no_panic
fn active_live_slot() -> &mut LiveIndicatorSlot =>
    cx.io.context_live_slot() orelse unsafe { &mut (&raw mut PROCESS_LIVE_SLOT).* };

/| Invoked automatically inside `cx.io.stdout()` / `stderr()` locked `write` whenever a newline
/| flushes while `slot.active` is `true` – zero heap allocations, zero tearing!
@no_alloc
pub(pkg) fn flush_intercepted_stdio_chunk(raw_tty: &mut Writer, log_bytes: &[u8], /) -> unit!IoError {
    let slot = active_live_slot();
    if not slot.active {
        return raw_tty.write_all(log_bytes);
    }
    if slot.sync_2026 { raw_tty.write_all(Term.SYNC_BEGIN.as_bytes())?; }
    raw_tty.write_all(b"\r\x1b[2K")?;
    raw_tty.write_all(log_bytes)?;
    if not log_bytes.is_empty() and log_bytes[$-1] != b'\n' {
        raw_tty.write_all(b"\n")?;
    }
    if slot.rendered_len > 0_usize {
        raw_tty.write_all(slot.rendered_buf[0..slot.rendered_len])?;
    }
    if slot.sync_2026 { raw_tty.write_all(Term.SYNC_END.as_bytes())?; }
    raw_tty.flush()
}

@no_alloc
fn write_repeated_glyph(out: &mut Writer, glyph: str, count: usize, /) -> unit!IoError {
    var i: usize = 0_usize;
    while i < count {
        out.write_all(glyph.as_bytes())?;
        i += 1_usize;
    }
    .Ok(())
}

// ------------------------------------- PUBLIC API --------------------------------------

@no_alloc
pub fn write_banner_line(
    out: &mut Writer,
    title_str: str,
    sub_str: str,
    /,
    *,
    opts: BannerOptions = BannerOptions { .. },
    caps: TermCaps,
) -> unit!IoError {
    let max_w: usize = math.max((caps.width_cols -| opts.indent) as usize, 5_usize);
    let has_sub = not sub_str.is_empty();
    let title_w = visible_width(title_str);
    let sub_w = visible_width(sub_str);

    let can_inline = opts.inline_subtitle and has_sub and (title_w + 3_usize + sub_w + 4_usize <= max_w);
    let content_max = if can_inline => title_w + 3_usize + sub_w else math.max(title_w, sub_w);

    let outer_w: usize = match opts.width_mode {
        .Full => max_w,
        .Fixed => math.max(opts.fixed_width as usize, 5_usize),
        .Shrink => math.clamp(content_max + 4_usize, 5_usize, max_w),
    };
    let inner_w = outer_w - 2_usize;

    let (cap_style, fill_style) = if opts.bg.kind == .Default {
        (Style.PLAIN, Style.PLAIN.inverse())
    } else {
        let fg = if opts.fg_override.kind != .Default => opts.fg_override
            else opts.bg.auto_text_color(method: .Apca);
        (Style.PLAIN.fg_color(opts.bg), Style { fg, bg: opts.bg, .. })
    };

    write_repeated_glyph(out, " ", opts.indent as usize)?;
    emit_sgr_transition(out, Style.PLAIN, cap_style, caps)?;
    write_repeated_glyph(out, "▄", outer_w)?;
    emit_sgr_transition(out, cap_style, Style.PLAIN, caps)?;
    out.write_all(b"\n")?;

    let emit_row = |row_text: str, row_text_2: str, is_bold_first: bool, sep_str: str| -> unit!IoError {
        if row_text == "{hr}" {
            write_repeated_glyph(out, " ", opts.indent as usize)?;
            emit_sgr_transition(out, Style.PLAIN, cap_style, caps)?;
            out.write_all("█".as_bytes())?;
            emit_sgr_transition(out, cap_style, fill_style.dim(), caps)?;
            out.write_all(b" ")?;
            write_repeated_glyph(out, "─", inner_w -| 2_usize)?;
            out.write_all(b" ")?;
            emit_sgr_transition(out, fill_style.dim(), cap_style, caps)?;
            out.write_all("█".as_bytes())?;
            emit_sgr_transition(out, cap_style, Style.PLAIN, caps)?;
            return out.write_all(b"\n");
        }
        let vis_len = visible_width(row_text) + visible_width(sep_str) + visible_width(row_text_2);
        let avail = inner_w -| 2_usize;
        let rem = avail -| vis_len;
        let (pad_l, pad_r) = match opts.align {
            .Left => (1_usize, 1_usize + rem),
            .Right => (1_usize + rem, 1_usize),
            .Center => (1_usize + rem / 2_usize, 1_usize + (rem - rem / 2_usize)),
        };

        write_repeated_glyph(out, " ", opts.indent as usize)?;
        emit_sgr_transition(out, Style.PLAIN, cap_style, caps)?;
        out.write_all("█".as_bytes())?;
        let active_style = if is_bold_first => fill_style.bold() else fill_style;
        emit_sgr_transition(out, cap_style, active_style, caps)?;
        write_repeated_glyph(out, " ", pad_l)?;
        out.write_all(row_text.as_bytes())?;
        if not sep_str.is_empty() {
            emit_sgr_transition(out, active_style, fill_style, caps)?;
            out.write_all(sep_str.as_bytes())?;
            out.write_all(row_text_2.as_bytes())?;
            write_repeated_glyph(out, " ", pad_r)?;
            emit_sgr_transition(out, fill_style, cap_style, caps)?;
        } else {
            write_repeated_glyph(out, " ", pad_r)?;
            emit_sgr_transition(out, active_style, cap_style, caps)?;
        }
        out.write_all("█".as_bytes())?;
        emit_sgr_transition(out, cap_style, Style.PLAIN, caps)?;
        out.write_all(b"\n")
    };

    if can_inline {
        emit_row(title_str, sub_str, true, " – ")?;
    } else {
        if not title_str.is_empty() { emit_row(title_str, "", true, "")?; }
        if has_sub {
            for sub_line in sub_str.lines() {
                emit_row(sub_line, "", false, "")?;
            }
        }
    }

    write_repeated_glyph(out, " ", opts.indent as usize)?;
    emit_sgr_transition(out, Style.PLAIN, cap_style, caps)?;
    write_repeated_glyph(out, "▀", outer_w)?;
    emit_sgr_transition(out, cap_style, Style.PLAIN, caps)?;
    out.write_all(b"\n")
}

impl ProgressBarGuard {
    @no_alloc @must_use
    pub fn start(
        total: u64,
        label: str = "",
        /,
        *,
        opts: ProgressOptions = ProgressOptions { .. },
        caps: TermCaps,
    ) -> Self!IoError {
        let now_ns = Instant.now().as_nanos();
        var guard = Self {
            total: if total == 0_u64 => 1_u64 else total,
            current: 0_u64,
            started_ns: now_ns,
            last_draw_ns: 0_u64,
            ewma_rate_per_sec: 0.0_f64,
            opts,
            caps,
            hook_slot_id: 1_u32,
        };
        if caps.is_tty {
            let slot = active_live_slot();
            slot.active = true;
            slot.sync_2026 = caps.sync_output_2026;
            cx.io.raw_stderr().write_all(Term.CUR_HIDE.as_bytes())?;
            guard.draw_frame(0_u64, label, now_ns)?;
        }
        .Ok(guard)
    }

    @no_alloc
    fn draw_frame(&mut self, current: u64, label: str, now_ns: u64, /) -> unit!IoError {
        let dt_ns = now_ns -| self.last_draw_ns;
        if dt_ns > 0_u64 and current > self.current {
            let inst_rate = ((current - self.current) as f64) * 1.0e9_f64 / (dt_ns as f64);
            self.ewma_rate_per_sec = if self.ewma_rate_per_sec <= 0.0_f64 => inst_rate
                else 0.15_f64 * inst_rate + 0.85_f64 * self.ewma_rate_per_sec;
        }
        self.current = math.min(current, self.total);
        self.last_draw_ns = now_ns;

        let pct = ((self.current as f64) / (self.total as f64)) * 100.0_f64;
        let eta_secs: u64 = if self.ewma_rate_per_sec > 1.0e-3_f64 and self.current < self.total =>
            (((self.total - self.current) as f64) / self.ewma_rate_per_sec) as u64
        else 0_u64;

        let label_cols = visible_width(label);
        let stats_cols: usize = if self.opts.show_eta => 26_usize else 18_usize;
        let full_avail = (self.caps.width_cols as usize) -| (label_cols + stats_cols + 3_usize);
        let use_limited = full_avail < (self.opts.min_bar_width as usize);
        let bar_cols: usize = if use_limited =>
            math.clamp((self.caps.width_cols as usize) -| (label_cols + 2_usize), 1_usize, self.opts.max_bar_width as usize)
        else math.min(full_avail, self.opts.max_bar_width as usize);

        let slot = active_live_slot();
        var fb = cx.mem.FixedBuffer.init(&mut slot.rendered_buf);
        var buf_writer = fb.as_writer();
        if not label.is_empty() {
            buf_writer.write_all(label.as_bytes())?;
            buf_writer.write_all(b" ")?;
        }

        emit_sgr_transition(&mut buf_writer, Style.PLAIN, self.opts.bar_style, self.caps)?;
        let eighth_units = ((self.current as u128) * ((bar_cols * 8_usize) as u128)) / (self.total as u128);
        let full_cells = (eighth_units / 8_u128) as usize;
        let rem_eighth = (eighth_units % 8_u128) as usize;

        var cell_i: usize = 0_usize;
        while cell_i < bar_cols {
            let glyph = if cell_i < full_cells => BAR_CHARS_SMOOTH[0]
                else if cell_i == full_cells and rem_eighth > 0_usize => BAR_CHARS_SMOOTH[8_usize - rem_eighth]
                else BAR_CHARS_SMOOTH[8];
            buf_writer.write_all(glyph.as_bytes())?;
            cell_i += 1_usize;
        }
        emit_sgr_transition(&mut buf_writer, self.opts.bar_style, Style.PLAIN, self.caps)?;

        if not use_limited {
            if self.opts.show_eta and self.current < self.total {
                buf_writer.print(f" {S.BOLD(self.current)}/{self.total} ({pct:.1f}% · ETA {eta_secs}s)")?;
            } else {
                buf_writer.print(f" {S.BOLD(self.current)}/{self.total} ({pct:.1f}%)")?;
            }
        }
        slot.rendered_len = fb.used_bytes();

        let tty = cx.io.raw_stderr();
        if self.caps.sync_output_2026 { tty.write_all(Term.SYNC_BEGIN.as_bytes())?; }
        tty.write_all(b"\r\x1b[2K")?;
        tty.write_all(slot.rendered_buf[0..slot.rendered_len])?;
        if self.caps.sync_output_2026 { tty.write_all(Term.SYNC_END.as_bytes())?; }
        tty.flush()
    }

    @no_alloc
    pub fn update(&mut self, current: u64, /, *, label: str = "") -> unit!IoError {
        if not self.caps.is_tty {
            self.current = math.min(current, self.total);
            return .Ok(());
        }
        let now_ns = Instant.now().as_nanos();
        let is_boundary = (self.last_draw_ns == 0_u64) or (current >= self.total);
        if not is_boundary and (now_ns -| self.last_draw_ns) < self.opts.min_interval_ns {
            return .Ok(());
        }
        self.draw_frame(current, label, now_ns)
    }

    @no_alloc
    pub fn finish_and_clear(own self) -> unit!IoError {
        if self.caps.is_tty {
            let slot = active_live_slot();
            slot.active = false;
            slot.rendered_len = 0_usize;
            let tty = cx.io.raw_stderr();
            tty.write_all(b"\r\x1b[2K\x1b[?25h")?;
            tty.flush()?;
        }
        .Ok(())
    }

    @no_alloc @no_panic
    pub fn discard_on_err(own self) {
        if self.caps.is_tty {
            let slot = active_live_slot();
            slot.active = false;
            slot.rendered_len = 0_usize;
            _ = cx.io.raw_stderr().write_all(b"\r\x1b[2K\x1b[?25h\x1b[0m");
            _ = cx.io.raw_stderr().flush();
        }
    }
}
```

---

### 3.4 Zero-ncurses Cross-OS Raw-Key Reader (POSIX termios/poll & Win32 ReadConsoleInputW) (Zig / OS Shim Layer)

```zig
//! Reference Implementation: Zero-`ncurses` / Zero-`libc` Cross-OS `read_key` (`STD-08`)
//!
//! Handles POSIX `termios` + 25 ms `poll` ESC-disambiguation (CSI, SS3, Alt+UTF-8, Kitty CSI-u,
//! and `modifyOtherKeys`) alongside Win32 `ReadConsoleInputW` (`KEY_EVENT_RECORD` + UTF-16
//! surrogate assembly and `ENABLE_VIRTUAL_TERMINAL_INPUT` restoration).

const std = @import("std");
const builtin = @import("builtin");

pub const KeyMods = packed struct(u8) {
    shift: bool = false,
    alt: bool = false,
    ctrl: bool = false,
    super_key: bool = false,
    _pad: u4 = 0,
};

pub const KeyCodeTag = enum(u8) {
    char_scalar, enter, escape, backspace, tab, back_tab,
    delete, insert, home, end, page_up, page_down,
    up, down, left, right, func_key, eof,
};

pub const KeyEvent = struct {
    tag: KeyCodeTag,
    scalar: u21 = 0,
    func_num: u8 = 0,
    mods: KeyMods = .{},
};

fn decodeXtermMods(param: u32) KeyMods {
    const m = if (param > 0) param - 1 else 0;
    return .{
        .shift = (m & 1) != 0,
        .alt = (m & 2) != 0,
        .ctrl = (m & 4) != 0,
        .super_key = (m & 8) != 0,
    };
}

/// Parses CSI (`\x1b[…`) and SS3 (`\x1bO…`) including Kitty CSI-u (`\x1b[code;mod u`)
/// and xterm `modifyOtherKeys` (`\x1b[27;mod;code~`).
pub fn decodeAnsiEscapeSeq(seq: []const u8) KeyEvent {
    if (seq.len == 1) return .{ .tag = .escape };
    if (seq.len == 2 and seq[1] != '[' and seq[1] != 'O') {
        return .{ .tag = .char_scalar, .scalar = seq[1], .mods = .{ .alt = true } };
    }
    if (seq[1] == 'O' and seq.len >= 3) {
        return switch (seq[2]) {
            'A' => .{ .tag = .up },
            'B' => .{ .tag = .down },
            'C' => .{ .tag = .right },
            'D' => .{ .tag = .left },
            'H' => .{ .tag = .home },
            'F' => .{ .tag = .end },
            'P'...'S' => .{ .tag = .func_key, .func_num = @intCast(seq[2] - 'P' + 1) },
            else => .{ .tag = .escape },
        };
    }
    if (seq[1] == '[' and seq.len >= 3) {
        const final = seq[seq.len - 1];
        const body = seq[2 .. seq.len - 1];

        var nums: [3]u32 = .{ 0, 0, 0 };
        var n_count: usize = 0;
        var cur: u32 = 0;
        var has_digit = false;
        for (body) |ch| {
            if (ch >= '0' and ch <= '9') {
                cur = cur *| 10 + (ch - '0');
                has_digit = true;
            } else if (ch == ';' or ch == ':') {
                if (n_count < 3) nums[n_count] = cur;
                n_count += 1;
                cur = 0;
                has_digit = false;
            }
        }
        if (has_digit and n_count < 3) {
            nums[n_count] = cur;
            n_count += 1;
        }
        const mods = if (n_count >= 2) decodeXtermMods(nums[1]) else KeyMods{};

        return switch (final) {
            'A' => .{ .tag = .up, .mods = mods },
            'B' => .{ .tag = .down, .mods = mods },
            'C' => .{ .tag = .right, .mods = mods },
            'D' => .{ .tag = .left, .mods = mods },
            'H' => .{ .tag = .home, .mods = mods },
            'F' => .{ .tag = .end, .mods = mods },
            'Z' => .{ .tag = .back_tab, .mods = .{ .shift = true } },
            'u' => {
                const cp: u21 = @intCast(@min(nums[0], 0x10FFFF));
                return switch (cp) {
                    13 => .{ .tag = .enter, .mods = mods },
                    27 => .{ .tag = .escape, .mods = mods },
                    9 => .{ .tag = .tab, .mods = mods },
                    127 => .{ .tag = .backspace, .mods = mods },
                    else => .{ .tag = .char_scalar, .scalar = cp, .mods = mods },
                };
            },
            '~' => switch (nums[0]) {
                1, 7 => .{ .tag = .home, .mods = mods },
                2 => .{ .tag = .insert, .mods = mods },
                3 => .{ .tag = .delete, .mods = mods },
                4, 8 => .{ .tag = .end, .mods = mods },
                5 => .{ .tag = .page_up, .mods = mods },
                6 => .{ .tag = .page_down, .mods = mods },
                15 => .{ .tag = .func_key, .func_num = 5, .mods = mods },
                17...21 => .{ .tag = .func_key, .func_num = @intCast(nums[0] - 11), .mods = mods },
                23, 24 => .{ .tag = .func_key, .func_num = @intCast(nums[0] - 12), .mods = mods },
                27 => if (n_count >= 3) .{
                    .tag = .char_scalar,
                    .scalar = @intCast(@min(nums[2], 0x10FFFF)),
                    .mods = decodeXtermMods(nums[1]),
                } else .{ .tag = .escape },
                else => .{ .tag = .escape },
            },
            else => .{ .tag = .escape },
        };
    }
    return .{ .tag = .escape };
}

pub fn readKeyPosix(stdin_fd: std.posix.fd_t) !KeyEvent {
    var buf: [32]u8 = undefined;
    const n0 = try std.posix.read(stdin_fd, buf[0..1]);
    if (n0 == 0) return .{ .tag = .eof };

    const b0 = buf[0];
    if (b0 != 0x1B) {
        return switch (b0) {
            '\r', '\n' => .{ .tag = .enter },
            '\t' => .{ .tag = .tab },
            0x7F, 0x08 => .{ .tag = .backspace },
            0x01...0x07, 0x0B...0x0C, 0x0E...0x1A => .{
                .tag = .char_scalar,
                .scalar = @as(u21, b0 - 1 + 'a'),
                .mods = .{ .ctrl = true },
            },
            else => {
                const seq_len = std.unicode.utf8ByteSequenceLength(b0) catch 1;
                var got: usize = 1;
                while (got < seq_len) {
                    const r = try std.posix.read(stdin_fd, buf[got..seq_len]);
                    if (r == 0) break;
                    got += r;
                }
                const cp = std.unicode.utf8Decode(buf[0..got]) catch 0xFFFD;
                return .{ .tag = .char_scalar, .scalar = cp };
            },
        };
    }

    var seq_len: usize = 1;
    var pfd = [1]std.posix.pollfd{.{ .fd = stdin_fd, .events = std.posix.POLL.IN, .revents = 0 }};
    while (seq_len < buf.len) {
        const ready = try std.posix.poll(&pfd, if (seq_len == 1) 25 else 5);
        if (ready == 0) break;
        const r = try std.posix.read(stdin_fd, buf[seq_len .. seq_len + 1]);
        if (r == 0) break;
        seq_len += 1;
        const last = buf[seq_len - 1];
        if (seq_len == 2 and last != '[' and last != 'O') break;
        if (seq_len > 2 and last >= 0x40 and last <= 0x7E) break;
    }
    return decodeAnsiEscapeSeq(buf[0..seq_len]);
}

pub fn readKeyWindows() !KeyEvent {
    if (builtin.os.tag != .windows) unreachable;
    const w = std.os.windows;
    const h_in = try w.GetStdHandle(w.STD_INPUT_HANDLE);

    const KEY_EVENT: u16 = 0x0001;
    const SHIFT_PRESSED: u32 = 0x0010;
    const LEFT_ALT: u32 = 0x0002;
    const RIGHT_ALT: u32 = 0x0001;
    const LEFT_CTRL: u32 = 0x0008;
    const RIGHT_CTRL: u32 = 0x0004;

    const KeyEventRecord = extern struct {
        bKeyDown: w.BOOL,
        wRepeatCount: u16,
        wVirtualKeyCode: u16,
        wVirtualScanCode: u16,
        uChar: u16,
        dwControlKeyState: u32,
    };
    const InputRecord = extern struct {
        EventType: u16,
        _pad: u16 = 0,
        KeyEvent: KeyEventRecord,
    };

    var high_surrogate: u16 = 0;
    while (true) {
        var rec: InputRecord = undefined;
        var read_count: u32 = 0;
        if (w.kernel32.ReadConsoleInputW(h_in, @ptrCast(&rec), 1, &read_count) == 0) {
            return error.Unexpected;
        }
        if (read_count == 0 or rec.EventType != KEY_EVENT or rec.KeyEvent.bKeyDown == 0) continue;

        const ke = rec.KeyEvent;
        const mods = KeyMods{
            .shift = (ke.dwControlKeyState & SHIFT_PRESSED) != 0,
            .alt = (ke.dwControlKeyState & (LEFT_ALT | RIGHT_ALT)) != 0,
            .ctrl = (ke.dwControlKeyState & (LEFT_CTRL | RIGHT_CTRL)) != 0,
        };

        switch (ke.wVirtualKeyCode) {
            0x0D => return .{ .tag = .enter, .mods = mods },
            0x1B => return .{ .tag = .escape, .mods = mods },
            0x08 => return .{ .tag = .backspace, .mods = mods },
            0x09 => return .{ .tag = if (mods.shift) .back_tab else .tab, .mods = mods },
            0x25 => return .{ .tag = .left, .mods = mods },
            0x26 => return .{ .tag = .up, .mods = mods },
            0x27 => return .{ .tag = .right, .mods = mods },
            0x28 => return .{ .tag = .down, .mods = mods },
            0x21 => return .{ .tag = .page_up, .mods = mods },
            0x22 => return .{ .tag = .page_down, .mods = mods },
            0x23 => return .{ .tag = .end, .mods = mods },
            0x24 => return .{ .tag = .home, .mods = mods },
            0x2D => return .{ .tag = .insert, .mods = mods },
            0x2E => return .{ .tag = .delete, .mods = mods },
            0x70...0x7B => return .{ .tag = .func_key, .func_num = @intCast(ke.wVirtualKeyCode - 0x70 + 1), .mods = mods },
            0x10, 0x11, 0x12, 0x5B, 0x5C => continue,
            else => {},
        }
        if (ke.uChar >= 0xD800 and ke.uChar <= 0xDBFF) {
            high_surrogate = ke.uChar;
            continue;
        }
        if (high_surrogate != 0 and ke.uChar >= 0xDC00 and ke.uChar <= 0xDFFF) {
            const cp: u21 = 0x10000 + (@as(u21, high_surrogate - 0xD800) << 10) + @as(u21, ke.uChar - 0xDC00);
            high_surrogate = 0;
            return .{ .tag = .char_scalar, .scalar = cp, .mods = mods };
        }
        high_surrogate = 0;
        if (ke.uChar != 0) {
            if (ke.uChar >= 1 and ke.uChar <= 26 and mods.ctrl) {
                return .{ .tag = .char_scalar, .scalar = @as(u21, ke.uChar - 1 + 'a'), .mods = mods };
            }
            return .{ .tag = .char_scalar, .scalar = ke.uChar, .mods = mods };
        }
    }
}
```

---

### 3.5 Comptime {cmd} Example Highlighter, Multi-Char Cluster-Collision Checker, and Optional-Value argv DFA (stdlib/cx/cli.cx)

```cx
/# Reference Implementation: `@cli_command` v2 Comptime Example Highlighter, Cluster Checker & DFA

use cx.ansi.S;
use cx.cli.{ArgAttr, CliCommandAttr, CliError, FlagAttr, FromCliStr, suggest_closest_token};
use cx.meta.ComptimeStrBuilder;

// -------------------------------------- INTERNALS --------------------------------------

@no_alloc @no_panic
comptime fn is_signed_number_token(token: str, /) -> bool {
    let bytes = token.as_bytes();
    if bytes.len() < 2_usize or bytes[0] != b'-' { return false; }
    (bytes[1] >= b'0' and bytes[1] <= b'9') or (bytes[1] == b'.' and bytes.len() >= 3_usize)
}

/| Verifies at `comptime` inside `MirVm` that no multi-char `short_alias` (e.g., `"ng"`) can be
/| parsed as a valid POSIX cluster of registered single-char `@flag`s (`-n -g`) or valued `@arg`s.
pub comptime fn verify_no_short_cluster_collisions[T]() {
    const FIELDS = @type_info[T]().as_struct().fields;

    comptime for outer_f in FIELDS {
        const ALIAS: str = if outer_f.get_attr[FlagAttr]() is .Some(fl) => fl.short_alias
            else if outer_f.get_attr[ArgAttr]() is .Some(ar) => ar.short_alias
            else "";

        comptime if ALIAS.len() >= 2_usize {
            let alias_bytes = ALIAS.as_bytes();
            var prefix_all_bool = true;
            var hit_valued_prefix = false;
            var k: usize = 0_usize;

            while k < alias_bytes.len() {
                let ch = alias_bytes[k] as char;
                var is_single_bool = false;
                var is_single_val = false;

                comptime for inner_f in FIELDS {
                    comptime if inner_f.get_attr[FlagAttr]() is .Some(ifl) and ifl.short == .Some(ch) {
                        is_single_bool = true;
                    }
                    comptime if inner_f.get_attr[ArgAttr]() is .Some(iar) and iar.short == .Some(ch) {
                        is_single_val = true;
                    }
                }
                if prefix_all_bool and is_single_val {
                    hit_valued_prefix = true;
                }
                if not is_single_bool {
                    prefix_all_bool = false;
                }
                k += 1_usize;
            }
            @compile_assert(
                not (prefix_all_bool or hit_valued_prefix),
                f"multi-char short_alias '-{ALIAS}' collides ambiguously with single-char POSIX short-flag cluster",
            );
        }
    }
}

/| Tokenizes and syntax-highlights `{cmd}` example lines at `comptime` in `MirVm` (`0` runtime regexes),
/| producing `.rodata` ANSI strings (`BR.GREEN` command, `BR.BLUE` options, `BR.CYAN` positionals).
pub comptime fn highlight_example_comptime[T](example_cmd: str, cmd_name: str, /) -> str {
    const FIELDS = @type_info[T]().as_struct().fields;
    var builder = ComptimeStrBuilder.new();
    let bytes = example_cmd.as_bytes();
    var pos: usize = 0_usize;
    var expecting_opt_val = false;
    var after_double_dash = false;

    while pos < bytes.len() {
        if bytes[pos] == b' ' {
            let ws_start = pos;
            while pos < bytes.len() and bytes[pos] == b' ' { pos += 1_usize; }
            builder.push_str(example_cmd[ws_start..pos]);
            continue;
        }
        let tok_start = pos;
        var quote_ch: u8 = 0_u8;
        while pos < bytes.len() and (quote_ch != 0_u8 or bytes[pos] != b' ') {
            if quote_ch == 0_u8 and (bytes[pos] == b'"' or bytes[pos] == b'\'') {
                quote_ch = bytes[pos];
            } else if quote_ch != 0_u8 and bytes[pos] == b'\\' and pos + 1_usize < bytes.len() {
                pos += 1_usize;
            } else if bytes[pos] == quote_ch {
                quote_ch = 0_u8;
            }
            pos += 1_usize;
        }
        let token = example_cmd[tok_start..pos];

        if token.strip_prefix("{cmd}") is .Some(ext_suffix) {
            expecting_opt_val = false;
            builder.push_str(S.const_str(S.BR.GREEN, cmd_name));
            if not ext_suffix.is_empty() {
                builder.push_str(S.const_str(S.DIM, ext_suffix));
            }
        } else if token == "--" {
            expecting_opt_val = false;
            after_double_dash = true;
            builder.push_str(S.const_str(S.BR.BLUE, "--"));
        } else if after_double_dash {
            builder.push_str(S.const_str(S.BR.CYAN, token));
        } else if expecting_opt_val {
            expecting_opt_val = false;
            builder.push_str(S.const_str(S.BR.BLUE, token));
        } else if token.split_once("=") is .Some((opt_head, opt_rhs)) and opt_head.starts_with("-") {
            builder.push_str(S.const_str(S.BR.BLUE, opt_head));
            builder.push_str(S.const_str(S.DIM, "="));
            builder.push_str(S.const_str(S.BR.BLUE, opt_rhs));
        } else if token.starts_with("-") and not is_signed_number_token(token) {
            let clean = if token.starts_with("--") => token[2..] else token[1..];
            comptime for field in FIELDS {
                comptime if field.get_attr[ArgAttr]() is .Some(ar) and not ar.positional {
                    if (clean == ar.long or clean == ar.short_alias
                        or (clean.len() == 1_usize and ar.short == .Some(clean.as_bytes()[0] as char)))
                        and ar.default_missing is .None
                    {
                        expecting_opt_val = true;
                    }
                }
            }
            builder.push_str(S.const_str(S.BR.BLUE, token));
        } else {
            builder.push_str(S.const_str(S.BR.CYAN, token));
        }
    }
    builder.finish()
}

@no_alloc @no_panic
fn apply_bool_or_count_v2[F](slot: &mut F, active: bool, /) {
    comptime if @Type(@type_info[F]().id) == bool {
        slot.* = active;
    } else if @Type(@type_info[F]().id) == u8 {
        if active { slot.* +|= 1_u8; } else { slot.* = 0_u8; }
    } else {
        @compile_error("@flag target field must be `bool` or `u8` (counted flag)");
    }
}

@no_alloc @no_panic
fn validate_choices(flag_label: str, raw_val: str, allowed: &[str], /) -> unit!CliError {
    if allowed.is_empty() { return .Ok(()); }
    for item in allowed {
        if raw_val == item { return .Ok(()); }
    }
    .Err(.InvalidValue { flag: flag_label, raw: raw_val, reason: "value not in allowed choices" })
}

// ------------------------------------- PUBLIC API --------------------------------------

/| Zero-allocation single-pass `argv` v2 DFA supporting counted `-vvv` (`u8`), optional-value
/| flags (`--context` vs. `--context=5`), and collision-verified multi-char short aliases (`-ng`).
@no_alloc
pub fn parse_from_slice_v2[T](raw_args: &[str], /) -> T!CliError {
    comptime {
        cx.cli.validate_cli_schema[T]();
        verify_no_short_cluster_collisions[T]();
    }
    const FIELDS = @type_info[T]().as_struct().fields;
    const CMD_ATTR: CliCommandAttr = comptime (
        @type_info[T]().get_attr[CliCommandAttr]() orelse CliCommandAttr { name: "app", .. }
    );
    const HELP_STR: str = comptime cx.cli.render_help_text[T]();
    const KNOWN_FLAGS: &[str] = comptime cx.cli.collect_long_flag_names[T]();

    var out: T = @default_init[T]();
    var pos_cursor: usize = 0_usize;
    var idx: usize = if raw_args.is_empty() => 0_usize else 1_usize;
    var passthrough_pos = false;

    while idx < raw_args.len() {
        let tok = raw_args[idx];
        let bytes = tok.as_bytes();

        if not passthrough_pos and tok == "--" {
            passthrough_pos = true;
            idx += 1_usize;
            continue;
        }
        if not passthrough_pos and (tok == "-h" or tok == "--help") and not CMD_ATTR.override_builtin_help {
            return .Err(.HelpRequested(HELP_STR));
        }
        if not passthrough_pos and (tok == "-V" or tok == "--version") {
            return .Err(.VersionRequested(CMD_ATTR.version));
        }

        // [1] Long flags (`--flag`, `--no-flag`, `--opt=val`, `--opt [val]`, optional `--context`):
        if not passthrough_pos and tok.starts_with("--") {
            let body = tok[2..];
            let (flag_name, inline_val) = if body.split_once("=") is .Some((key_part, val_part)) =>
                (key_part, .Some(val_part))
            else (body, .None);
            var matched = false;

            comptime for field in FIELDS {
                comptime if field.get_attr[FlagAttr]() is .Some(fl) {
                    if flag_name == fl.long {
                        apply_bool_or_count_v2(&mut @field(out, field), true);
                        matched = true;
                    } else if fl.negatable and flag_name.strip_prefix("no-") == .Some(fl.long) {
                        apply_bool_or_count_v2(&mut @field(out, field), false);
                        matched = true;
                    }
                }
                comptime if field.get_attr[ArgAttr]() is .Some(ar) and not ar.positional {
                    if flag_name == ar.long {
                        let val_str = if inline_val is .Some(val_slice) {
                            val_slice
                        } else if idx + 1_usize < raw_args.len()
                            and (not raw_args[idx + 1_usize].starts_with("-") or is_signed_number_token(raw_args[idx + 1_usize]))
                        {
                            idx += 1_usize;
                            raw_args[idx]
                        } else if ar.default_missing is .Some(fallback_lit) {
                            fallback_lit
                        } else {
                            return .Err(.MissingFlagValue { flag: tok, value_name: ar.value_name });
                        };

                        validate_choices(tok, val_str, ar.choices)?;
                        @field(out, field) = FromCliStr.parse_cli_str(val_str)
                            catch |reason| return .Err(.InvalidValue { flag: tok, raw: val_str, reason });
                        matched = true;
                    }
                }
            }
            if not matched {
                let base_key = flag_name.strip_prefix("no-") orelse flag_name;
                return .Err(.UnknownFlag { token: tok, suggestion: suggest_closest_token(base_key, KNOWN_FLAGS) });
            }
            idx += 1_usize;
            continue;
        }

        // [2] Multi-char short aliases (`-ng`, `-ng=val`) + POSIX single-char clusters (`-vvv`, `-j8`):
        if not passthrough_pos and bytes.len() >= 2_usize and bytes[0] == b'-' and not is_signed_number_token(tok) {
            let short_body = tok[1..];
            let (alias_head, alias_val) = if short_body.split_once("=") is .Some((key_part, val_part)) =>
                (key_part, .Some(val_part))
            else (short_body, .None);
            var alias_matched = false;

            comptime for field in FIELDS {
                comptime if field.get_attr[FlagAttr]() is .Some(fl) and not fl.short_alias.is_empty() {
                    if alias_head == fl.short_alias and alias_val is .None {
                        apply_bool_or_count_v2(&mut @field(out, field), true);
                        alias_matched = true;
                    }
                }
                comptime if field.get_attr[ArgAttr]() is .Some(ar) and not ar.short_alias.is_empty() {
                    if alias_head == ar.short_alias {
                        let val_str = if alias_val is .Some(val_slice) {
                            val_slice
                        } else if idx + 1_usize < raw_args.len()
                            and (not raw_args[idx + 1_usize].starts_with("-") or is_signed_number_token(raw_args[idx + 1_usize]))
                        {
                            idx += 1_usize;
                            raw_args[idx]
                        } else if ar.default_missing is .Some(fallback_lit) {
                            fallback_lit
                        } else {
                            return .Err(.MissingFlagValue { flag: tok, value_name: ar.value_name });
                        };

                        validate_choices(tok, val_str, ar.choices)?;
                        @field(out, field) = FromCliStr.parse_cli_str(val_str)
                            catch |reason| return .Err(.InvalidValue { flag: tok, raw: val_str, reason });
                        alias_matched = true;
                    }
                }
            }
            if alias_matched {
                idx += 1_usize;
                continue;
            }

            var cluster_i: usize = 1_usize;
            while cluster_i < bytes.len() {
                let ch = bytes[cluster_i] as char;
                var short_matched = false;

                comptime for field in FIELDS {
                    comptime if field.get_attr[FlagAttr]() is .Some(fl) and fl.short == .Some(ch) {
                        apply_bool_or_count_v2(&mut @field(out, field), true);
                        short_matched = true;
                    }
                    comptime if field.get_attr[ArgAttr]() is .Some(ar) and ar.short == .Some(ch) {
                        let rest = tok[cluster_i + 1_usize..];
                        let val_str = if not rest.is_empty() {
                            rest.strip_prefix("=") orelse rest
                        } else if idx + 1_usize < raw_args.len()
                            and (not raw_args[idx + 1_usize].starts_with("-") or is_signed_number_token(raw_args[idx + 1_usize]))
                        {
                            idx += 1_usize;
                            raw_args[idx]
                        } else if ar.default_missing is .Some(fallback_lit) {
                            fallback_lit
                        } else {
                            return .Err(.MissingFlagValue { flag: tok, value_name: ar.value_name });
                        };

                        validate_choices(tok, val_str, ar.choices)?;
                        @field(out, field) = FromCliStr.parse_cli_str(val_str)
                            catch |reason| return .Err(.InvalidValue { flag: tok, raw: val_str, reason });
                        short_matched = true;
                        cluster_i = bytes.len();
                    }
                }
                if not short_matched {
                    return .Err(.UnknownFlag { token: tok, suggestion: .None });
                }
                cluster_i += 1_usize;
            }
            idx += 1_usize;
            continue;
        }

        // [3] Positional argument dispatch:
        if not CMD_ATTR.intermixed { passthrough_pos = true; }
        var pos_matched = false;
        var slot_i: usize = 0_usize;
        comptime for field in FIELDS {
            comptime if field.get_attr[ArgAttr]() is .Some(ar) and ar.positional {
                if slot_i == pos_cursor {
                    validate_choices(ar.value_name, tok, ar.choices)?;
                    @field(out, field) = FromCliStr.parse_cli_str(tok)
                        catch |reason| return .Err(.InvalidValue { flag: ar.value_name, raw: tok, reason });
                    pos_matched = true;
                }
                slot_i += 1_usize;
            }
        }
        if not pos_matched {
            return .Err(.UnexpectedPositional { token: tok });
        }
        pos_cursor += 1_usize;
        idx += 1_usize;
    }
    .Ok(out)
}
```

---

### 3.6 Neri–Schneider (2023) EAF Civil Calendar, Cross-OS TZif / Win32 Local Offset, and RFC 3339 / RFC 9557 Codec (stdlib/cx/time.cx)

```cx
/# Reference Implementation: Neri–Schneider (2023) EAF Calendar, TZif/Win32 Offset & RFC 3339/9557

use cx.time.{
    Date, DateTime, DateTimeFormat, Time, TimeParseError,
    UtcOffset, Weekday, days_in_month,
};

// --------------------------------------- CONSTS ----------------------------------------

const ERA_SHIFT: u32  = 14_694_u32;
const RATA_SHIFT: u32 = 719_468_u32 + 146_097_u32 * ERA_SHIFT; // 2_147_468_786
const YEAR_SHIFT: u32 = 400_u32 * ERA_SHIFT;                   // 5_877_600

// -------------------------------------- INTERNALS --------------------------------------

@no_alloc @no_panic
fn parse_2digits(bytes: &[u8], off: usize, /) -> u8!TimeParseError {
    if off + 2_usize > bytes.len() { return .Err(.UnexpectedEof); }
    let d0 = bytes[off];
    let d1 = bytes[off + 1_usize];
    if d0 < b'0' or d0 > b'9' or d1 < b'0' or d1 > b'9' {
        return .Err(.InvalidSyntax);
    }
    .Ok((d0 - b'0') * 10_u8 + (d1 - b'0'))
}

@no_alloc @no_panic
fn write_2digits_ascii(buf: &mut [u8; 40], pos: &mut usize, val: u8, /) {
    buf[pos.*] = b'0' + (val / 10_u8);
    buf[pos.* + 1_usize] = b'0' + (val % 10_u8);
    pos.* += 2_usize;
}

/| Evaluates an RFC 8536 binary `TZif` v2/v3/v4 image (`raw_tzif`) at `unix_secs` (`0` heap allocs).
@no_alloc @no_panic
pub(pkg) fn resolve_tzif_offset_secs(raw_tzif: &[u8], unix_secs: i64, /) -> i32? {
    if raw_tzif.len() < 44_usize or raw_tzif[0..4] != b"TZif" { return .None; }
    let ver = raw_tzif[4];

    let v1_isut = raw_tzif.read_be_u32(20_usize)? as usize;
    let v1_isstd = raw_tzif.read_be_u32(24_usize)? as usize;
    let v1_leap = raw_tzif.read_be_u32(28_usize)? as usize;
    let v1_time = raw_tzif.read_be_u32(32_usize)? as usize;
    let v1_type = raw_tzif.read_be_u32(36_usize)? as usize;
    let v1_char = raw_tzif.read_be_u32(40_usize)? as usize;

    let v1_data_len = v1_time * 5_usize + v1_type * 6_usize + v1_char + v1_leap * 8_usize + v1_isstd + v1_isut;
    let hdr2_off = 44_usize + v1_data_len;

    if ver == 0_u8 or hdr2_off + 44_usize > raw_tzif.len() or raw_tzif.get_range(hdr2_off, hdr2_off + 4_usize) != .Some(b"TZif") {
        return .None;
    }
    let timecnt = raw_tzif.read_be_u32(hdr2_off + 32_usize)? as usize;
    let typecnt = raw_tzif.read_be_u32(hdr2_off + 36_usize)? as usize;
    if typecnt == 0_usize { return .None; }

    let trans_off = hdr2_off + 44_usize;
    let idx_off = trans_off + timecnt * 8_usize;
    let ttinfo_off = idx_off + timecnt;
    if ttinfo_off + typecnt * 6_usize > raw_tzif.len() { return .None; }

    if timecnt == 0_usize or unix_secs < (raw_tzif.read_be_u64(trans_off)? as i64) {
        return .Some(raw_tzif.read_be_u32(ttinfo_off)? as i32);
    }

    var lo: usize = 0_usize;
    var hi: usize = timecnt;
    while lo + 1_usize < hi {
        let mid = lo + (hi - lo) / 2_usize;
        let t_mid = raw_tzif.read_be_u64(trans_off + mid * 8_usize)? as i64;
        if t_mid <= unix_secs { lo = mid; } else { hi = mid; }
    }
    let type_idx = raw_tzif.get_copy(idx_off + lo)? as usize;
    if type_idx >= typecnt { return .None; }
    .Some(raw_tzif.read_be_u32(ttinfo_off + type_idx * 6_usize)? as i32)
}

/| Validates RFC 9557 (`IXDTF`) bracketed suffixes (`[Europe/Zurich]`, `[!u-ca=gregorian]`, …).
@no_alloc @no_panic
fn validate_rfc9557_suffixes(
    suffix: &[u8],
    stated_offset: UtcOffset,
    strict: bool,
    /,
) -> unit!TimeParseError {
    var pos: usize = 0_usize;
    var seen_tz_annotation = false;
    var seen_kv_tag = false;

    while pos < suffix.len() {
        if suffix[pos] != b'[' { return .Err(.InvalidIxdtfSuffix); }
        pos += 1_usize;
        let close_start = pos;
        while pos < suffix.len() and suffix[pos] != b']' { pos += 1_usize; }
        if pos >= suffix.len() or pos == close_start { return .Err(.InvalidIxdtfSuffix); }

        let raw_tag = suffix[close_start..pos];
        pos += 1_usize;

        let is_critical = raw_tag[0] == b'!';
        let body = if is_critical => raw_tag[1..] else raw_tag;
        if body.is_empty() { return .Err(.InvalidIxdtfSuffix); }

        var eq_pos: usize? = .None;
        for byte, k in body {
            if byte == b'=' { eq_pos = .Some(k); break; }
        }

        if eq_pos is .Some(eq_i) {
            seen_kv_tag = true;
            let key = body[0..eq_i];
            let val = body[eq_i + 1_usize..];
            if key.is_empty() or val.is_empty() { return .Err(.InvalidIxdtfSuffix); }
            for kb in key {
                if not ((kb >= b'a' and kb <= b'z') or (kb >= b'0' and kb <= b'9') or kb == b'-' or kb == b'_') {
                    return .Err(.InvalidIxdtfSuffix);
                }
            }
            if key == b"u-ca" {
                let is_iso_cal = (val == b"iso8601" or val == b"gregory" or val == b"gregorian");
                if not is_iso_cal and (is_critical or strict) {
                    return .Err(.CriticalExtensionRejected);
                }
            } else if is_critical {
                return .Err(.CriticalExtensionRejected);
            }
        } else {
            if seen_tz_annotation or seen_kv_tag { return .Err(.InvalidIxdtfSuffix); }
            seen_tz_annotation = true;
            if body[0] == b'+' or body[0] == b'-' {
                let sign: i8 = if body[0] == b'-' => -1_i8 else 1_i8;
                if body.len() != 6_usize or body[3] != b':' { return .Err(.InvalidIxdtfSuffix); }
                let hh = parse_2digits(body, 1_usize)?;
                let mm = parse_2digits(body, 4_usize)?;
                let tz_off = UtcOffset.from_hms(sign, hh, mm, 0_u8)?;
                if tz_off != stated_offset and (is_critical or strict) {
                    return .Err(.CriticalExtensionRejected);
                }
            } else if is_critical {
                return .Err(.CriticalExtensionRejected);
            }
        }
    }
    .Ok(())
}

// ------------------------------------- PUBLIC API --------------------------------------

impl Date {
    @no_alloc @no_panic @must_use
    pub comptime fn new(year: i32, month: u8, day: u8, /) -> Self!TimeParseError {
        if year < -32_767_i32 or year > 32_767_i32 { return .Err(.YearOverflow); }
        if month < 1_u8 or month > 12_u8 { return .Err(.MonthOutOfRange); }
        if day < 1_u8 or day > days_in_month(year, month) { return .Err(.DayOutOfRange); }
        .Ok(Self { year: year as i16, month, day })
    }

    /| Neri & Schneider (2023) EAF `to_date` (`epoch_days == 0` -> `1970-01-01`).
    @no_alloc @no_panic @must_use
    pub comptime fn from_epoch_days(epoch_days: i32, /) -> Self!TimeParseError {
        let shifted_n: u32 = (epoch_days as u32) +% RATA_SHIFT;
        let eras: u32 = shifted_n / 146_097_u32;
        let doe: u32 = shifted_n % 146_097_u32;

        let n_1: u32 = 4_u32 * doe + 3_u32;
        let century: u32 = n_1 / 146_097_u32;
        let n_c: u32 = (n_1 % 146_097_u32) / 4_u32;

        let n_2: u32 = 4_u32 * n_c + 3_u32;
        let p_2: u64 = 2_939_745_u64 * (n_2 as u64);
        let year_in_cen: u32 = (p_2 >> 32) as u32;
        let day_of_mar_yr: u32 = (((p_2 & 0xFFFF_FFFF_u64) as u32) / 2_939_745_u32) / 4_u32;
        let y_raw: u32 = 100_u32 * century + year_in_cen;

        let n_3: u32 = 2_141_u32 * day_of_mar_yr + 197_913_u32;
        let m_raw: u32 = n_3 >> 16;
        let d_raw: u32 = (n_3 & 0xFFFF_u32) / 2_141_u32;

        let jan_feb: u32 = (day_of_mar_yr >= 306_u32) as u32;
        let greg_year: i32 = ((y_raw + eras * 400_u32 + jan_feb) as i32) - (YEAR_SHIFT as i32);
        if greg_year < -32_767_i32 or greg_year > 32_767_i32 {
            return .Err(.YearOverflow);
        }
        let greg_month: u8 = (if jan_feb != 0_u32 => m_raw - 12_u32 else m_raw) as u8;
        let greg_day: u8 = (d_raw + 1_u32) as u8;

        .Ok(Self { year: greg_year as i16, month: greg_month, day: greg_day })
    }

    /| Neri & Schneider (2023) EAF `to_rata_die` (`1970-01-01` -> `0`).
    @no_alloc @no_panic @must_use
    pub comptime fn to_epoch_days(self) -> i32 {
        let jan_feb: u32 = (self.month <= 2_u8) as u32;
        let y_shifted: u32 = (((self.year as i32) as u32) +% YEAR_SHIFT) - jan_feb;
        let m_shifted: u32 = if jan_feb != 0_u32 => (self.month as u32) + 12_u32 else (self.month as u32);
        let d_zero: u32 = (self.day as u32) - 1_u32;
        let century: u32 = y_shifted / 100_u32;

        let y_star: u32 = 365_u32 * y_shifted + (y_shifted >> 2) - century + (century >> 2);
        let m_star: u32 = (979_u32 * m_shifted - 2_919_u32) >> 5;
        let n_total: u32 = y_star + m_star + d_zero;

        (n_total -% RATA_SHIFT) as i32
    }

    @no_alloc @no_panic @must_use
    pub comptime fn weekday(self) -> Weekday {
        let shifted_n: u32 = (self.to_epoch_days() as u32) +% RATA_SHIFT;
        (((shifted_n +% 2_u32) % 7_u32) + 1_u32) as Weekday
    }
}

impl UtcOffset {
    @no_alloc @no_panic @must_use
    pub comptime fn from_seconds(seconds: i32, /) -> Self!TimeParseError =>
        if seconds < -86_399_i32 or seconds > 86_399_i32 => .Err(.OffsetOutOfRange)
        else .Ok(Self { seconds });

    @no_alloc @no_panic @must_use
    pub comptime fn from_hms(sign: i8, hours: u8, minutes: u8, seconds: u8 = 0_u8, /) -> Self!TimeParseError {
        if hours > 23_u8 or minutes > 59_u8 or seconds > 59_u8 {
            return .Err(.OffsetOutOfRange);
        }
        let mag = (hours as i32) * 3_600_i32 + (minutes as i32) * 60_i32 + (seconds as i32);
        .Ok(Self { seconds: if sign < 0_i8 => -mag else mag })
    }

    @no_alloc @no_panic @must_use
    pub fn local_at_unix_secs(unix_secs: i64, /) -> Self {
        if cx.runtime.is_sim_context() {
            return Self.UTC;
        }
        @cfg(target.os == "windows") {
            return win32_local_offset_at(unix_secs);
        }
        @cfg(target.os != "windows" and target.arch != "wasm32") {
            return posix_local_offset_at(unix_secs);
        }
        Self.UTC
    }
}

impl DateTime {
    @no_alloc @no_panic @must_use
    pub fn parse_rfc3339(input: str, /, *, format: DateTimeFormat = .Rfc9557) -> Self!TimeParseError {
        let bytes = input.as_bytes();
        if bytes.len() < 16_usize { return .Err(.UnexpectedEof); }

        var pos: usize = 0_usize;
        var year_sign: i32 = 1_i32;
        if bytes[0] == b'-' or bytes[0] == b'+' {
            year_sign = if bytes[0] == b'-' => -1_i32 else 1_i32;
            pos = 1_usize;
        }
        let y_hi = parse_2digits(bytes, pos)? as i32;
        let y_lo = parse_2digits(bytes, pos + 2_usize)? as i32;
        pos += 4_usize;
        if pos >= bytes.len() or bytes[pos] != b'-' { return .Err(.InvalidSyntax); }
        pos += 1_usize;
        let month = parse_2digits(bytes, pos)?;
        pos += 2_usize;
        if pos >= bytes.len() or bytes[pos] != b'-' { return .Err(.InvalidSyntax); }
        pos += 1_usize;
        let day = parse_2digits(bytes, pos)?;
        pos += 2_usize;

        let date = Date.new(year_sign * (y_hi * 100_i32 + y_lo), month, day)?;

        if pos >= bytes.len() or not (bytes[pos] == b'T' or bytes[pos] == b't' or bytes[pos] == b' ') {
            return .Err(.InvalidSyntax);
        }
        pos += 1_usize;

        let hour = parse_2digits(bytes, pos)?;
        pos += 2_usize;
        if pos >= bytes.len() or bytes[pos] != b':' { return .Err(.InvalidSyntax); }
        pos += 1_usize;
        let minute = parse_2digits(bytes, pos)?;
        pos += 2_usize;

        var second: u8 = 0_u8;
        var nanosecond: u32 = 0_u32;
        if pos < bytes.len() and bytes[pos] == b':' {
            pos += 1_usize;
            second = parse_2digits(bytes, pos)?;
            pos += 2_usize;

            if pos < bytes.len() and (bytes[pos] == b'.' or bytes[pos] == b',') {
                pos += 1_usize;
                let frac_start = pos;
                var scale: u32 = 100_000_000_u32;
                while pos < bytes.len() and bytes[pos] >= b'0' and bytes[pos] <= b'9' {
                    if scale > 0_u32 {
                        nanosecond += ((bytes[pos] - b'0') as u32) * scale;
                        scale /= 10_u32;
                    }
                    pos += 1_usize;
                }
                if pos == frac_start { return .Err(.InvalidSyntax); }
            }
        } else if format != .TomlV1_1 {
            return .Err(.InvalidSyntax);
        }
        if hour > 23_u8 or minute > 59_u8 or second > 60_u8 {
            return .Err(.TimeOutOfRange);
        }

        if pos >= bytes.len() { return .Err(.UnexpectedEof); }
        let offset = if bytes[pos] == b'Z' or bytes[pos] == b'z' {
            pos += 1_usize;
            UtcOffset.UTC
        } else if bytes[pos] == b'+' or bytes[pos] == b'-' {
            let sign: i8 = if bytes[pos] == b'-' => -1_i8 else 1_i8;
            pos += 1_usize;
            let off_h = parse_2digits(bytes, pos)?;
            pos += 2_usize;
            if pos >= bytes.len() or bytes[pos] != b':' { return .Err(.InvalidSyntax); }
            pos += 1_usize;
            let off_m = parse_2digits(bytes, pos)?;
            pos += 2_usize;
            UtcOffset.from_hms(sign, off_h, off_m, 0_u8)?
        } else {
            return .Err(.InvalidSyntax);
        };

        if pos < bytes.len() {
            if format == .TomlV1_0 or format == .TomlV1_1 {
                return .Err(.InvalidSyntax);
            }
            validate_rfc9557_suffixes(bytes[pos..], offset, format == .Rfc9557Strict)?;
        }

        .Ok(Self { date, offset, time: Time { hour, minute, second, _pad: 0_u8, nanosecond } })
    }

    @no_alloc @no_panic
    pub fn format_rfc3339_into(self, buf: &mut [u8; 40], /, *, frac_digits: u8? = .None) -> str {
        var pos: usize = 0_usize;
        let yr = self.date.year as i32;
        let abs_yr: u32 = (if yr < 0_i32 => -yr else yr) as u32;
        if yr < 0_i32 {
            buf[pos] = b'-';
            pos += 1_usize;
        }
        write_2digits_ascii(buf, &mut pos, ((abs_yr / 100_u32) % 100_u32) as u8);
        write_2digits_ascii(buf, &mut pos, (abs_yr % 100_u32) as u8);
        buf[pos] = b'-'; pos += 1_usize;
        write_2digits_ascii(buf, &mut pos, self.date.month);
        buf[pos] = b'-'; pos += 1_usize;
        write_2digits_ascii(buf, &mut pos, self.date.day);
        buf[pos] = b'T'; pos += 1_usize;
        write_2digits_ascii(buf, &mut pos, self.time.hour);
        buf[pos] = b':'; pos += 1_usize;
        write_2digits_ascii(buf, &mut pos, self.time.minute);
        buf[pos] = b':'; pos += 1_usize;
        write_2digits_ascii(buf, &mut pos, self.time.second);

        let digits: u8 = if frac_digits is .Some(digits_req) =>
            (if digits_req > 9_u8 => 9_u8 else digits_req)
        else if self.time.nanosecond == 0_u32 => 0_u8
        else if self.time.nanosecond % 1_000_000_u32 == 0_u32 => 3_u8
        else if self.time.nanosecond % 1_000_u32 == 0_u32 => 6_u8
        else 9_u8;

        if digits > 0_u8 {
            buf[pos] = b'.';
            pos += 1_usize;
            var rem_ns = self.time.nanosecond;
            var ns_chars: [u8; 9] = [b'0'; 9];
            var k: usize = 9_usize;
            while k > 0_usize {
                k -= 1_usize;
                ns_chars[k] = b'0' + ((rem_ns % 10_u32) as u8);
                rem_ns /= 10_u32;
            }
            var d_i: usize = 0_usize;
            while d_i < (digits as usize) {
                buf[pos + d_i] = ns_chars[d_i];
                d_i += 1_usize;
            }
            pos += digits as usize;
        }

        if self.offset.seconds == 0_i32 {
            buf[pos] = b'Z';
            pos += 1_usize;
        } else {
            let abs_off = (if self.offset.seconds < 0_i32 => -self.offset.seconds else self.offset.seconds) as u32;
            buf[pos] = if self.offset.seconds < 0_i32 => b'-' else b'+';
            pos += 1_usize;
            write_2digits_ascii(buf, &mut pos, (abs_off / 3_600_u32) as u8);
            buf[pos] = b':';
            pos += 1_usize;
            write_2digits_ascii(buf, &mut pos, ((abs_off % 3_600_u32) / 60_u32) as u8);
        }
        unsafe { @str_from_utf8_unchecked(buf[0..pos]) }
    }
}
```

---

## 4. Deliverable 4: LSP documentColor Integration Note and < 10 KB wasm32 Tree-Shaking Verification Checklist

### 4.1 corex lsp textDocument/documentColor and colorPresentation Protocol Note

Because **`ADR-STD08-A`** expresses every hex and RGB color via statically resolved `cx.color` and `cx.ansi.S` constructor calls rather than untyped format strings, `corex lsp` (`stage0/src/lsp_server.zig` and `compiler/lsp_server.cx`, advertising `"colorProvider": true` in `ServerCapabilities`) serves `textDocument/documentColor` and `textDocument/colorPresentation` in `< 0.3 ms` per file by scanning `TypedAst` call nodes without invoking `MirVm`:

| Matched `DefId` Target in `TypedAst` | Extracted Argument Spans | `LSP Color` (`r, g, b, a` in `0.0..=1.0`) | `textDocument/colorPresentation` Picker Edit |
| :--- | :--- | :--- | :--- |
| `Rgba.hex(lit)`, `Color.hex(lit)`, `S.hex(lit)`, `S.BG.hex(lit)`, `Style.ul_hex(_, lit)` | Single string literal `Span` (`"#67F"`, `"#FF6070"`, `"#1E90FF80"`) | Decoded via `Rgba.parse_hex`; invalid literals skip swatch cleanly (leaving `MirVm` diagnostic intact) | Preserves original `#` / `0x` prefix and emits uppercase `"#RRGGBB"` (`alpha == 1.0`) or `"#RRGGBBAA"` (`alpha < 1.0`) |
| `Rgba.new(r, g, b[, a])`, `Color.rgb(r, g, b)`, `S.rgb(r, g, b)`, `S.BG.rgb(r, g, b)`, `Style.ul_rgb(_, r, g, b)` | Constant integer literal arguments `0..=255` across `CallArgs` span | `r / 255.0`, `g / 255.0`, `b / 255.0`, `a / 255.0` (`1.0` when `a` omitted) | Primary edit rewrites `(r, g, b)` arguments in place (`"255, 96, 112"`); secondary presentation offers `.hex("#FF6070")` |
| `Rgba.from_u24(0xRRGGBB)` | Hexadecimal integer literal `0x000000..=0xFFFFFF` | `((v >> 16) & 0xFF) / 255.0`, `((v >> 8) & 0xFF) / 255.0`, `(v & 0xFF) / 255.0`, `1.0` | Rewrites hex integer literal in place (`"0xFF6070_u32"`) |

Because `vscode-ext-corex` is a thin zero-dependency JSON-RPC 2.0 `stdio` client (`PLAN.md` Phase 10.5), advertising `colorProvider: true` in `corex lsp` activates native VS Code inline color-box gutter swatches and interactive HSB/RGB/Hex color pickers across every `.cx` theme, TUI, and CLI file with **zero TypeScript changes** in `../vscode-ext-corex`.

---

### 4.2 < 10 KB Freestanding wasm32 Tree-Shaking Verification Checklist

To guarantee that elevating `cx.cli` to v2 stays well below `PLAN.md` Phase 11.3 / 11.4's **`< 10 KB` (`< 10,240 B`) freestanding `wasm32`** budget, every `.rodata` table and subsystem across `cx.color`, `cx.ansi`, `cx.cli`, and `cx.time` compiles into its own `-ffunction-sections -fdata-sections` symbol unit for `wasm-ld --gc-sections --icf=safe --strip-all` dead-code elimination:

| Linked / Stripped Symbol Group (`--target=wasm32-unknown-freestanding --release`) | Modeled `argv`-Only `cx.cli` v2 Profile | Status & Linker Section Verification Rule |
| :--- | :---: | :--- |
| Wasm module header + type/export/memory sections | `148 B` | Verified via `wasm-objdump -h` (`0` Wasm `start` static initializers) |
| `cx.cli.parse_from_slice_v2` DFA (`-vvv`, `default_missing`, `-ng` aliases, clusters) | `1,420 B` | Monomorphized once per `@cli_command` struct; `0` heap allocs (`@no_alloc`) |
| `cx.cli.damerau_levenshtein_osa` (`195 B` stack rolling rows) + `FromCliStr` scalars | `1,040 B` | `460 B` stack OSA + `580 B` integer/bool/str parsers; `0` heap matrices |
| `comptime`-frozen `--help` & version `.rodata` blobs (typical 6-flag CLI) | `920 B` | `{cmd}` example highlighting executes 100% in `MirVm`, leaving `0 B` highlighter code in `.wasm` |
| `cx.cli.write_cli_error` + minimal `TermCaps` + `emit_sgr_transition` + `cx.io.Writer` (`8 B`) | `1,390 B` | `1,180 B` error/SGR writer + `210 B` concrete `8 B` `Writer` vtable (`0` generic `[W]` bloat) |
| `cx.color` Redmean `to_ansi256` (`0 B` `.rodata`) + `ANSI16_RGB_PALETTE` (`48 B` `.rodata`) | `390 B` | Pure integer Redmean math; `SRGB_TO_LINEAR_LUT` (`1,024 B`) is **unreferenced & stripped** |
| `SRGB_TO_LINEAR_LUT` (`1,024 B`), `Oklab`/`Oklch` float math, `apca_contrast` | **`0 B` (Stripped)** | Linked **only** when runtime `Oklab` gradients or runtime `auto_text_fg` are called (`comptime` badges fold in `MirVm`) |
| `WCWIDTH_TRIE` (`5,181 B`) & `GRAPHEME_TRIE` (`4,939 B` + `234 B` DFA) (`STD-01`) | **`0 B` (Stripped)** | Linked **only** when runtime `visible_width`, `write_banner`, `write_box`, or `ProgressBarGuard` are called |
| `ProgressBarGuard`, `ThrobberGuard`, `PROCESS_LIVE_SLOT`, `read_key`, `TZif` parser | **`0 B` (Stripped)** | `llvm-nm` drift guard asserts `0` symbols from interactive widgets/time in `argv`-only binaries |
| **Total Modeled `argv`-Only `cx.cli` v2 `.wasm` Binary** | **`5,308 B` (`5.18 KiB`)** | **Passes `< 10,240 B` (`10.0 KiB`) gate with `4,932 B` (`48.2%`) headroom** |

#### Phase 11.4 Mandatory Sign-Off Checklist

1.  **Compile-Time Layout & Token Invariant Gate (`drift_guard_test.zig`):** Assert `TokenKind` count == `127` (`0` delta from `DR-26`), `@size_of[cx.color.Color]() == 4`, `@size_of[cx.color.Rgba]() == 4`, `@size_of[cx.ansi.Style]() == 16`, `@size_of[cx.ansi.StyleStack]() == 132`, `@size_of[cx.time.Date]() == 4`, `@size_of[cx.time.Time]() == 8`, `@size_of[cx.time.UtcOffset]() == 4`, and `@size_of[cx.time.DateTime]() == 16`, plus zero colored emojis across all source, docstring, and snapshot files.
2.  **Perceptual Color, APCA & Scoped SGR Golden Suite (`tests/unit/{color,ansi}_test.cx`):** Verify APCA `0.0.98G-4g` test vectors (`#888` on `#FFF` == `+63.0565 ± 0.001`, `#def` on `#123` == `-93.0677 ± 0.001`), verify `Rgba.new(114, 116, 114).to_ansi256() == 243` (zero false green tinting), and verify nested `(S.BOLD | S.CYAN)(f"a {S.DIM("b")} c")` emits `\x1b[1;36ma \x1b[22;2mb\x1b[22;1m c\x1b[22;39m` (restoring outer `SGR 1` bold after inner `SGR 22` dim reset).
3.  **Interactive CLI v2, Multi-Char Collision & `--sim` Determinism Gate (`tests/compile_fail/cli/` & `tests/sim/`):** Verify `compile_fail` rejection when `-n`, `-g`, and `short_alias: "ng"` coexist on a `@cli_command` struct; verify tear-free `DECSET 2026` framing on interleaved `ProgressBarGuard` + `cx.io.println` calls; and run `corex test --sim --seed=0x5EED_CAFE` verifying deterministic `ThrobberGuard` frame progression and `UtcOffset.local_at_unix_secs` returning `UtcOffset.UTC`.
4.  **Neri–Schneider Exhaustive Calendar & Unified TOML v1.1.0 Gate (`tests/unit/time_test.cx`):** Sweep all `7,304,484` proleptic Gregorian days across `-9999-01-01..=9999-12-31` asserting `Date.from_epoch_days(d).to_epoch_days() == d`, run the RFC 3339 / RFC 9557 (`IXDTF` critical `!` flag) and official `toml-test` v1.1.0 datetime suites through `DateTime.parse_rfc3339`, and verify 4-tier `--diff-backends` parity (`Pre-Opt MirVm`, `Post-Opt MirVm`, `-ofmt=c`, `LLVM`) plus `< 10,240 B` freestanding `wasm32` binary size prior to opening `Phase 12.1`.
