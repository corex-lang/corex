# Unified Object Path and Filesystem Architecture, Non-Backtracking Glob and Traversal Engines, and High-Leverage Standard Library Batteries for CoreX (STD-09)

CoreX (`corex-lang/corex`, `.cx`) locks its single canonical object-path workflow, descriptor-relative filesystem traversal engines, and high-leverage non-I/O standard library batteries (**Phase 11.4f**, `STD-09`) ahead of the 19-sub-phase self-hosted compiler rewrite (`compiler/**/*.cx`, `Phase 12.1a`–`12.7b`). Synthesizing the evolution of Python `pathlib` from `PEP 428` (Python 3.4) through Python 3.12 (`Path.walk`, `walk_up=True`), Python 3.13 (`Path.from_uri`, `PurePath.full_match`), and Python 3.14 (`Path.info` metadata caching and `copy`/`move` consolidation) alongside systems designs in Rust (`std::path`, `camino`, `cap-std`, `globset`, `tempfile`, `imara-diff`), Swift (`swift-system` `FilePath`), C++17 (`std::filesystem::path`), Go (`io/fs`, Go 1.19 `exec.ErrDot`, Go 1.24 `os.Root`), and Nim (`std/paths`), five Architectural Decision Records (**`ADR-STD09-A`–`ADR-STD09-E`**) define CoreX v1.0's design at **`0` `TokenKind` delta** (`123 / 128` tokens preserved, `5` spare bits `123..127` in `16 B` `TokenSet128`). Upholding **One Canonical Way** (`AGENTS.md` §4), CoreX retires parallel raw-string `cx/fs` and `cx/env` path free functions (`fs.write_atomic("a/b", …)`, `fs.create_dir_all("a/b")`, `env.current_dir()`) and `[P: str | Path]` string overloads, consolidating all path construction and filesystem I/O onto **`16 B` `Copy` `Path`** (`8 B` on `wasm32`) and **`24 B` inline-SSO `PathBuf`** (`<= 23 B` paths stored inline with zero heap allocation) via `@constructor pub fn Path(…)` and a sealed nominal **`/` and `/=` segment-joining seam** (`(Path(dir) / sub / "sast.cx").read_text()?`).

To preserve CoreX's `< 10 KB` freestanding WebAssembly ceiling and `DR-17` zero-annotation supply-chain capability inference, Tier-2 `stdlib/cx/path.cx` carries **`0` OS capabilities (`EffectCapabilityMask = PURE = 0x0000`)** – housing cross-OS `/` joining, traversal-jailed `join_beneath`, zero-allocation lexical dissection, and a two-level **Russ Cox linear-time `O(|P| + |S|)` non-backtracking glob engine** – while Tier-3 `stdlib/cx/fs.cx` re-exports `cx/path` and attaches `@std_cap_boundary(fs)` / `env` methods via package-coherent `impl Path | PathBuf` blocks. On the OS boundary, `STD-09` specifies an iterative descriptor-relative `path.walk(…)` caching kernel directory-entry types in a `16 B` `PathInfo` struct (`0` extra `lstat` syscalls), a `CVE-2022-21658`-hardened `path.remove_tree()` that distinguishes Windows name-surrogate links (`IsReparseTagNameSurrogate`) from OneDrive and ProjFS reparse folders, `PATHEXT`- and `CVE-2024-24576`-hardened `Path.which`, and `--sim`-deterministic `@linear` `TempDir` and `TempFile` sandboxes. Complementing filesystem ergonomics, a first-principles audit of Python's non-I/O standard library selects three compact Tier-2 `PURE` modules – **`cx/diff`** (Histogram + linear-space Myers `O(ND)` unified diffing), **`cx/encoding`** (`0 B`-LUT constant-time RFC 4648 Hex and canonical §3.5 Base64), and **`cx/uri`** (zero-copy RFC 3986 URI parsing and RFC 8089 / LSP 3.17 `file://` ↔ `Path` conversion) – plus surgical `cx/str` (`partition`, `rpartition`, `dedent`, `indent`) and `cx/col` (`chunk_by`, `dedup_by`, `binary_search_by_key`, `zip`, `Map.increment_count`) primitives, rejecting GC-heavy or duplicate combinators.

---

## 1. Cross-Language Analysis and Architectural Decision Records (ADR-STD09-A–ADR-STD09-E)

The master table below maps `ADR-STD09-A` through `ADR-STD09-E` to their rejected legacy compromises, locked CoreX v1.0 canonical specifications, token/memory footprints, and verification invariants.

| ADR ID | Governed Subsystem | Rejected Precedents & Legacy Compromises | Locked CoreX v1.0 Canonical Design (`STD-09`) | Footprint & `TokenKind` Impact | Security, `--sim` & `wasm32` Invariants |
| :--- | :--- | :--- | :--- | :---: | :--- |
| **`ADR-STD09-A`** | Unified `Path` / `PathBuf`, `/` & `/=` Joining & `PURE`/`FS` Layering | Parallel `fs.read_to_string(str)` + `Path` APIs (Rust/Python split); verbose `.join()` / `.appending()` chains; Rust `C:\foo` + `C:bar` → `C:bar` drop surprise; dual `Path` vs. `Utf8Path` ecosystem split | **`@constructor Path("a") / "b" / "c.cx"`** + `buf /= "c.cx"`; **`0` raw-`str` `cx/fs` duplicates**; **`16 B` `Path`** + **`24 B` SSO `PathBuf`** (UTF-8 Unix/WASI, lossless WTF-8 Win32); Tier-2 `cx/path` (`PURE`) + Tier-3 `cx/fs` `impl Path \| PathBuf` | **`0` new tokens** (`123 / 128`); `159` chars / `4` sites (`-20.1%` vs. Rust); `<= 23 B` inline (`0` heap allocs) | `use cx/path` mounts `0` bytes of `cx/fs` (`DR-30` VFS); `join_beneath` blocks `..` / root escapes (`CWE-22`) |
| **`ADR-STD09-B`** | Linear-Time Glob, TOCTOU-Safe `walk` / `remove_tree`, `Path.which` & `TempDir` | Regex/recursive backtracking globs (`fnmatch`); string-path `rmtree` (`CVE-2022-21658`); treating OneDrive `REPARSE_POINT` as symlink (`dart#64535`); Windows CWD/`PATHEXT` batch hijack; `OWNER RIGHTS` `0o700` Win32 ACL | **2-level Russ Cox `O(\|P\|+\|S\|)` glob** + pre-`openat` `**` subtree pruner; iterative fd-relative **`walk`** (`16 B` `PathInfo`) & **`remove_tree`** (`IsReparseTagNameSurrogate`); hardened **`Path.which`**; **`@linear` `TempDir` & `TempFile`** | **`64 B` `CompiledGlob`** (`0` heap); `32 B` `TempDir` / `TempFile`; bounded `SmallVec` walk stack | `O_NOFOLLOW \| O_NONBLOCK` (`ELOOP`/`EMLINK`/`EFTYPE`); `Context.rng` + `SimVfs` (`0` host test paths) |
| **`ADR-STD09-C`** | High-Leverage Python-Stdlib Batteries (`diff`, `str`, `col`, `encoding`, `uri`) | Quadratic `difflib.SequenceMatcher`; duplicate `textwrap.wrap` (clashes with `cx/ansi`); `enumerate` (clashes with `for x, i`); separate `Counter`; `urlparse` `;params` bug; malleable Base64 | **`cx/diff`** (Histogram + linear-space Myers + indent slider); **`cx/str`** `partition`/`dedent`/`indent`; **`cx/col`** `chunk_by`/`dedup_by`/`binary_search_by_key`/`zip`/`increment_count`; **`cx/encoding`** (CT Hex/Base64 §3.5); **`cx/uri`** (RFC 3986 + 8089) | **`0 B` `.rodata`** in `encoding` (branchless CT); **`48 B` zero-copy `Uri`**; `16 B` `DiffOp` | Rejects `TR==` pad-bit malleability, `CVE-2025-0938` IPv6 URI spoofing, and `%00`/`%2F`/`%5C` file-URI smuggling |
| **`ADR-STD09-D`** | Sealed Nominal `/` & `/=` Compiler Seam | Arbitrary C++/Python user operator overloading (`trait Div`); allocating intermediate `PathBuf`s on 4-segment `a / b / c / d` chains | **Sealed `TypeChecker` + `HIR` `.slash` / `.slash_eq` hook** on `cx/path.{Path, PathBuf}` (`~38` LOC, matching `STD-08` `.pipe`/`.call`), folding rvalue `own PathBuf / seg` in place | **`0` `TokenKind` delta**; **`0` parser changes** (uses Pratt `(24, 25)` `/` & `Stmt` `/=`) | Emits actionable `E0405` hint on `"a" / "b"` (`str / str`) guiding users to `Path("a") / "b"` |
| **`ADR-STD09-E`** | `Phase 11.4f` Stdlib Migration & `Phase 12` Compiler Dogfooding | Pre-`v0.0.1` `UR-*` upgrade rules or `@deprecated` shims (`AGENTS.md` §2 ban); bespoke compiler-only diff, hex, URI, or path-string helpers | Direct in-tree migration of `stdlib/cx/{path,fs,env,process,ansi,crypto,time,test}.cx` (`Phase 11.4f`) + full dogfooding across all `19` `Phase 12.1a`–`12.7b` sub-phases | Eliminates **`~1,750` projected LOC** across non-I/O helpers + **`~450` projected LOC** of manual path building | `0` host-path dependencies in `corex test`; `stage2 === stage3` SHA-256 bootstrap parity |

---

### 1.1 Cross-Language Postmortems on Object Paths vs. Raw-String Filesystem APIs

Across mainstream and systems languages, shipping raw-string filesystem functions alongside object paths – such as Python's `os.path` + `shutil` + `glob` alongside `pathlib`, Go's `filepath.Join` + `os.ReadFile`, or Rust's `std::fs::read_to_string("a/b")` accepting raw `&str` via `AsRef<Path>` alongside `Path::new("a").join("b")` – creates permanent API duplication and cross-platform hazards. In Python, `PEP 428` introduced `pathlib` in Python 3.4 to replace squished `os.path` functions (`basename`, `splitext`) with structured objects and `/` segment joining, yet developers still had to fall back to `os.walk`, `os.path.relpath`, `glob`, and `shutil` for tree operations. Closing those gaps required a multi-release convergence effort: Python 3.12 added `Path.walk()` and `Path.relative_to(…, walk_up=True)`; Python 3.13 added `Path.from_uri()`, `PurePath.full_match()`, and fixed `Path.glob("dir/**")` so trailing `**` yields files as well as directories; and Python 3.14 added `Path.copy()`, `copy_into()`, `move()`, `move_into()`, cached directory-scan file types on `Path.info` (`PathInfo`) to avoid redundant `stat` syscalls during `iterdir()` and `walk()`, and deprecated `PurePath.as_uri()` because `os.fsencode()` relies on impure host locale state. Even after Python 3.14, three human-factors and performance pitfalls remain: keeping `os.path` and `shutil` next to `70+` `Path` attributes and methods splits codebase conventions; materializing heap `Path` objects per entry slowed a 400,000-file walk benchmark reported in LWN from `0.91 s` (string-returning `os.walk()`) to `2.22 s`, while `x in y.parents` exhibits quadratic `O(D^2)` path-construction complexity over depth `D`; and appending a secondary suffix (`"corex.lock"` → `"corex.lock.tmp"`) still requires `p.with_name(p.name + ".tmp")`.

Systems standard libraries carry symmetrical compromises. In **Rust**, `std::path::Path` and `PathBuf` avoid garbage collection, but lacking `/` joining forces verbose `Path::new(dir).join(sub).join("mod.rs")` chains (`199` total characters across four representative compiler I/O call sites versus `159` in CoreX), encouraging developers to pass `format!("{dir}/{sub}/mod.rs")` into `fs::read_to_string` – which silently resolves from `/` if `dir` is empty and corrupts Windows `\\?\` extended-length paths. Furthermore, because Rust `Path` exposes `&OsStr` rather than `&str`, cross-platform build tools and language servers repeatedly hit `.to_str().unwrap()` friction ("the makefile problem"), motivating the `camino` crate (`Utf8Path` / `Utf8PathBuf`) and splitting Rust ecosystems across four path types. On Windows, `PathBuf::push` also diverges from Win32, Python `PureWindowsPath`, and C++17 `std::filesystem::path`: pushing drive-relative `"C:bar"` onto `"C:\\foo"` discards `\\foo` and replaces the buffer with `"C:bar"`. **Swift** similarly divided its ecosystem between `Foundation.URL` (`346` characters across the same four call sites) and `swift-system`'s `FilePath`, although `FilePath` validated two first-principles rules: stripping redundant trailing separators upon construction so `/foo/bar` and `/foo/bar/` compare and hash identically, and separating root-replacing `push` from traversal-jailed `lexicallyResolving`. **C++17** (`std::filesystem::path`) and **Nim 2.0** (`std/paths`, `Path = distinct string`) confirm the clarity of infix `/` and `/=`, yet C++17 eagerly heap-allocates `std::wstring` on Windows and Nim's `==` and `hash` toggle case-sensitivity by host OS (`nim#23663`), causing path hash sets to behave differently across platforms.

> **Visual – Unified Path / Segment Joining Cuts Call-Site Boilerplate While Keeping Short Paths on the Stack:** Top: Cumulative character count across four representative compiler filesystem call sites (reading a UTF-8 module nested two directories deep, appending an extension and writing atomically, creating parent cache directories, and swapping an object suffix). CoreX pairs concise nominal Path construction with sealed / joining and direct Path I/O methods. Bottom: Exact 64-bit stack sizes of CoreX's canonical path and sandbox types; paths up to 23 UTF-8/WTF-8 bytes reside entirely inline inside PathBuf with zero heap allocation.

---

### 1.2 ADR-STD09-A: One Canonical Path and PathBuf Workflow, Cross-OS Join Algebra, and PURE vs. FS Layering

**Decision (`ADR-STD09-A`):** CoreX establishes **one dedicated `Path` / `PathBuf` workflow** across `cx/path` and `cx/fs`, retiring all parallel raw-string free functions in `cx/fs` and `cx/env` as well as `[P: str | Path]` string overloads on filesystem descriptors. Using `DR-22` `SE-22`'s `@constructor` mechanism, `stdlib/cx/path.cx` declares `@constructor pub fn Path[S: str | &[u8] | Path | &PathBuf](source: S, /): Path`, enabling concise value construction `Path("src") / "mir" / "sast.cx"` while keeping `Path` as the `16 B` (`8 B` on `wasm32`) `Copy` slice type in function signatures. Because `PathBuf` reuses `STD-01`'s Little-Endian `24 B` inline-SSO layout (`0..=23 B` inline when bit 7 of `raw_bytes[23]` is `0`, `AllocatorHandle` in bytes `8..15`, `byte[23] == 0x7F` niche so `sizeof(PathBuf?) == 24 B`), common relative paths (`"src/mir/sast.cx"`, `"corex.toml"`) incur **zero heap allocations**, while hot compiler loops can pass `&mut Arena` via `join_in` or `PathBuf.in_arena` for `0`-instruction `TrivialDrop` cleanup. Rather than splitting the ecosystem between `Path` and `camino::Utf8Path`, `Path` stores UTF-8 (or raw POSIX dentry bytes) on Unix/WASI and **well-formed WTF-8** on Windows: every valid UTF-8 `str` views as `Path` in zero instructions, `Display` renders valid UTF-8 paths directly without `.display()`, and non-UTF-8 Unix bytes or unpaired NTFS `WCHAR` surrogates still round-trip losslessly across OS syscalls.

Decoupling Tier-2 `stdlib/cx/path.cx` (`EffectCapabilityMask = PURE = 0x0000`) from Tier-3 `stdlib/cx/fs.cx` (`FS`) exploits two finalized CoreX language invariants without introducing a separate `PurePath` class hierarchy. First, under `DR-30`'s import-driven `O(1)` `VfsSourceMap` discovery, freestanding `wasm32` modules and pure compiler passes that write `use cx/path.{Path, PathBuf};` **never mount or parse `stdlib/cx/fs.cx`**, guaranteeing zero OS syscall linkage. Second, `stdlib/cx/fs.cx` re-exports `pub use ./path.{…};` and attaches OS-touching methods (`read_text`, `write_atomic`, `mkdir`, `walk`, `which`) directly via `DR-26` `ADR-26B` closed multi-target `impl Path | PathBuf` blocks – legal under CoreX orphan coherence because `cx/path` and `cx/fs` reside inside the same standard library package (`PackageId.std_lib == 1`). Auditing every free function and `[P: str | Path]` entry point in `STD-02` (`cx/fs`, `cx/path`, and `cx/env`) yields a 100% deduplicated surface:

| `STD-02` Legacy Free Function / `[P: str \| Path]` API | `STD-09` Unified Canonical `Path` / `PathBuf` Replacement | Deduplication & `SW-034` Kwargs Consolidation Gain |
| :--- | :--- | :--- |
| `fs.load_file_thresholded(arena, path, …)` | `path.load_thresholded(arena, *, threshold, nul_sentinel)` | Eliminates `[P: str \| Path]` overload; keeps `16 KiB` `Arena`/`Mmap` split. |
| `fs.write_atomic(dst_path, bytes, *, perms, durability)` | `path.write_atomic(data, *, perms, durability)` | Accepts `[D: str \| &[u8]]` directly on `Path \| PathBuf`. |
| `fs.publish_staged_atomic(tmp, dst, *, durability)` | `temp_file.persist_to(dst, *, durability)` / `StagedAtomicFile.create(dst: Path)` | Ties staged atomic publishing to `@linear` handles (`E0304` leak-proof). |
| `fs.materialize_file(src, dst, *, policy, overwrite)` | `src.copy_to(dst, *, options: CopyOptions)` (+ `src.copy_tree_to(dst)`) | Unifies single-file 3-tier CoW materialization with recursive tree copying. |
| `fs.resolve_path(p)` / `resolve_path_in(arena, p)` | `path.resolve_path()` / `path.resolve_path_in(arena)` | Preserves `AGENTS.md` §6 canonical naming directly on `Path \| PathBuf`. |
| `fs.resolve_or_create_path(p, *, kind, perms)` | `path.resolve_or_create_path(*, kind, perms)` | Preserves `AGENTS.md` §6 canonical naming with keyword defaults. |
| `fs.metadata(p)` + `fs.symlink_metadata(p)` | `path.metadata(*, follow_symlinks: bool = true)` | Consolidates 2 functions into 1 via `follow_symlinks` (`SW-034`). |
| `fs.create_dir_all(p, *, perms)` | `path.mkdir(*, parents: bool = false, exist_ok: bool = true, perms)` | Consolidates `mkdir` and `create_dir_all` (`parents: true`). |
| `fs.remove_file(p)` / `fs.remove_dir_all(p)` | `path.unlink(*, missing_ok: bool = false)` / `path.remove_tree(*, missing_ok)` | Adds `missing_ok` idempotency and enforces `CVE-2022-21658` fd-pinning. |
| `File.open[P: str \| Path]` / `create` / `open_with` | `path.open(*, options: OpenOptions)` / `path.create(*, perms)` | Retires raw-`str` `File.open("a/b")` & merges `open` + `open_with` (`SW-034`). |
| `Dir.open[P: str \| Path]` / `FileLock.acquire[P]` / `watch[P]` | `path.open_dir()` / `path.lock(*, mode, nonblocking)` / `watcher.watch(path: Path)` | Requires typed `Path` on all ambient authority boundaries (`cap-std` discipline). |
| `env.{current_dir, set_current_dir, current_exe, home_dir, cache_dir, config_dir, data_local_dir, temp_dir}` | `Path.{cwd, set_cwd, current_exe, home, cache_dir, config_dir, data_local_dir, temp_dir}` | Leaves `cx/env` strictly focused on environment variables, `argv`, and `process_id()`. |

Cross-OS algebraic semantics for `lhs / rhs` (`Path.join`) and `buf /= rhs` (`PathBuf.push`) normalize redundant trailing non-root separators on storage (`"foo/" / "bar/"` → `"foo/bar"` on POSIX, `"foo\\bar"` on Windows, ensuring byte-exact `==` and `Hash` as in `swift-system` `FilePath`) while matching Python `PureWindowsPath` and C++17 `std::filesystem::path::operator/=` across all 17 Windows prefix combinations:

| `lhs` Shape | `rhs` Shape | `lhs / rhs` Result | Exact Cross-OS Algebraic Rule & Security Rationale |
| :--- | :--- | :--- | :--- |
| Any `p` / `""` | `""` / Any `q` | `normalize_sep(p)` / `normalize_sep(q)` | Empty operand is the algebraic identity; strips trailing non-root separators. |
| POSIX `"/tmp/a"` | `"/etc/hosts"` | `"/etc/hosts"` | Rooted POSIX `rhs` replaces `lhs` (`PEP 428`, C++17 `operator/`, Rust `join`). |
| Win32 `"C:\\foo"` | `"D:\\bar"`, `"C:\\bar"`, or `"\\\\srv\\sh\\b"` | `"D:\\bar"` / `"C:\\bar"` / `"\\\\srv\\sh\\b"` | Fully absolute `rhs` (`prefix.is_some() and has_root`) replaces `lhs` completely. |
| Win32 `"C:\\foo"` or `"C:foo"` | `"C:bar"` *(same drive, no root)* | **`"C:\\foo\\bar"`** or **`"C:foo\\bar"`** | **Fixes Rust's `PathBuf::push` drop surprise:** same-drive relative `rhs` appends to `lhs` (matching C++17 `operator/=` and Python `PureWindowsPath`). |
| Win32 `"C:\\foo"` | `"D:bar"` *(different drive, no root)* | `"D:bar"` | Distinct drive prefix without root replaces `lhs`. |
| Win32 `"C:\\foo"` or `"\\\\srv\\sh\\a"` | `"\\bar"` or `"/bar"` *(root, no prefix)* | **`"C:\\bar"`** or **`"\\\\srv\\sh\\bar"`** | Root-only `rhs` retains `lhs`'s drive or UNC share prefix and replaces the relative tail. |
| Win32 `"\\\\?\\C:\\foo"` | `"bar/baz/../qux"` | **`"\\\\?\\C:\\foo\\bar\\qux"`** | Verbatim `\\?\` `lhs` converts `/` → `\` and folds `.` and `..` lexically so the Win32 NT kernel accepts the path. |
| `base.join_beneath(sub)` | `"../../.ssh"`, `"/etc"`, or `"CON.txt"` | **`.None`** *(rejected!)* | Dedicated `PURE` `CWE-22` guard (modeling Swift `lexicallyResolving` & Go `IsLocal`): rejects any root, prefix, Windows DOS device stem, or `..` escaping `base`. |

Similarly, all `PURE` lexical dissection queries slice the underlying UTF-8/WTF-8 buffer in `O(1)` or `O(name_len)` with **zero heap allocations**, resolving dotfile, multi-dot archive (`Rust #86319` `file_prefix`), and root/empty edge cases consistently:

| Input `Path` | `name_bytes()` | `stem_bytes()` | `stem_prefix_bytes()` | `suffix()` (`str`) | `suffixes()` (`SuffixesIter`) | `parent()` (`Path?`) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `"src/mir/sast.cx"` | `"sast.cx"` | `"sast"` | `"sast"` | `".cx"` | `[".cx"]` | `.Some("src/mir")` |
| `"archive.tar.zst"` | `"archive.tar.zst"` | `"archive.tar"` | `"archive"` | `".zst"` | `[".tar", ".zst"]` | `.Some("")` |
| `".gitignore"` | `".gitignore"` | `".gitignore"` | `".gitignore"` | `""` | `[]` | `.Some("")` |
| `".bashrc.bak"` | `".bashrc.bak"` | `".bashrc"` | `".bashrc"` | `".bak"` | `[".bak"]` | `.Some("")` |
| `"dir/"` *(norm `"dir"`)* | `"dir"` | `"dir"` | `"dir"` | `""` | `[]` | `.Some("")` |
| `"/"` or `"C:\\"` | `""` | `""` | `""` | `""` | `[]` | `.None` |
| `""` / `"."` / `".."` | `""` / `""` / `".."` | `""` / `""` / `".."` | `""` / `""` / `".."` | `""` | `[]` | `.None` / `.None` / `.Some("")` |

Returning `suffix(): str` with its leading dot (`".cx"`, or `""` when absent) allows direct `match p.suffix()` dispatch while `p.with_suffix(".o")` accepts either `".o"` or `"o"` (avoiding Python's `ValueError` and Rust's `"foo..o"` pitfall), `p.with_added_suffix(".tmp")` appends secondary extensions cleanly, `p.ancestors()` yields zero-copy parent slices in `O(1)` per step (eliminating Python's `O(D^2)` `parents` overhead), and `p.relative_to(base, *, walk_up: bool = false)` unifies strict prefix stripping with sibling `../` computation.

---

### 1.3 ADR-STD09-B: Non-Backtracking Globbing, TOCTOU-Safe Traversal and Tree Ops, Hardened Path.which, and @linear TempDir

**Decision (`ADR-STD09-B`):** CoreX bans regex-translated and recursive-backtracking globs (`AGENTS.md` §2), pairing a **two-level Russ Cox linear-time non-backtracking glob engine** and pre-`openat` `**` directory pruner with iterative descriptor-relative `walk` (`16 B` `PathInfo`) and `remove_tree` (`IsReparseTagNameSurrogate`), `BatBadBut`- and `ErrDot`-hardened `Path.which`, and `@linear` `Context.rng`-backed `TempDir` and `TempFile` sandboxes.

In *"Glob Matching Can Be Simple And Fast Too"* (2017), Russ Cox benchmarked matching `(a*)^n b` against `a^100` on a 3.5 GHz Intel Xeon E5-1650 v3 workstation: naive recursive backtracking took `7.19 minutes` (`431,400 ms`) at `n = 8` stars (`O(N^E)` complexity), whereas a linear-time engine finished in `1.56 ms` – `276,538x` faster. Python's `fnmatch` / `glob` instead translates globs into backtracking regular expressions. CoreX implements Cox's two-backup-index automaton across **two non-backtracking levels** in `@no_alloc @no_panic` Tier-2 `cx/path`: at Level 1 (intra-segment), `match_segment_cox` matches `*` (never crossing `/` or `\`), `?` (one UTF-8 scalar or raw byte), `[abc]` / `[a-z]` / `[!a-z]` / `[^a-z]` character classes, and `\x` escapes using four `usize` cursors (`px`, `nx`, `next_px`, `next_nx`), guaranteeing `<= |P_seg| + 2|S_seg|` steps (`201` steps on `(a*)^8 b` vs. `a^100`) because any subsequent `*` strictly subsumes earlier `*` restart choices. At Level 2 (inter-segment), patterns use `/` on all platforms (avoiding Windows `root.join("*.cx")` `\*` escape confusion documented in `ferralk`) and match whole-component `**` across zero or more segments using segment backup indices `(pi, ni, next_pi, next_ni)` so patterns with multiple `**` wildcards (`a/**/b/**/c.cx`) remain strictly linear and zero-recursion. During `path.glob(pattern)`, `CompiledGlob` jumps directly to any leading literal prefix directory (`"src/mir"` in `"src/mir/**/*.cx"`) and calls `can_descend_dir(rel_dir)` *before* `openat`, pruning mismatched prefixes (`tests/` vs. `src/**`) and over-deep subtrees (`src/mir/sast/` under `src/mir/*.cx`) with **zero `openat`/`readdir` syscalls** while matching both files and directories on trailing `**` (and directories only on trailing `**/`).

> **Visual – Linear-Time Non-Backtracking Globs and PathInfo Caching Eliminate Exponential Stalls and Extra Stats:** Top: Execution time matching adversarial pattern (a*)^8 b against a 100-character 'a' string (Russ Cox Xeon E5-1650 v3 benchmark); CoreX's two-backup-index automaton executes in 201 bounded loop steps with zero heap allocation. Bottom: Extra per-entry stat/lstat system calls issued when walking and filtering a 400,000-file repository; caching kernel dirent file-type hints in a 16-byte Copy PathInfo struct reduces extra per-entry metadata syscalls to zero.

For directory traversal (`path.walk`) and recursive deletion (`path.remove_tree`), CoreX eliminates both unbounded call-stack recursion and string-path TOCTOU races (`CVE-2022-21658`, where pre-1.58.1 Rust `std::fs::remove_dir_all` checked `lstat` by path and could follow a concurrently swapped symlink outside the target subtree, and `shutil.rmtree` on platforms lacking `dir_fd` support). `WalkIter` maintains an explicit `SmallVec[WalkFrame, 16]` stack of pinned directory descriptors bounded by `max_depth: usize? = .None` (enforcing a hard ceiling of `MAX_WALK_DEPTH = 512` when `.None` per `AGENTS.md` §2) and populates a `16 B` `Copy` `PathInfo` struct directly from kernel `getdents64` `d_type`, Darwin `dirent.d_type`, Win32 `FileIdBothDirectoryInfo` attributes + reparse tags, or WASI `fd_readdir`, reducing extra per-entry `lstat` calls on modern filesystems (`ext4`, `APFS`, `btrfs`, `NTFS`, `ReFS`; falling back to `fstatat(AT_SYMLINK_NOFOLLOW)` only when `DT_UNKNOWN` is returned on legacy XFS/NFS) to **zero**. Every child directory opens strictly relative to its pinned parent handle using `openat(parent_fd, child_name, O_RDONLY | O_DIRECTORY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK)` on POSIX: `O_NONBLOCK` prevents a FIFO planted at a moved-aside name from blocking `openat` forever, while `O_NOFOLLOW` normalizes `ELOOP` (Linux, macOS, OpenBSD), `EMLINK` (FreeBSD 14.2), and `EFTYPE` (NetBSD 10.0) into symlink detection. When `follow_symlinks: true` is opted into on `walk`, `WalkIter` tracks active ancestor `(dev_id, inode_or_file_id)` pairs on the frame stack and reports `.FilesystemLoop` on cycles. On Windows, `walk` and `remove_tree` avoid the bug documented in `dart-lang/sdk#64535` – where treating every `FILE_ATTRIBUTE_REPARSE_POINT` directory as a symlink caused `ERROR_DIR_NOT_EMPTY` inside OneDrive (`IO_REPARSE_TAG_CLOUD = 0x9000001A`) and ProjFS (`IO_REPARSE_TAG_PROJFS = 0x9000001C`) folders – by testing Microsoft's **`IsReparseTagNameSurrogate(tag)` (`(tag & 0x2000_0000) != 0`)**: name-surrogate links (`IO_REPARSE_TAG_SYMLINK`, `IO_REPARSE_TAG_MOUNT_POINT` junctions) are unlinked in place without descending, whereas non-surrogate cloud/ProjFS directories are traversed and emptied normally via `FILE_DISPOSITION_INFORMATION_EX` (`POSIX_SEMANTICS`).

> **Visual – Descriptor-Pinned Traversal Blocks Symlink and Junction Escapes Without Breaking Cloud Folders:** Every traversal step inside walk and remove_tree resolves single-component names directly against a held parent directory descriptor rather than re-evaluating string paths. On POSIX, O_NOFOLLOW and O_NONBLOCK prevent symlink escapes and FIFO hangs; on Windows, checking the Name Surrogate bit distinguishes untrusted junctions and symlinks (unlinked in place without descent) from OneDrive and ProjFS reparse directories (traversed normally).

Cross-platform executable discovery (`Path.which`) and temporary sandboxes (`TempDir` and `TempFile`) incorporate four critical OS security lessons. In `Path.which`, commands containing an explicit path separator (`./tool`, `bin/tool`, `C:\llvm\bin\clang.exe`) are probed directly without scanning `$PATH`; bare command names scan `$PATH` while refusing implicit Windows current-directory resolution and skipping `.` or empty `""` `$PATH` entries unless `allow_cwd_in_path: true` is passed (mitigating `CVE-2022-29804` and matching Go 1.19's `os/exec.ErrDot` defense). On POSIX, `Path.which` pairs `faccessat(AT_FDCWD, candidate, X_OK, AT_EACCESS)` with `S_ISREG(mode) and (mode & 0o111) != 0` because `access(X_OK)` alone succeeds on non-executable `0o644` files when running as `uid == 0` (`root`). On Windows, `Path.which` ignores empty `;` entries in `PATHEXT` (`bpo-40592`), tests a direct un-appended match *if and only if* `cmd` already ends with an allowed `PATHEXT` extension (`gh-127035`), and defaults to `allow_scripts_on_windows: false` (`.EXE;.COM` only) so passing `Path.which("lld")` into `cx/process.Command.new` cannot resolve to a `.bat`/`.cmd` shim vulnerable to `CVE-2024-24576` (`BatBadBut`), while callers explicitly seeking npm shims (`npx.cmd`) pass `allow_scripts_on_windows: true`. Finally, `TempDir` (`32 B`) and `TempFile` (`32 B`) are `@linear` structs holding both their `24 B` `PathBuf` and an open `Dir` or `File` handle – eliminating Linux `systemd-tmpfiles-clean` path-reopen races and enabling capability-scoped `tmp.dir().open_file_beneath(…)`. Names draw 128 bits of entropy (26 lowercase Base32 characters) from `Context.rng` (`SimVfs` deterministic `/sim/tmp/…` under `corex test --sim --seed`, OS `Csprng` in production) across a bounded 64-attempt `O_CREAT | O_EXCL` / `CREATE_NEW` loop (`0o700` dirs / `0o600` files on POSIX). On Windows, to avoid Python 3.13's `CVE-2024-4030` regressions – where stamping a protected `OWNER RIGHTS (S-1-3-4)` DACL broke `Win32-OpenSSH` (`cpython#128038`), locked out restricted Windows ACL/AppContainer sandboxes (`WinError 5` in `cpython#134587` and `openai/codex#19791`), and triggered `2^31`-iteration `TMP_MAX` hangs (`anthropics/sandbox-runtime#803`) – `TempDir` inherits the parent DACL inside the user's private `%LOCALAPPDATA%\Temp` folder and stamps an explicit token-User-SID + Restricting-SID DACL (never `S-1-3-4`) only when created in shared roots (`C:\Temp`) or with `strict_owner_acl: true`.

---

### 1.4 ADR-STD09-C: Python-Stdlib Ergonomics Audit – Selected Zero-GC Batteries vs. Rejected Bloat

Evaluating Python's highest-leverage non-I/O standard library modules against `STD-01`–`STD-04` and `STD-08` under `AGENTS.md` §2 and §4 selects a compact set of zero-GC, arena-native primitives while rejecting GC-coupled or duplicate utilities. In **sequence and line diffing (`difflib` → `stdlib/cx/diff.cx`)**, Python's Ratcliff/Obershelp `SequenceMatcher` has documented quadratic worst-case complexity (with CPython developer discussions noting severe multi-call slowdowns when `autojunk=False` and whitespace distortions when `autojunk=True`). CoreX instead combines **Git's Histogram Diff (`xhistogram.c`)** – anchoring recursively on the longest contiguous match containing the lowest-frequency token up to `64` occurrences (`10%–100%` faster than Myers across `imara-diff` crate benchmarks and immune to pure Myers brace misalignment) – with **Eugene Myers's (1986 §4) `O(N + M)` linear-space `O((N + M)D)` divide-and-conquer fallback** when all common tokens exceed `64` occurrences and **Michael Haggerty's Git `xdiffi.c` indent-slider pass**. Because academic analysis of Git diff (`arXiv:2507.22071`) shows that Histogram diff is distinct from Patience diff, averages slightly non-minimal edit counts, and has adversarial single-line shift cases, `cx/diff` exposes `DiffAlgorithm.MyersMinimal` alongside default `.Histogram` via keyword options.

In **string, collection, encoding, and URI ergonomics**, every candidate is filtered strictly against existing `STD-01` and `STD-08` facilities (note that the LOC savings below are projected engineering estimates across `stdlib/cx/*.cx` and all 19 sub-phases of `Phase 12` `compiler/**/*.cx`):

| Python Stdlib Candidate | Audit Verdict & CoreX Target | Projected LOC Saved (`stdlib` + `compiler/`) | Zero-GC / MVS Fit, `< 10 KB` `wasm32` Impact & One-Canonical-Way Rationale |
| :--- | :--- | :---: | :--- |
| **`difflib.unified_diff`** *(Reject `SequenceMatcher`)* | **✓ SELECT** → **`stdlib/cx/diff.cx`** | `~650` LOC | Arena-allocated Histogram + linear-space Myers `O(ND)` + indent slider powers `cx/test.assert_eq`, `corex fmt --check`, `corex upgrade --diff`, and `Phase 12` oracle diffs. |
| **`str.partition` / `rpartition` & `textwrap.dedent` / `indent`** | **✓ SELECT** → **`stdlib/cx/str.cx`** *(+ ASCII case helpers)* | `~260` LOC | `partition` / `rpartition` return `(before, sep, after)` in 1 `@no_alloc @no_panic` pass; `dedent_in` follows Python 3.14 blank-line normalization and borrows `str` in `0` bytes when unindented. |
| **`textwrap.wrap` / `fill` / `shorten` (`TextWrapper`)** | **✗ REJECT** *(Already in `STD-08` `cx/ansi`)* | `0` LOC *(avoids dup)* | `STD-08` `cx/ansi` already provides `wrap_ansi_streaming`, `write_truncated(…, ellipsis: "…")`, and `visible_width` (`UAX #29` + `wcwidth` + CSI/OSC-8 preservation). |
| **`itertools` & `collections` Slice/Map Primitives** | **✓ SELECT 5** → **`stdlib/cx/col.cx`**: `chunk_by`, `dedup_by`, `binary_search_by_key`, `zip`, `Map.increment_count` | `~310` LOC | `@no_alloc` slice iterators/searches for `fmt` import grouping, `LineIndex`/`.cxtree` lookups, and lockstep AST/HIR checks, plus 1 method on `Map[K, u64]` covering `Counter` with `0` extra types. |
| **`enumerate`, `Counter`, `chain`, `cycle`, `permutations`, `OrderedDict`** | **✗ REJECT** *(Violates `SE-05` & `AGENTS.md` §2)* | `0` LOC *(avoids bloat)* | `for item, i in slice` (`SE-05`) makes `enumerate` redundant; `STD-01` already ships `24 B` `Deque`, `windows`, and `chunks` (`batched`); lazy combinator chains violate `AGENTS.md` §2. |
| **`base64` & `hex` (`RFC 4648`)** | **✓ SELECT** → **`stdlib/cx/encoding.cx`** *(4 `Base64Variant`s via kwargs)* | `~240` LOC | `libsodium`-grade **branchless constant-time ALU codecs** (`0 B` `.rodata` LUTs, cache-timing safe) + **RFC 4648 §3.5 canonical zero-pad-bit check** rejecting malleable `TR==` / `TWF=`. *(SIMD AVX2/NEON per Muła & Lemire is deferred from minimal freestanding kernel to keep `.rodata` at `0 B`.)* |
| **`urllib.parse` (`RFC 3986`) & `file://` (`RFC 8089` + LSP 3.17)** | **✓ SELECT** → **`stdlib/cx/uri.cx`** + `Path.from_file_uri` / `to_file_uri` | `~290` LOC | Drops Python's obsolete RFC 1808 `urlparse` `;params` split (`cpython#144148`); `48 B` zero-copy `Uri` enforces RFC 3986 §3.2.2 IPv6 brackets (`CVE-2025-0938`) and VS Code `c%3A` / Win32 UNC `file://` rules. |

---

### 1.5 ADR-STD09-D: Minimal Sealed Nominal `/` and `/=` Compiler Seam Specification

**Decision (`ADR-STD09-D`):** Mirroring `DR-26` and `STD-08`'s sealed nominal hooks for `Style | Style` (`.pipe` → `merge`) and `style(val)` (`.call`), CoreX lowers `/` (`TokenKind.slash`) and `/=` (`TokenKind.slash_eq`) on `cx/path.{Path, PathBuf}` via a **`~38`-LOC `TypeChecker` + `HIR` nominal seam** with **zero `TokenKind` delta (`123 / 128`)**, **zero parser changes**, and **zero general C++ user operator overloading**.

Inside expressions, `/` already parses at left-associative Multiplicative Pratt Tier `(24, 25)` (`Path(a) / b / c` groups as `((Path(a) / b) / c)`), and `/=` already parses as a statement-level `CompoundAssignOp` (`buf /= seg;`), completely disjoint from header-only `use cx/fs.File;`, `, /` parameter-zone markers, and `/|` / `/#` / `//` comments. In `TypeChecker.checkBinaryOp(.slash)` and `checkCompoundAssign(.slash_eq)`, numeric `Number` operands take the immediate fast path. When `lhs_ty` is `cx/path.Path` or `cx/path.PathBuf` and `rhs_ty` satisfies `str | Path | PathBuf | &PathBuf`, `HIR` applies an allocation-eliding split: if `lhs` is an **unaliased temporary rvalue `PathBuf`** (the inner `(Path(a) / b)` in `Path(a) / b / c / d`), `HIR` lowers `lhs / rhs` to `PathBuf.join_owned(own lhs, rhs.as_path())`, mutating the existing `24 B` accumulator in place so an `N`-segment chain performs **at most one heap allocation** (`0` when `<= 23 B`); if `lhs` is `Path`, `&PathBuf`, or a named `let`/`var` `PathBuf` binding (preserving non-consuming MVS value reuse across `let root = PathBuf.from("src"); let a = root / "a.cx"; let b = root / "b.cx";`), `HIR` lowers to `Path.join(lhs.as_path(), rhs.as_path())`. Statement `buf /= rhs;` requires a mutable `PathBuf` lvalue and lowers to `PathBuf.push(&mut buf, rhs.as_path())`. Finally, writing `"src" / "main.cx"` (`str / str`) emits `E0405` with a `MachineApplicable` fix wrapping the left operand in `Path("src")`, actively steering authors away from brittle string concatenation.

---

### 1.6 ADR-STD09-E: Phase 11.4f Stdlib Migration and Phase 12 Compiler Dogfooding Blueprint

**Decision (`ADR-STD09-E`):** Because CoreX is pre-`v0.0.1` with zero external users, `Phase 11.4f` updates all `stdlib/cx/*.cx` and `tests/**/*.cx` call sites directly in-tree with **zero `UR-*` upgrade rules and zero `@deprecated` shims** (`AGENTS.md` §2), immediately dogfooding `STD-09` across all 19 sub-phases of `Phase 12` (`compiler/**/*.cx`):

| Phase / Sub-Phases | Target Repository Modules | Concrete `STD-09` Dogfooding & Boilerplate Elimination Plan |
| :--- | :--- | :--- |
| **`Phase 11.4f`** *(Stdlib In-Tree Sweep)* | `stdlib/cx/{path,fs,env,process,ansi,crypto,time,serde,cli,test}.cx` & `tests/` | Deletes parallel raw-`str` `cx/fs` and `cx/env` path functions; wires `cx/encoding.Base64` (`57 B` stack chunks) and `Path.write_file_uri` into `cx/ansi` (`OSC 52` clipboard, `OSC 7`/`8` links); wires `cx/encoding.Hex` into `cx/crypto`; rewrites `cx/time` `TZif` discovery onto `Path("/usr/share/zoneinfo") / tz`; wires `cx/diff` into `cx/test.assert_eq` and `cx/cli` patch previews; moves 100% of FS tests onto `@linear TempDir` (`0` host paths). |
| **`Phase 12.1a`** *(VFS & Diagnostics)* | `compiler/vfs/`, `compiler/diag/` | Uses `path.load_thresholded(&mut arena)` (`< 16 KiB` arena + `\0` vs. `>= 16 KiB` `Mmap`), `(pkg_root / rel_mod).with_suffix(".cx")`, and `path.to_file_uri()` + `Base64` in SARIF v2.1.0 output (`DR-28`). |
| **`Phase 12.2b`** *(DocAst, Fmt & Upgrade)* | `compiler/doc_ast/`, `compiler/fmt/`, `compiler/upgrade.cx` | Uses `cx/str.dedent_in` on extracted `/\|` code blocks, `cx/col.chunk_by` on comment-delimited 4-tier `use` import blocks (`DR-30` §3.2), `cx/diff.write_unified_diff` for `corex fmt --check` and `corex upgrade --diff`, and `path.write_atomic` for in-place formatting. |
| **`Phase 12.3a–b`** *(QueryDb, Lint & Resolve)* | `compiler/query_db/`, `compiler/lint/`, `compiler/resolve/` | Uses `CompiledGlob` / `path.matches_glob` for `corex.toml` `[[lint.overrides]]` and `[lint].exclude` (`DR-25`), `PURE` `Path.join_beneath` and `relative_to` for `DR-30` `1 File == 1 Module` and `**/internal/**` jailing, and `cx/uri.Uri.parse` for `use "github.com/org/pkg@v1.2.0/sub"`. |
| **`Phase 12.5b–6b`** *(SAST, C99, LLVM & LLD)* | `compiler/sast/`, `compiler/codegen_{c,llvm,link}/` | Uses `Dir.open_file_beneath` for `@embed_bytes` (`Fix-17`), `Path.which` (`allow_scripts_on_windows: false`) to locate `clang`/`gcc`/`cl.exe` for `--ofmt=c`, `(cache_dir / "obj" / triple / f"{hex_hash}.o").write_atomic(durability: .FastLocal)` for `< 1s` incremental `.o` caching & macOS `UnlinkAndReplace`, and `TempDir` for linker response files. |
| **`Phase 12.7a–b`** *(Pkg, Doc, CLI & LSP)* | `compiler/pkg/`, `compiler/doc/`, `compiler/main.cx`, `compiler/lsp/` | Uses `Path.cache_dir() / "corex" / "blake3" / c1 / c2 / hash` CAS paths, `src.copy_to(dst, options: CopyOptions { policy: .ImmutableCas })` 3-tier CoW materialization, `path.walk()` archive ingestion & `CACHEDIR.TAG` stamping, `Hex.decode_into` on `corex.lock` and `--fuzz-input=<hex>`, and `Path.from_file_uri` / `to_file_uri` (`c%3A` & UNC safe) in `corex lsp`. |

---

## 2. Complete Canonical .cx Public API Catalog

All signatures below conform strictly to finalized post-`DR-32` CoreX v1.0 syntax: `1 File == 1 Module` (zero `mod` declarations), `/` module + `.` symbol `use` imports (`DR-30`), universal `: ReturnType` (`DR-29`), `=>` 1-line value expressions vs. explicit `return expr;` in braced `{ … }` value functions (`DR-26`, `SW-033`), modal casts & symmetric `&`/`|` bounds & auto-width `bit_field` (`DR-31`), `/` and `*` parameter zones (`SW-034`), `@std_cap_boundary` (`DR-17`), and structured `/|` docstrings (`DR-27` + `DR-29`).

### 2.1 Master Byte-Layout, Ownership Tier, and Capability Summary

| Type | Module | 64-Bit Size / Align | `wasm32` Size / Align | Ownership Tier | Niche / Layout & `DR-17` Capability Invariant |
| :--- | :--- | :---: | :---: | :--- | :--- |
| **`Path`** | `cx/path` | `16 B` / `8 B` | `8 B` / `4 B` | `Copy` | `{ bytes: &[u8] }` (`sizeof(Path?) == 16 B` / `8 B`); **`PURE` (`0x0000`)** |
| **`PathBuf`** | `cx/path` | `24 B` / `8 B` | `24 B` / `8 B` | `AutoDrop` | `0..=23 B` inline SSO; `byte[23] == 0x7F` niche (`sizeof(PathBuf?) == 24 B`); **`PURE` / `ALLOC`** |
| **`CompiledGlob`** | `cx/path` | `64 B` / `8 B` | `56 B` / `4 B` | `Copy` | `40 B` inline normalized pattern + literal-prefix/depth summary (`0` heap allocs); **`PURE`** |
| **`PathInfo`** | `cx/fs` | `16 B` / `8 B` | `16 B` / `8 B` | `Copy` | `{ size: u64, perms: FilePermissions (4 B), file_type: u8, flags: u8, depth: u16 }`; **`PURE`** |
| **`WalkEntry`** | `cx/fs` | `48 B` / `8 B` | `48 B` / `8 B` | `AutoDrop` | `{ path: PathBuf (24 B), info: PathInfo (16 B), inode_or_file_id: u64 }`; **`PURE`** |
| **`CopyOptions`** | `cx/fs` | `8 B` / `4 B` | `8 B` / `4 B` | `Copy` | `{ policy: MaterializePolicy, durability: DurabilityMode, flags: CopyFlags (u16), _: u32 }`; **`PURE`** |
| **`TempDir`** | `cx/fs` | `32 B` / `8 B` | `32 B` / `8 B` | `@linear` | `{ path_buf: PathBuf (24 B), dir_handle: Dir (RawOsFd) }`; **`FS \| ENV \| BLOCKING_SYNC`** |
| **`TempFile`** | `cx/fs` | `32 B` / `8 B` | `32 B` / `8 B` | `@linear` | `{ path_buf: PathBuf (24 B), file_handle: File (RawOsFd) }`; **`FS \| ENV \| BLOCKING_SYNC`** |
| **`DiffOp`** | `cx/diff` | `16 B` / `4 B` | `16 B` / `4 B` | `Copy` | `{ kind: DiffOpKind (u8), _pad: [u8; 3], old_idx: u32, new_idx: u32, len: u32 }`; **`PURE`** |
| **`Uri`** | `cx/uri` | `48 B` / `8 B` | `40 B` / `4 B` | `Copy` | `raw: str` + `6 × Span16` (`24 B`) + `port_num: u16` + `flags: UriFlags` (`<= 64 KiB`); **`PURE`** |

---

### 2.2 Tier-2 Pure Lexical Path and Non-Backtracking Glob Module (stdlib/cx/path.cx)

```cx
/# Cross-OS Pure Lexical `Path` / `PathBuf` Algebra and Non-Backtracking Glob Engine
/#
/# Provides `0`-capability (`PURE`) cross-platform path construction, `/` and `/=` segment
/# joining, traversal-jailed `join_beneath`, lexical dissection, and Russ Cox two-level
/# linear-time `O(|P| + |S|)` glob matching without pulling OS syscalls into `wasm32`.

use cx/mem.Arena;
use cx/str.String;

// ---------------------------------------- TYPES ----------------------------------------

/| Windows drive, UNC share, or extended-length `\\?\` / `\\.\` root prefix classification.
@derive(Copy, Equatable, Debug)
pub enum PathPrefix {
    /| Verbatim extended-length prefix (`\\?\label`).
    Verbatim(&[u8]),
    /| Verbatim UNC network share (`\\?\UNC\server\share`).
    VerbatimUnc { server: &[u8], share: &[u8] },
    /| Verbatim uppercase ASCII drive letter (`\\?\C:`).
    VerbatimDisk(u8),
    /| Win32 device namespace prefix (`\\.\PIPE`).
    DeviceNs(&[u8]),
    /| Standard UNC network share (`\\server\share`).
    Unc { server: &[u8], share: &[u8] },
    /| Standard uppercase ASCII drive letter (`C:`).
    Disk(u8),
}

/| Single structural component yielded by [`Path.components`].
@derive(Copy, Equatable, Debug)
pub enum Component {
    /| Windows drive, UNC, or device prefix (never emitted on POSIX or WASI).
    Prefix(PathPrefix),
    /| Root directory separator (`/` on POSIX/WASI, `\` after optional prefix on Windows).
    RootDir,
    /| Current-directory marker (`.`).
    CurDir,
    /| Parent-directory marker (`..`).
    ParentDir,
    /| Normal non-empty component free of directory separators.
    Normal(&[u8]),
}

/| Borrowed cross-OS path slice (`16 B` on 64-bit, `8 B` on `wasm32`; UTF-8 on Unix/WASI, WTF-8 on Windows).
@repr(C) @derive(Copy, Equatable, Comparable, Hash, Debug)
pub struct Path {
    bytes: &[u8],
}

/| Owned 24-byte Small-String-Optimized path (`<= 23` UTF-8/WTF-8 bytes stored inline with `0` heap allocs).
@repr(C, align(8)) @derive(Equatable, Comparable, Hash, Debug)
pub struct PathBuf {
    raw_bytes: [u8; 24],
}

/| Zero-allocation double-ended iterator over [`Component`] items in a [`Path`].
@derive(Copy)
pub struct ComponentsIter {
    raw: &[u8],
    front_idx: usize,
    back_idx: usize,
    state: u8,
}

/| Zero-allocation iterator yielding `[self, self.parent(), …]` slices in `O(1)` per step.
@derive(Copy)
pub struct AncestorsIter {
    next_path: Path?,
}

/| Zero-allocation iterator yielding leading-dot UTF-8 suffixes (`[".tar", ".zst"]`).
@derive(Copy)
pub struct SuffixesIter {
    rem: str,
}

/| Syntax errors reported when compiling a glob pattern into [`CompiledGlob`].
@derive(Copy, Equatable, Debug)
pub enum GlobError: u8 {
    /| Pattern is empty or exceeds [`CompiledGlob.MAX_INLINE_BYTES`] when no arena is supplied.
    PatternTooLong = 1,
    /| Interior `NUL` (`0x00`) byte inside pattern.
    InteriorNul = 2,
    /| Invalid `**` attached to characters inside a segment (e.g., `foo**bar`; use `foo*bar` or `foo/**/bar`).
    MalformedGlobstar = 3,
}

/| Pre-validated, non-backtracking `64 B` (`56 B` on `wasm32`) glob descriptor with subtree-pruning metadata.
@repr(C) @derive(Copy, Debug)
pub struct CompiledGlob {
    /| External or inline normalized `/`-separated pattern slice.
    pattern_ref: &[u8],
    /| Inline storage for patterns `<= 40` bytes (`0` heap allocations for typical globs).
    inline_buf: [u8; 40],
    /| Byte length of the leading literal directory prefix (`"src/mir"` in `"src/mir/**/*.cx"`).
    literal_prefix_len: u16,
    /| Total count of normalized path segments in the pattern.
    segment_count: u16,
    /| Index of the first `**` segment (`0xFFFF` when pattern has no `**`).
    first_globstar_seg: u16,
    /| Bit 0: `uses_inline_buf`; Bit 1: `dirs_only` (trailing `/`); Bit 2: `case_insensitive_ascii`.
    flags: u16,
}

// --------------------------------------- CONSTS ----------------------------------------

/| Native primary path separator character (`'\\'` on Windows, `'/'` on POSIX and WASI).
pub const MAIN_SEPARATOR: char = if target.os == .Windows => '\\' else '/';

/| Native primary path separator byte (`b'\\'` on Windows, `b'/'` on POSIX and WASI).
pub const MAIN_SEPARATOR_BYTE: u8 = if target.os == .Windows => b'\\' else b'/';

/| Native `PATH` environment list delimiter (`b';'` on Windows, `b':'` on POSIX and WASI).
pub const PATH_LIST_SEPARATOR: u8 = if target.os == .Windows => b';' else b':';

// ------------------------------------- PUBLIC API --------------------------------------

/| Constructs a borrowed [`Path`] slice in `O(1)` (`Path("src") / "mir" / "sast.cx"`).
/|
/| : source: Borrowed UTF-8 `str`, raw OS byte slice `&[u8]`, [`Path`], or `&PathBuf`.
/| => Zero-copy [`Path`] view over `source`.
@constructor @no_alloc @no_panic @must_use
pub fn Path[S: str | &[u8] | Path | &PathBuf](source: S, /): Path;

impl Path {
    /| Returns the underlying raw OS/WTF-8 bytes of `self` in `O(1)`.
    /| => Borrowed byte slice without copying.
    @no_alloc @no_panic @must_use
    pub fn as_os_bytes(self): &[u8] => self.bytes;

    /| Views `self` as a valid UTF-8 `str` slice without allocating.
    /| => Validated UTF-8 `str` view.
    /| ? `self` contains non-UTF-8 POSIX bytes or unpaired Windows WTF-8 surrogates.
    @no_alloc @no_panic @must_use
    pub fn as_str(self): str?;

    /| Converts `self` to valid UTF-8 inside `arena`, replacing ill-formed bytes with `U+FFFD`.
    /|
    /| : arena: Destination arena used only when replacement characters are needed.
    /| => Borrowed `str` (slices `self` directly in `0` bytes when already valid UTF-8).
    @must_use
    pub fn to_str_lossy_in(self, arena: &mut Arena, /): str;

    /| Converts separators to POSIX `/` inside `arena` (`0`-alloc borrow on POSIX and WASI).
    /|
    /| : arena: Destination arena used on Windows when `\` separators must be rewritten.
    /| => Forward-slash normalized UTF-8 path string for lockfiles, URLs, and DWARF metadata.
    /| ? `self` is not valid UTF-8.
    @must_use
    pub fn to_posix_in(self, arena: &mut Arena, /): str?;

    /| Returns the byte length of `self`.
    @no_alloc @no_panic @must_use
    pub fn len(self): usize => self.bytes.len();

    /| Returns `true` when `self` contains zero bytes.
    @no_alloc @no_panic @must_use
    pub fn is_empty(self): bool => self.bytes.is_empty();

    /| Returns `true` when `self` resolves independently of the current working directory.
    @no_alloc @no_panic @must_use
    pub fn is_absolute(self): bool;

    /| Returns `true` when `self` is not fully absolute (including `C:rel` and `\rel` on Windows).
    @no_alloc @no_panic @must_use
    pub fn is_relative(self): bool => not self.is_absolute();

    /| Returns `true` when `self` includes a root directory (`/` on POSIX, `\` or UNC on Windows).
    @no_alloc @no_panic @must_use
    pub fn has_root(self): bool;

    /| Extracts any Windows drive, UNC, or verbatim prefix (`None` on POSIX and WASI).
    @no_alloc @no_panic @must_use
    pub fn prefix(self): PathPrefix?;

    /| Returns the parent directory slice without allocating.
    /| => Parent [`Path`] (`""` for single-segment relative paths such as `"foo.cx"`).
    /| ? `self` is empty or terminates at a root or prefix (`"/"`, `"C:\\"`).
    @no_alloc @no_panic @must_use
    pub fn parent(self): Path?;

    /| Returns a zero-allocation iterator yielding `self` followed by its successive parents.
    @no_alloc @no_panic @must_use
    pub fn ancestors(self): AncestorsIter => AncestorsIter { next_path: .Some(self) };

    /| Returns an iterator over structured [`Component`] items in `self`.
    @no_alloc @no_panic @must_use
    pub fn components(self): ComponentsIter;

    /| Returns the final non-root filename component bytes (`""` if `self` ends at a root or `""`).
    @no_alloc @no_panic @must_use
    pub fn name_bytes(self): &[u8];

    /| Returns the final non-root filename component when valid UTF-8 (`""` if root/empty).
    @no_alloc @no_panic @must_use
    pub fn name(self): str?;

    /| Returns the filename without its final suffix (`"archive.tar"` for `"archive.tar.zst"`, `".gitignore"` for `".gitignore"`).
    @no_alloc @no_panic @must_use
    pub fn stem_bytes(self): &[u8];

    /| Returns [`Path.stem_bytes`] when valid UTF-8.
    @no_alloc @no_panic @must_use
    pub fn stem(self): str?;

    /| Returns the filename before its first non-leading dot (`"archive"` for `"archive.tar.zst"`).
    @no_alloc @no_panic @must_use
    pub fn stem_prefix_bytes(self): &[u8];

    /| Returns the final leading-dot UTF-8 file suffix (`".cx"`, `".zst"`, or `""` if none or dotfile).
    @no_alloc @no_panic @must_use
    pub fn suffix(self): str;

    /| Returns a zero-allocation iterator over all leading-dot UTF-8 suffixes (`[".tar", ".zst"]`).
    @no_alloc @no_panic @must_use
    pub fn suffixes(self): SuffixesIter;

    /| Returns `true` when `base` is a whole-component prefix of `self` (`is_relative_to` in Python `pathlib`).
    @no_alloc @no_panic @must_use
    pub fn is_relative_to(self, base: Path, /): bool;

    /| Returns `true` when `child` matches the trailing whole components of `self`.
    @no_alloc @no_panic @must_use
    pub fn ends_with_path(self, child: Path, /): bool;

    /| Computes `self` relative to `base` (`walk_up: false` strips prefix; `walk_up: true` emits `../` hops).
    /|
    /| : base: Anchor path against which `self` is relativized.
    /| : walk_up: When `true`, climbs shared ancestors with `..` (`None` across distinct roots or drives).
    /| => Relativized [`PathBuf`].
    /| ? `self` is not under `base` (when `walk_up` is `false`) or roots/drives cannot be bridged.
    @must_use
    pub fn relative_to(self, base: Path, /, *, walk_up: bool = false): PathBuf?;

    /| Joins `rhs` onto `self` using cross-OS algebraic rules (backing `lhs / rhs` via sealed compiler seam).
    @must_use
    pub fn join[S: str | Path | &PathBuf](self, rhs: S, /): PathBuf;

    /| Joins `segments` onto `self` directly inside `arena` with zero general-heap traffic.
    @must_use
    pub fn join_in(self, arena: &mut Arena, segments: &[Path], /): Path;

    /| Joins untrusted `subpath` strictly beneath `self`, rejecting roots, drives, DOS devices, and `..` escapes.
    /|
    /| : subpath: Untrusted relative path from network, archive, or user input (`CWE-22` guard).
    /| => Lexically normalized [`PathBuf`] guaranteed to stay within `self`.
    /| ? `subpath` is rooted, prefixed, names a Windows reserved device, or climbs above `self` via `..`.
    @must_use
    pub fn join_beneath[S: str | Path](self, subpath: S, /): PathBuf?;

    /| Arena-backed counterpart to [`Path.join_beneath`].
    @must_use
    pub fn join_beneath_in[S: str | Path](self, arena: &mut Arena, subpath: S, /): Path?;

    /| Returns a copy of `self` with its final filename replaced by `new_name`.
    @must_use
    pub fn with_name(self, new_name: str, /): PathBuf;

    /| Returns a copy of `self` keeping its final suffix while replacing `stem` with `new_stem`.
    @must_use
    pub fn with_stem(self, new_stem: str, /): PathBuf;

    /| Returns a copy of `self` with its final suffix replaced (`".o"` or `"o"` -> `".o"`; `""` removes suffix).
    @must_use
    pub fn with_suffix(self, new_suffix: str, /): PathBuf;

    /| Appends an additional suffix without removing the existing suffix (`"corex.lock"` -> `"corex.lock.tmp"`).
    @must_use
    pub fn with_added_suffix(self, extra_suffix: str, /): PathBuf;

    /| Collapses redundant separators, `.`, and non-escaping `..` lexically (`0` OS syscalls, `PURE`).
    @must_use
    pub fn normalize_lexical(self): PathBuf;

    /| Arena-backed counterpart to [`Path.normalize_lexical`].
    @must_use
    pub fn normalize_lexical_in(self, arena: &mut Arena, /): Path;

    /| Matches `self` against `pattern` (`*`, `?`, `[!a-z]`, whole-segment `**`) in guaranteed `O(|P| + |S|)` time.
    /|
    /| : pattern: Portable `/`-separated glob pattern (`**` crosses directory boundaries).
    /| : ignore_ascii_case: Case-insensitive ASCII matching when `true`.
    /| => `true` if the entire path matches `pattern` (`PurePath.full_match` semantics).
    @no_alloc @no_panic @must_use
    pub fn matches_glob(self, pattern: str, /, *, ignore_ascii_case: bool = false): bool;

    /| Promotes borrowed `self` into an owned `24 B` inline-SSO [`PathBuf`].
    @must_use
    pub fn to_path_buf(self): PathBuf;
}

impl PathBuf {
    /| Maximum UTF-8/WTF-8 bytes stored inline inside the `24 B` struct (`0` heap allocations).
    pub const INLINE_CAP: usize = 23_usize;

    /| Constructs an empty inline [`PathBuf`] in `0` allocations.
    @no_alloc @no_panic @must_use
    pub comptime fn new(): Self => Self { raw_bytes: [0_u8; 24] };

    /| Constructs a [`PathBuf`] from `source` (inline when `<= 23` bytes).
    @must_use
    pub fn from[S: str | &[u8] | Path](source: S, /): Self;

    /| Constructs an arena-backed [`PathBuf`] with pre-reserved byte capacity (`0`-instruction `TrivialDrop`).
    @must_use
    pub fn in_arena(arena: &mut Arena, /, *, cap: usize = 64_usize): Self;

    /| Constructs a [`PathBuf`] with at least `cap` reserved bytes.
    @must_use
    pub fn with_capacity(cap: usize, /): Self;

    /| Borrows `self` as a `16 B` [`Path`] slice in `O(1)`.
    @no_alloc @no_panic @must_use
    pub fn as_path(&self): Path;

    /| Borrows the raw OS/WTF-8 byte slice of `self` in `O(1)`.
    @no_alloc @no_panic @must_use
    pub fn as_os_bytes(&self): &[u8] => self.as_path().as_os_bytes();

    /| Views `self` as a UTF-8 `str` slice when valid.
    @no_alloc @no_panic @must_use
    pub fn as_str(&self): str? => self.as_path().as_str();

    /| Appends or replaces `rhs` in place using cross-OS algebraic rules (backing `buf /= rhs`).
    pub fn push[S: str | Path](&mut self, rhs: S, /);

    /| Consumes an rvalue `PathBuf`, appends `rhs` in place, and returns `Self` (compiler `own lhs / rhs` fast path).
    @must_use
    pub fn join_owned(var self: own Self, rhs: Path, /): Self;

    /| Truncates `self` to [`Path.parent`], returning `true` if a component was removed.
    @no_alloc @no_panic
    pub fn pop(&mut self): bool;

    /| Clears `self` to an empty path while retaining any heap/arena capacity.
    @no_alloc @no_panic
    pub fn clear(&mut self);
}

impl CompiledGlob {
    /| Maximum normalized pattern length stored inline without an [`Arena`].
    pub const MAX_INLINE_BYTES: usize = 40_usize;

    /| Compiles a `/`-separated glob pattern into an inline `64 B` [`CompiledGlob`].
    /|
    /| : pattern: Portable `/`-separated glob expression.
    /| : ignore_ascii_case: Enables ASCII case-insensitive matching when `true`.
    /| => Validated [`CompiledGlob`] descriptor.
    /| ! PatternTooLong: `pattern` is empty or exceeds `40` normalized bytes (use [`CompiledGlob.compile_in`]).
    /| ! InteriorNul: `pattern` contains a `0x00` byte.
    /| ! MalformedGlobstar: `**` is adjacent to non-separator bytes inside a segment.
    @no_alloc @no_panic
    pub fn compile(pattern: str, /, *, ignore_ascii_case: bool = false): Self!GlobError;

    /| Compiles arbitrarily long glob patterns backed by `arena`.
    pub fn compile_in(arena: &mut Arena, pattern: str, /, *, ignore_ascii_case: bool = false): Self!GlobError;

    /| Evaluates `candidate` against `self` in non-backtracking linear time (`@no_alloc @no_panic`).
    @no_alloc @no_panic @must_use
    pub fn is_match(&self, candidate: Path, /): bool;

    /| Returns `false` when **no** descendant beneath `rel_dir` can possibly match `self` (pre-`openat` pruner!).
    @no_alloc @no_panic @must_use
    pub fn can_descend_dir(&self, rel_dir: Path, /): bool;

    /| Returns the fixed literal directory prefix (`"src/mir"` for `"src/mir/**/*.cx"`).
    @no_alloc @no_panic @must_use
    pub fn literal_prefix(&self): Path;
}
```

---

### 2.3 Tier-3 Unified Filesystem Extensions, Walker, Globber, and @linear TempDir (stdlib/cx/fs.cx)

```cx
/# Unified `Path` / `PathBuf` Filesystem Methods, Descriptor-Relative Walker, and `@linear` Temp Sandboxes
/#
/# Extends [`Path`] and [`PathBuf`] with capability-tracked (`@std_cap_boundary`) I/O, atomic
/# persistence, 3-tier CoW materialization, TOCTOU-safe `walk` / `remove_tree`, `Path.which`,
/# and `--sim`-deterministic `@linear` [`TempDir`] and [`TempFile`] guards (`STD-09`).

use cx/col.Vec;
use cx/io.{IoError, Reader, Writer};
use cx/mem.Arena;
use cx/str.String;

pub use ./path.{
    AncestorsIter, CompiledGlob, Component, ComponentsIter, GlobError,
    MAIN_SEPARATOR, MAIN_SEPARATOR_BYTE, PATH_LIST_SEPARATOR, Path, PathBuf,
    PathPrefix, SuffixesIter,
};

// ---------------------------------------- TYPES ----------------------------------------

/| Packed 8-bit cached entry flags populated directly from kernel `readdir` / `FileIdBothDirectoryInfo`.
@derive(Copy, Equatable, Debug)
pub bit_field PathInfoFlags: u8 {
    /| Entry has `size` and `perms` populated without needing an extra `stat` syscall.
    pub has_stat_hint: bool,
    /| Entry is a Windows name-surrogate reparse point (`IsReparseTagNameSurrogate`) or POSIX symlink.
    pub is_name_surrogate_link: bool,
    /| Entry starts with `.` or carries Windows `FILE_ATTRIBUTE_HIDDEN`.
    pub is_hidden: bool,
    _: 5 = 0,
}

/| `16 B` zero-allocation cached entry metadata populated during [`Path.walk`] (`0` extra `lstat` calls).
@repr(C) @derive(Copy, Equatable, Debug)
pub struct PathInfo {
    /| File size in bytes (`0` for directories or when `flags.has_stat_hint` is `false`).
    pub size: u64,
    /| Cached POSIX mode / Win32 read-only & executable flags.
    pub perms: FilePermissions,
    /| Kernel-reported entry classification (`.RegularFile`, `.Directory`, `.Symlink`, …).
    pub file_type: FileType,
    /| Presence and reparse-surrogate indicators.
    pub flags: PathInfoFlags,
    /| 0-based traversal depth relative to the walk root (`0` = direct child of root).
    pub depth: u16,
}

/| Single `48 B` entry yielded by [`WalkIter.next`].
pub struct WalkEntry {
    /| Joined path (`root / rel_subpath`).
    pub path: PathBuf,
    /| Kernel-populated entry kind, depth, and optional size/permission hints (`0` extra `lstat`).
    pub info: PathInfo,
    /| Volume-local inode or 64-bit NTFS `FileId`.
    pub inode_or_file_id: u64,
}

/| `@linear` iterative descriptor-relative directory walker (`0` call-stack recursion, bounded depth).
@linear
pub struct WalkIter {
    state_ptr: *mut opaque,
}

/| `@linear` pre-`openat` subtree-pruning glob iterator returned by [`Path.glob`] and [`Path.rglob`].
@linear
pub struct GlobIter {
    walker: WalkIter,
    compiled: CompiledGlob,
    root_prefix_len: usize,
}

/| Bitfield flags governing [`Path.copy_to`] and [`Path.copy_tree_to`].
@derive(Copy, Equatable, Debug)
pub bit_field CopyFlags: u16 {
    /| Dereference symlinks (`false` by default in tree copies to prevent symlink-loop explosion!).
    pub follow_symlinks: bool = false,
    /| Preserve permissions and modification timestamps on destination artifacts.
    pub preserve_metadata: bool = true,
    /| Replace existing destination files atomically.
    pub overwrite: bool = true,
    _: 13 = 0,
}

/| Unified `8 B` options struct for [`Path.copy_to`] and [`Path.copy_tree_to`].
@derive(Copy, Equatable, Debug)
pub struct CopyOptions {
    /| CoW sharing policy (`.ReflinkOrCopy` for mutable workspaces, `.ImmutableCas` allows hardlinks).
    pub policy: MaterializePolicy = .ReflinkOrCopy,
    /| Crash/power durability barrier applied when publishing destination files.
    pub durability: DurabilityMode = .FastLocal,
    /| Symlink, metadata, and overwrite flags.
    pub flags: CopyFlags = CopyFlags { .. },
    _: u32 = 0,
}

/| `@linear` `32 B` temporary directory sandbox holding an open [`Dir`] handle (`--sim`-deterministic).
@linear
pub struct TempDir {
    path_buf: PathBuf,
    dir_handle: Dir,
}

/| `@linear` `32 B` exclusive named temporary file holding an open [`File`] handle (`--sim`-deterministic).
@linear
pub struct TempFile {
    path_buf: PathBuf,
    file_handle: File,
}

// --------------------------------------- CONSTS ----------------------------------------

/| Default maximum directory descent cap protecting against untrusted deep trees (`AGENTS.md` §2).
pub const MAX_WALK_DEPTH: usize = 512_usize;

// ------------------------------------- PUBLIC API --------------------------------------

impl PathInfo {
    /| Returns `true` if the entry is a regular file (never following symlinks).
    @no_alloc @no_panic @must_use
    pub fn is_file(self): bool => self.file_type == .RegularFile;

    /| Returns `true` if the entry is a directory (including non-surrogate OneDrive/ProjFS folders).
    @no_alloc @no_panic @must_use
    pub fn is_dir(self): bool => self.file_type == .Directory;

    /| Returns `true` if the entry is a POSIX symlink or Windows name-surrogate reparse point.
    @no_alloc @no_panic @must_use
    pub fn is_symlink(self): bool => self.file_type == .Symlink or self.flags.is_name_surrogate_link;
}

impl WalkIter {
    /| Advances the descriptor-relative walk and returns the next [`WalkEntry`], or `.None` on completion.
    @std_cap_boundary(emits: .FS | .ALLOC | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn next(&mut self): WalkEntry?!FsError;

    /| Prunes the directory most recently yielded by `next()`, preventing `openat` descent into it.
    @no_alloc @no_panic
    pub fn skip_current_dir(&mut self);

    /| Closes all open directory descriptors on the walk stack.
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn close(own self);
}

impl GlobIter {
    /| Yields the next matching [`WalkEntry`], pruning non-matching subtrees *before* `openat` descent.
    @std_cap_boundary(emits: .FS | .ALLOC | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn next(&mut self): WalkEntry?!FsError;

    /| Releases all underlying directory descriptors.
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn close(own self);
}

// --- Process & Environment Path Constructors (Consolidated onto `Path`, Zero `cx/env` Duplication) ---

impl Path {
    /| Returns the process's current working directory (`SimVfs` CWD under `corex test --sim`).
    @std_cap_boundary(emits: .ENV | .FS | .ALLOC | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn cwd(): PathBuf!FsError;

    /| Changes the process's current working directory to `dir`.
    @std_cap_boundary(emits: .ENV | .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn set_cwd(dir: Path, /): unit!FsError;

    /| Returns the current user's home directory (`/sim/home` under `--sim`).
    @std_cap_boundary(emits: .ENV | .FS | .ALLOC, clears: .FFI | .UNSAFE_OP)
    @must_use
    pub fn home(): PathBuf?;

    /| Returns the platform cache root (`$XDG_CACHE_HOME`, `~/Library/Caches`, `%LOCALAPPDATA%`).
    @std_cap_boundary(emits: .ENV | .FS | .ALLOC, clears: .FFI | .UNSAFE_OP)
    @must_use
    pub fn cache_dir(): PathBuf?;

    /| Returns the platform configuration root (`$XDG_CONFIG_HOME`, `~/Library/Application Support`, `%APPDATA%`).
    @std_cap_boundary(emits: .ENV | .FS | .ALLOC, clears: .FFI | .UNSAFE_OP)
    @must_use
    pub fn config_dir(): PathBuf?;

    /| Returns the platform user-local data root (`$XDG_DATA_HOME`, `~/Library/Application Support`, `%LOCALAPPDATA%`).
    @std_cap_boundary(emits: .ENV | .FS | .ALLOC, clears: .FFI | .UNSAFE_OP)
    @must_use
    pub fn data_local_dir(): PathBuf?;

    /| Returns the platform temporary directory (`$TMPDIR` / `/tmp`, `GetTempPath2W`, `/sim/tmp` under `--sim`).
    @std_cap_boundary(emits: .ENV | .FS | .ALLOC, clears: .FFI | .UNSAFE_OP)
    @must_use
    pub fn temp_dir(): PathBuf;

    /| Returns the resolved filesystem path of the currently executing binary.
    @std_cap_boundary(emits: .ENV | .FS | .ALLOC | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn current_exe(): PathBuf!FsError;

    /| Discovers executable `cmd` across `PATH` + Windows `PATHEXT` without shell invocation.
    /|
    /| : cmd: Bare command name (`"lld"`, `"clang"`) or explicit relative/absolute [`Path`].
    /| : path_env: Optional `PATH` override (`None` queries `cx/env` `PATH`).
    /| : allow_scripts_on_windows: `false` probes `.EXE`/`.COM` only (`CVE-2024-24576` `BatBadBut` guard); `true` probes full `PATHEXT`.
    /| : allow_cwd_in_path: `false` refuses implicit Windows CWD and `.` / `""` `PATH` entries (`CVE-2022-29804` / Go `ErrDot` guard).
    /| => Resolved [`PathBuf`] of the first matching executable regular file.
    /| ? No matching executable was found.
    @std_cap_boundary(emits: .ENV | .FS | .ALLOC | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    @must_use
    pub fn which[S: str | Path](
        cmd: S,
        /,
        *,
        path_env: str? = .None,
        allow_scripts_on_windows: bool = false,
        allow_cwd_in_path: bool = false,
    ): PathBuf?;

    /| Arena-backed counterpart to [`Path.which`].
    @std_cap_boundary(emits: .ENV | .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    @must_use
    pub fn which_in[S: str | Path](
        arena: &mut Arena,
        cmd: S,
        /,
        *,
        path_env: str? = .None,
        allow_scripts_on_windows: bool = false,
        allow_cwd_in_path: bool = false,
    ): Path?;
}

// --- Unified `Path | PathBuf` Filesystem Surface (Zero Raw-String `cx/fs` Duplicates) ---

impl Path | PathBuf {
    /| Opens the file at `self` with keyword-configurable `options` (`read: true` by default).
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn open(&self, *, options: OpenOptions = OpenOptions { .. }): File!FsError;

    /| Creates or truncates the file at `self` for writing.
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn create(&self, *, perms: FilePermissions = FilePermissions.DEFAULT_FILE): File!FsError;

    /| Opens `self` as a capability-anchor [`Dir`] descriptor (`open_file_beneath`, `entries`).
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn open_dir(&self): Dir!FsError;

    /| Acquires an advisory [`FileLock`] at `self`.
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn lock(&self, *, mode: LockMode = .Exclusive, nonblocking: bool = false): FileLock!FsError;

    /| Reads the entire file at `self` into a newly allocated `Vec[u8]` (capped by `max_bytes`).
    @std_cap_boundary(emits: .FS | .ALLOC | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn read_bytes(&self, *, max_bytes: usize = usize.MAX): Vec[u8]!FsError;

    /| Reads the entire file at `self` into `arena` (`0`-instruction cleanup, optional trailing `\0`).
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn read_bytes_in(
        &self,
        arena: &mut Arena,
        /,
        *,
        nul_sentinel: bool = false,
        max_bytes: usize = usize.MAX,
    ): (&[u8])!FsError;

    /| Reads and SIMD-validates UTF-8 text from `self` into a `24 B` SSO [`String`].
    @std_cap_boundary(emits: .FS | .ALLOC | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn read_text(&self, *, max_bytes: usize = usize.MAX): String!FsError;

    /| Reads and SIMD-validates UTF-8 text from `self` directly inside `arena`.
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn read_text_in(&self, arena: &mut Arena, /, *, max_bytes: usize = usize.MAX): str!FsError;

    /| Maps `self` read-only into virtual memory via an `@linear` [`Mmap`] handle.
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn mmap(&self, *, require_nul_sentinel: bool = false): Mmap!FsError;

    /| Loads `< 16 KiB` files into `arena` (+ `\0`) and `>= 16 KiB` files via read-only [`Mmap`].
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn load_thresholded(
        &self,
        arena: &mut Arena,
        /,
        *,
        threshold: usize = MMAP_THRESHOLD_BYTES,
        nul_sentinel: bool = true,
    ): LoadedFile!FsError;

    /| Atomically publishes `data` to `self` via fresh-inode staging + `UnlinkAndReplace` (`Prune-02`).
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn write_atomic[D: str | &[u8]](
        &self,
        data: D,
        /,
        *,
        perms: FilePermissions = FilePermissions.DEFAULT_FILE,
        durability: DurabilityMode = .CrashSafe,
    ): unit!FsError;

    /| Writes `data` directly in place to `self` (creating or truncating without temp-file staging).
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn write_in_place[D: str | &[u8]](
        &self,
        data: D,
        /,
        *,
        append: bool = false,
        perms: FilePermissions = FilePermissions.DEFAULT_FILE,
    ): unit!FsError;

    /| Queries filesystem metadata for `self` (`follow_symlinks: false` performs `lstat`).
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn metadata(&self, *, follow_symlinks: bool = true): Metadata!FsError;

    /| Returns `true` when `self` exists on disk (`follow_symlinks: false` returns `true` on broken symlinks).
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    @must_use
    pub fn exists(&self, *, follow_symlinks: bool = true): bool;

    /| Returns `true` when `self` exists and is a regular file.
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    @must_use
    pub fn is_file(&self, *, follow_symlinks: bool = true): bool;

    /| Returns `true` when `self` exists and is a directory.
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    @must_use
    pub fn is_dir(&self, *, follow_symlinks: bool = true): bool;

    /| Returns `true` when `self` exists and is a symbolic link or Windows name-surrogate reparse point.
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    @must_use
    pub fn is_symlink(&self): bool;

    /| Creates a directory at `self` (`parents: true` & `exist_ok: true` consolidates `create_dir_all`).
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn mkdir(
        &self,
        *,
        parents: bool = false,
        exist_ok: bool = true,
        perms: FilePermissions = FilePermissions.DEFAULT_DIR,
    ): unit!FsError;

    /| Unlinks a file or symlink at `self` (`missing_ok: true` ignores `.NotFound`).
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn unlink(&self, *, missing_ok: bool = false): unit!FsError;

    /| Removes an empty directory at `self`.
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn rmdir(&self): unit!FsError;

    /| Recursively deletes `self` via TOCTOU-safe descriptor-relative `unlinkat` (`CVE-2022-21658` immune!).
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn remove_tree(&self, *, missing_ok: bool = false): unit!FsError;

    /| Copies a single file to `dst` via 3-tier CoW (`Reflink` -> `Hardlink` -> `copy_file_range`/`fcopyfile`).
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn copy_to(&self, dst: Path, /, *, options: CopyOptions = CopyOptions { .. }): MaterializeMethod!FsError;

    /| Recursively clones directory tree `self` to `dst` via iterative descriptor-relative CoW (`follow_symlinks: false` default).
    @std_cap_boundary(emits: .FS | .ALLOC | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn copy_tree_to(&self, dst: Path, /, *, options: CopyOptions = CopyOptions { .. }): u64!FsError;

    /| Atomically renames `self` to `dst` (`cross_device_fallback: true` copies + removes on `EXDEV`).
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn rename_to(
        &self,
        dst: Path,
        /,
        *,
        replace_existing: bool = true,
        cross_device_fallback: bool = false,
    ): unit!FsError;

    /| Resolves symlinks, canonical APFS/NTFS casing, and relative segments on disk (`AGENTS.md` §6).
    @std_cap_boundary(emits: .FS | .ALLOC | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn resolve_path(&self): PathBuf!FsError;

    /| Arena-backed counterpart to [`Path.resolve_path`].
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn resolve_path_in(&self, arena: &mut Arena, /): Path!FsError;

    /| Creates missing target/parent directories (`kind`) if absent, then resolves canonically (`AGENTS.md` §6).
    @std_cap_boundary(emits: .FS | .ALLOC | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn resolve_or_create_path(
        &self,
        *,
        kind: CreateTargetKind = .Dir,
        perms: FilePermissions = FilePermissions.DEFAULT_DIR,
    ): PathBuf!FsError;

    /| Launches an iterative, bounded-depth descriptor-relative directory walk rooted at `self`.
    /|
    /| : max_depth: Optional depth bound (`None` defaults to [`MAX_WALK_DEPTH`] = `512`; `Some(0)` yields nothing).
    /| : follow_symlinks: Traverses directory symlinks with `(dev, ino)` cycle checking (`.FilesystemLoop`).
    /| : skip_hidden: Skips dotfiles and Windows `FILE_ATTRIBUTE_HIDDEN` entries.
    /| : sort_entries: Sorts sibling entries lexicographically for deterministic cross-OS output.
    /| => `@linear` [`WalkIter`] yielding `(path, info, inode_or_file_id)` inside [`WalkEntry`].
    @std_cap_boundary(emits: .FS | .ALLOC | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn walk(
        &self,
        *,
        max_depth: usize? = .None,
        follow_symlinks: bool = false,
        skip_hidden: bool = false,
        sort_entries: bool = false,
    ): WalkIter!FsError;

    /| Evaluates non-backtracking `pattern` relative to directory `self`, pruning non-matching subtrees before `openat`.
    @std_cap_boundary(emits: .FS | .ALLOC | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn glob(
        &self,
        pattern: str,
        /,
        *,
        follow_symlinks: bool = false,
        skip_hidden: bool = false,
    ): GlobIter!FsError;

    /| Shorthand for `self.glob(f"**/{sub_pattern}")` matching at any depth beneath `self`.
    @std_cap_boundary(emits: .FS | .ALLOC | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn rglob(
        &self,
        sub_pattern: str,
        /,
        *,
        follow_symlinks: bool = false,
        skip_hidden: bool = false,
    ): GlobIter!FsError;
}

// --- `@linear` RAII / Explicit-Cleanup Temporary Sandboxes (`TempDir` & `TempFile`) ---

impl TempDir {
    /| Creates an exclusive `0o700` temporary directory using `Context.rng` (`SimVfs` under `--sim`).
    /|
    /| : parent: Optional parent directory (`None` uses [`Path.temp_dir`]).
    /| : prefix: Human-readable ASCII prefix prepended before the 26-char Base32 random suffix.
    /| : strict_owner_acl: Stamps an explicit token-User-SID DACL on Windows even inside `%LOCALAPPDATA%\Temp`.
    /| => `@linear` [`TempDir`] holding both its [`PathBuf`] and an open [`Dir`] capability handle.
    @std_cap_boundary(emits: .FS | .ENV | .ALLOC | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn create(
        *,
        parent: Path? = .None,
        prefix: str = "cx-tmp-",
        strict_owner_acl: bool = false,
    ): TempDir!FsError;

    /| Borrows the temporary directory's filesystem [`Path`] (`tmp.path() / "main.cx"`).
    @no_alloc @no_panic @must_use
    pub fn path(&self): Path => self.path_buf.as_path();

    /| Borrows the pinned capability [`Dir`] handle (`tmp.dir().open_file_beneath(…)`).
    @no_alloc @no_panic @must_use
    pub fn dir(&self): &Dir => &self.dir_handle;

    /| Closes the handle and recursively deletes the sandbox via TOCTOU-safe `remove_tree`.
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn cleanup(own self): unit!FsError;

    /| Best-effort infallible cleanup suitable for `defer tmp.cleanup_silent();` / `errdefer`.
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    @no_panic
    pub fn cleanup_silent(own self);

    /| Disarms automatic deletion, closes the directory handle, and returns the surviving [`PathBuf`].
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    @must_use
    pub fn persist(own self): PathBuf;
}

impl TempFile {
    /| Creates an exclusive `0o600` (`O_CREAT | O_EXCL` / `CREATE_NEW`) named temporary file using `Context.rng`.
    @std_cap_boundary(emits: .FS | .ENV | .ALLOC | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn create(
        *,
        parent: Path? = .None,
        prefix: str = "cx-tmp-",
        suffix: str = ".tmp",
    ): TempFile!FsError;

    /| Borrows the temporary file's [`Path`].
    @no_alloc @no_panic @must_use
    pub fn path(&self): Path => self.path_buf.as_path();

    /| Borrows the open [`File`] handle mutably for streaming writes and reads.
    @no_alloc @no_panic @must_use
    pub fn file_mut(&mut self): &mut File => &mut self.file_handle;

    /| Closes and unlinks the temporary file (`defer tmp_file.cleanup_silent();`).
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    @no_panic
    pub fn cleanup_silent(own self);

    /| Flushes, atomically renames (`UnlinkAndReplace`) the temp file onto `dst`, and consumes `self`.
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    pub fn persist_to(own self, dst: Path, /, *, durability: DurabilityMode = .CrashSafe): unit!FsError;

    /| Disarms deletion, closes the open [`File`] handle, and returns the surviving [`PathBuf`].
    @std_cap_boundary(emits: .FS | .BLOCKING_SYNC, clears: .FFI | .UNSAFE_OP)
    @must_use
    pub fn persist(own self): PathBuf;
}
```

---

### 2.4 Tier-2 Unified Slice and Line Diffing Module (stdlib/cx/diff.cx)

```cx
/# Histogram + Linear-Space Myers `O(ND)` Diffing and Unified Hunk Formatter
/#
/# Shared `PURE` zero-GC diff kernel powering `cx/test.assert_eq`, `corex fmt --check`,
/# `corex upgrade --diff`, and `Phase 12` differential oracle diagnostics (`STD-09`).

use cx/io.{IoError, Writer};
use cx/mem.Arena;

// ---------------------------------------- TYPES ----------------------------------------

/| Diff algorithm selector (`.Histogram` is faster on structured code and prevents brace misalignment).
@derive(Copy, Equatable, Debug)
pub enum DiffAlgorithm: u8 {
    /| Anchors on lowest-frequency common tokens (`<= 64` occurrences), falling back to linear-space Myers.
    Histogram = 0,
    /| Exact minimal-edit-distance Eugene Myers (1986 §4) `O((N + M)D)` linear-space divide-and-conquer.
    MyersMinimal = 1,
}

/| Edit operation tag inside a contiguous [`DiffOp`] run.
@derive(Copy, Equatable, Debug)
pub enum DiffOpKind: u8 {
    /| Unchanged slice `old[old_idx .. old_idx + len] == new[new_idx .. new_idx + len]`.
    Equal = 0,
    /| Deleted slice `old[old_idx .. old_idx + len]`.
    Delete = 1,
    /| Inserted slice `new[new_idx .. new_idx + len]`.
    Insert = 2,
}

/| Compact `16 B` run-length-encoded edit operation.
@repr(C) @derive(Copy, Equatable, Debug)
pub struct DiffOp {
    pub kind: DiffOpKind,
    _pad: [u8; 3] = [0_u8; 3],
    pub old_idx: u32,
    pub new_idx: u32,
    pub len: u32,
}

/| Configuration for unified line diff formatting (`write_unified_diff`).
@derive(Copy, Equatable, Debug)
pub struct UnifiedDiffOptions {
    /| Algorithm used to compute the edit script (`.Histogram` default).
    pub algorithm: DiffAlgorithm = .Histogram,
    /| Number of surrounding unchanged context lines per `@@` hunk (`3` standard).
    pub context_lines: u16 = 3_u16,
    /| Apply Git's blank-line/indent slider heuristic for clean function boundaries.
    pub indent_heuristic: bool = true,
    /| Maximum Myers diagonal search effort before midpoint split (`4096` guards adversarial `O(N^2)` inputs).
    pub max_myers_d: u16 = 4096_u16,
}

// ------------------------------------- PUBLIC API --------------------------------------

/| Computes a coalesced edit script comparing `old_items` and `new_items` inside `arena`.
@must_use
pub fn diff_slices_in[T: Equatable & Hash](
    arena: &mut Arena,
    old_items: &[T],
    new_items: &[T],
    /,
    *,
    algorithm: DiffAlgorithm = .Histogram,
    max_myers_d: u16 = 4096_u16,
): &[DiffOp];

/| Splits `old_text` and `new_text` on `\n` / `\r\n`, runs Histogram+Myers + indent-slider, and streams unified diff hunks to `out`.
pub fn write_unified_diff(
    out: &mut Writer,
    old_text: str,
    new_text: str,
    /,
    *,
    old_label: str = "a",
    new_label: str = "b",
    options: UnifiedDiffOptions = UnifiedDiffOptions { .. },
): bool!IoError;

/| Formats a unified diff string directly into `arena` (`""` when `old_text == new_text`).
@must_use
pub fn unified_diff_in(
    arena: &mut Arena,
    old_text: str,
    new_text: str,
    /,
    *,
    old_label: str = "a",
    new_label: str = "b",
    options: UnifiedDiffOptions = UnifiedDiffOptions { .. },
): str;
```

---

### 2.5 Tier-2 Constant-Time RFC 4648 Hex and Base64 Codecs (stdlib/cx/encoding.cx)

```cx
/# Constant-Time Branchless `RFC 4648` Hex and Canonical Base64 Codecs (`0 B` `.rodata` LUTs)
/#
/# Provides cache-timing-immune hex and Base64 encoding/decoding with strict `RFC 4648` §3.5
/# canonical zero-padding-bit enforcement (`STD-09`).

use cx/col.Vec;
use cx/mem.Arena;
use cx/str.String;

// ---------------------------------------- TYPES ----------------------------------------

/| Failure modes for [`Hex`] decoding and fixed-buffer encoding.
@derive(Copy, Equatable, Debug)
pub enum HexError: u8 {
    /| Input length is odd (`len % 2 != 0`) or mismatches `2 * N` in [`Hex.decode_exact`].
    OddLength = 1,
    /| Byte outside `[0-9a-fA-F]` encountered.
    InvalidHexByte = 2,
    /| Destination slice capacity is smaller than required output length.
    OutputBufferTooSmall = 3,
}

/| `RFC 4648` Base64 alphabet and padding variants consolidated via keyword argument `variant`.
@derive(Copy, Equatable, Debug)
pub enum Base64Variant: u8 {
    /| `RFC 4648` §4 Standard (`+`, `/`) with mandatory `=` padding (`OSC 52`, MIME, PEM, WebSocket).
    Standard = 0,
    /| `RFC 4648` §4 Standard (`+`, `/`) without `=` padding.
    StandardUnpadded = 1,
    /| `RFC 4648` §5 URL/Filename-safe (`-`, `_`) with mandatory `=` padding.
    UrlSafe = 2,
    /| `RFC 4648` §5 URL/Filename-safe (`-`, `_`) without `=` padding (JWT, JWS, CAS slugs).
    UrlSafeUnpadded = 3,
}

/| Failure modes for [`Base64`] decoding and fixed-buffer encoding.
@derive(Copy, Equatable, Debug)
pub enum Base64Error: u8 {
    /| Input length cannot represent valid Base64 (`len % 4 == 1` or missing required `=` padding).
    InvalidLength = 1,
    /| Character outside the selected [`Base64Variant`] alphabet encountered.
    InvalidCharacter = 2,
    /| Non-zero unused trailing padding bits (`RFC 4648` §3.5 malleability violation, e.g., `TR==` vs. `TQ==`).
    NonCanonicalPaddingBits = 3,
    /| Destination slice capacity is smaller than required output length.
    OutputBufferTooSmall = 4,
}

/| Namespace unit struct for constant-time `RFC 4648` §8 hexadecimal codecs.
pub struct Hex {}

/| Namespace unit struct for constant-time `RFC 4648` §4–5 Base64 codecs.
pub struct Base64 {}

// ------------------------------------- PUBLIC API --------------------------------------

impl Hex {
    /| Encodes `src` into `dst` (`dst.len() >= src.len() * 2`) in branchless constant time.
    /|
    /| : src: Input binary slice.
    /| : dst: Destination ASCII buffer.
    /| : upper: Emits `'A'..'F'` instead of `'a'..'f'` when `true`.
    /| => Validated UTF-8 `str` subslice of `dst`.
    /| ! OutputBufferTooSmall: `dst.len() < src.len() * 2`.
    @no_alloc @no_panic
    pub fn encode_into(src: &[u8], dst: &mut [u8], /, *, upper: bool = false): str!HexError;

    /| Encodes `src` into a `24 B` SSO [`String`].
    @must_use
    pub fn encode(src: &[u8], /, *, upper: bool = false): String;

    /| Arena-backed hex encoder returning a borrowed `str`.
    @must_use
    pub fn encode_in(arena: &mut Arena, src: &[u8], /, *, upper: bool = false): str;

    /| Decodes `hex_text` into `dst` (`dst.len() >= hex_text.len() / 2`) in branchless constant time.
    /|
    /| : hex_text: Even-length ASCII hexadecimal slice.
    /| : dst: Destination byte buffer.
    /| => Number of decoded bytes written (`hex_text.len() / 2`).
    /| ! OddLength: `hex_text.len() % 2 != 0`.
    /| ! InvalidHexByte: Non-hexadecimal character encountered.
    /| ! OutputBufferTooSmall: `dst.len() < hex_text.len() / 2`.
    @no_alloc @no_panic
    pub fn decode_into(hex_text: str, dst: &mut [u8], /): usize!HexError;

    /| Decodes an exact `2 * N`-character hex string into `[u8; N]` (`0` heap allocations!).
    @no_alloc @no_panic
    pub fn decode_exact[const N: usize](hex_text: str, /): ([u8; N])!HexError;
}

impl Base64 {
    /| Computes the exact encoded ASCII byte length for `raw_len` bytes under `variant`.
    @no_alloc @no_panic @must_use
    pub comptime fn encoded_len(raw_len: usize, /, *, variant: Base64Variant = .Standard): usize;

    /| Computes an upper bound (`(enc_len / 4) * 3 + 2`) on decoded bytes for `enc_len`.
    @no_alloc @no_panic @must_use
    pub comptime fn max_decoded_len(enc_len: usize, /): usize => (enc_len / 4_usize) * 3_usize + 2_usize;

    /| Encodes `src` into `dst` in branchless constant time (used by `cx/ansi` `OSC 52` 57-byte stack chunks).
    @no_alloc @no_panic
    pub fn encode_into(
        src: &[u8],
        dst: &mut [u8],
        /,
        *,
        variant: Base64Variant = .Standard,
    ): str!Base64Error;

    /| Encodes `src` into an owned [`String`] (`<= 23 B` inline SSO).
    @must_use
    pub fn encode(src: &[u8], /, *, variant: Base64Variant = .Standard): String;

    /| Decodes `encoded` into `dst` in constant time, rejecting `RFC 4648` §3.5 malleable pad bits when `strict_canonical` is `true`.
    /|
    /| : encoded: Base64 ASCII text.
    /| : dst: Destination binary slice.
    /| : variant: Alphabet and padding variant.
    /| : strict_canonical: Rejects non-zero trailing pad bits (`TR==`, `TWF=`) when `true`.
    /| => Exact decoded byte length written into `dst`.
    /| ! InvalidLength: Malformed `len % 4 == 1` or missing required `=`.
    /| ! InvalidCharacter: Character outside selected alphabet.
    /| ! NonCanonicalPaddingBits: Unused trailing pad bits are non-zero.
    /| ! OutputBufferTooSmall: `dst` cannot hold decoded payload.
    @no_alloc @no_panic
    pub fn decode_into(
        encoded: str,
        dst: &mut [u8],
        /,
        *,
        variant: Base64Variant = .Standard,
        strict_canonical: bool = true,
    ): usize!Base64Error;

    /| Decodes `encoded` into a newly allocated `Vec[u8]`.
    pub fn decode(
        encoded: str,
        /,
        *,
        variant: Base64Variant = .Standard,
        strict_canonical: bool = true,
    ): Vec[u8]!Base64Error;
}
```

---

### 2.6 Tier-2 Zero-Copy RFC 3986 URI and RFC 8089 / LSP file:// Codec (stdlib/cx/uri.cx)

```cx
/# Zero-Copy `RFC 3986` URI Parser, Percent-Encoding, and `RFC 8089` / LSP 3.17 `file://` Bridge
/#
/# Retires Python `urlparse`'s obsolete `;params` split in favor of a strict, zero-allocation
/# `48 B` `RFC 3986` [`Uri`] view (`CVE-2025-0938` IPv6-hardened) and safe `file://` <-> [`Path`] codecs.

use cx/io.{IoError, Writer};
use cx/mem.{Arena, Span16};
use cx/path.{Path, PathBuf};
use cx/str.String;

// ---------------------------------------- TYPES ----------------------------------------

/| Validation and streaming errors returned by [`Uri.parse`], [`percent_decode_in`], and [`Path`] file-URI methods.
@derive(Copy, Equatable, From, Debug)
pub enum UriError {
    /| Input is empty, exceeds `65,535` bytes, or contains ASCII control characters (`<= 0x1F` or `0x7F`).
    InvalidControlOrLength,
    /| Missing or malformed `RFC 3986` §3.1 scheme (`ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )`).
    InvalidScheme,
    /| Unmatched `[` / `]` in host (`CVE-2025-0938` spoofing defense) or invalid port `> 65535`.
    InvalidAuthority,
    /| Truncated or non-hex `%XX` escape sequence, or forbidden `%00` / `%2F` / `%5C` in `file://` URI.
    InvalidPercentEscape,
    /| URI scheme is not `file:`, non-local authority on POSIX, query/fragment present, or non-absolute path.
    InvalidFileUri,
    /| Path is not absolute or contains unencodable ill-formed surrogates for `to_file_uri`.
    NotAbsolutePath,
    /| Underlying [`Writer`] failed while streaming URI bytes.
    Io(IoError),
}

/| Character-set presets for `RFC 3986` percent-encoding.
@derive(Copy, Equatable, Debug)
pub enum PercentEncodeSet: u8 {
    /| `RFC 3986` §2.3 unreserved only (`A-Z a-z 0-9 - . _ ~`; encodes `/`, `?`, `&`, `=`, `#`, ` `).
    Component = 0,
    /| Preserves `/` and unreserved + path sub-delims (`file://` & URL path construction).
    PathPreservingSlashes = 1,
    /| Encodes query key/value components (`+` or `%20` controlled via `space_as_plus`).
    QueryValue = 2,
}

/| Packed flags on [`Uri`] indicating optional component presence (`0` extra `Option` padding bytes!).
@derive(Copy, Equatable, Debug)
pub bit_field UriFlags: u16 {
    pub has_scheme: bool,
    pub has_authority: bool,
    pub has_userinfo: bool,
    pub has_port: bool,
    pub has_query: bool,
    pub has_fragment: bool,
    pub is_ipv6_host: bool,
    _: 9 = 0,
}

/| Zero-copy `48 B` (`40 B` on `wasm32`) `RFC 3986` 5-component URI view borrowing directly from `raw`.
@repr(C) @derive(Copy, Equatable, Debug)
pub struct Uri {
    raw: str,
    scheme_span: Span16,
    userinfo_span: Span16,
    host_span: Span16,
    path_span: Span16,
    query_span: Span16,
    fragment_span: Span16,
    port_num: u16,
    flags: UriFlags,
    @cfg(target.ptr_width == 64) _pad: u32 = 0_u32,
}

// ------------------------------------- PUBLIC API --------------------------------------

impl Uri {
    /| Parses and validates an `RFC 3986` URI or relative reference in `0` heap allocations.
    @no_alloc @no_panic
    pub fn parse(raw: str, /): Uri!UriError;

    /| Returns the raw scheme slice (`"https"`, `"file"`, or `None` for relative references).
    @no_alloc @no_panic @must_use
    pub fn scheme(&self): str?;

    /| Returns the host slice (strips outer `[` `]` on IPv6 literals, e.g., `"::1"` for `"[::1]:8080"`).
    @no_alloc @no_panic @must_use
    pub fn host(&self): str?;

    /| Returns the validated `0..=65535` port number when explicitly present.
    @no_alloc @no_panic @must_use
    pub fn port(&self): u16? => if self.flags.has_port => .Some(self.port_num) else .None;

    /| Returns the deprecated `userinfo` subcomponent when present (`RFC 3986` §3.2.1).
    @no_alloc @no_panic @must_use
    pub fn userinfo(&self): str?;

    /| Returns the raw (un-decoded) path component (`""` when empty; includes `;` segment params per `RFC 3986`).
    @no_alloc @no_panic @must_use
    pub fn path_raw(&self): str;

    /| Returns the raw query string after `?` (`None` when `?` is absent).
    @no_alloc @no_panic @must_use
    pub fn query_raw(&self): str?;

    /| Returns the raw fragment after `#` (`None` when `#` is absent).
    @no_alloc @no_panic @must_use
    pub fn fragment_raw(&self): str?;
}

/| Streams `RFC 3986` percent-encoded `input` directly to `out` with `0` heap allocations.
@no_alloc
pub fn write_percent_encoded(
    out: &mut Writer,
    input: &[u8],
    /,
    *,
    encode_set: PercentEncodeSet = .Component,
    space_as_plus: bool = false,
): unit!IoError;

/| Decodes `%XX` escapes into `arena` (`0`-alloc borrow when `encoded` contains no `%` or `+`!).
pub fn percent_decode_in(
    arena: &mut Arena,
    encoded: str,
    /,
    *,
    plus_as_space: bool = false,
    reject_nul: bool = true,
): (&[u8])!UriError;

// --- `RFC 8089` + VS Code LSP 3.17 `DocumentUri` `file://` <-> `Path` Extensions ---

impl Path {
    /| Decodes an `RFC 8089` / LSP 3.17 `file://` URI into an OS [`PathBuf`] (`c%3A`, `localhost`, & Win32 UNC safe).
    pub fn from_file_uri(uri_text: str, /): PathBuf!UriError;

    /| Arena-backed counterpart to [`Path.from_file_uri`].
    pub fn from_file_uri_in(arena: &mut Arena, uri_text: str, /): Path!UriError;

    /| Streams `self` as a canonical `RFC 8089` `file://` URI into `out` (`0` heap allocs; used by `OSC 7` / `OSC 8`).
    @no_alloc
    pub fn write_file_uri(self, out: &mut Writer, /, *, host: str = ""): unit!UriError;

    /| Formats absolute `self` into an owned `RFC 8089` `file://` URI [`String`].
    pub fn to_file_uri(self, *, host: str = ""): String!UriError;
}
```

---

### 2.7 Surgical High-Leverage Extensions to cx/str and cx/col

```cx
/# Additions to `stdlib/cx/str.cx` (`partition`, `rpartition`, `dedent`, `indent`, ASCII case)

impl str {
    /| Splits `self` around the first occurrence of non-empty `sep` in 1 `@no_alloc @no_panic` pass.
    /| => `(before, sep, after)` on match, or `(self, "", "")` when `sep` is not found.
    @no_alloc @no_panic @must_use
    pub fn partition(self, sep: str, /): (str, str, str);

    /| Splits `self` around the last occurrence of non-empty `sep` in 1 `@no_alloc @no_panic` pass.
    /| => `(before, sep, after)` on match, or `("", "", self)` when `sep` is not found.
    @no_alloc @no_panic @must_use
    pub fn rpartition(self, sep: str, /): (str, str, str);

    /| Returns a `24 B` SSO [`String`] with ASCII `'A'..'Z'` mapped to `'a'..'z'`.
    @must_use
    pub fn to_ascii_lowercase(self): String;

    /| Returns a `24 B` SSO [`String`] with ASCII `'a'..'z'` mapped to `'A'..'Z'`.
    @must_use
    pub fn to_ascii_uppercase(self): String;
}

/| Strips common leading horizontal whitespace across non-blank lines into `arena` (`0` alloc if prefix is empty!).
@must_use
pub fn dedent_in(arena: &mut Arena, text: str, /): str;

/| Owned [`String`] counterpart to [`dedent_in`].
@must_use
pub fn dedent(text: str, /): String;

/| Streams `text` to `out`, prepending `prefix` to every non-blank line (or all lines when `indent_empty_lines` is `true`).
@no_alloc
pub fn write_indented(
    out: &mut Writer,
    text: str,
    prefix: str,
    /,
    *,
    indent_empty_lines: bool = false,
): unit!IoError;

/| Arena-backed counterpart to [`write_indented`].
@must_use
pub fn indent_in(
    arena: &mut Arena,
    text: str,
    prefix: str,
    /,
    *,
    indent_empty_lines: bool = false,
): str;
```

```cx
/# Additions to `stdlib/cx/col.cx` (`chunk_by`, `dedup_by`, `binary_search_by_key`, `zip`, `increment_count`)

/| Zero-allocation iterator partitioning `slice` into maximal runs where `same_group(&a[i-1], &a[i])` holds.
@no_alloc @no_panic @must_use
pub fn chunk_by[T](slice: &[T], same_group: fn(&T, &T): bool, /): ChunkByIter[T];

/| Coalesces consecutive duplicate elements in place using `same_bucket(&candidate, &mut kept)`, returning unique prefix length.
@no_alloc
pub fn dedup_by[T](slice: &mut [T], same_bucket: |&T, &mut T|: bool, /): usize;

/| Binary-searches `slice` ordered by `key_fn`, returning `.Ok(idx)` on match or `.Err(insert_idx)` on miss.
@no_alloc @no_panic
pub fn binary_search_by_key[T, K: Comparable](
    slice: &[T],
    target: &K,
    key_fn: |&T|: K,
    /,
): usize!usize =>
    binary_search_by(slice, |elem: &T|: Ordering => key_fn(elem).cmp(target));

/| Lockstep zero-allocation iterator over `(&A, &B)` pairs up to `min(left.len(), right.len())`.
@no_alloc @no_panic @must_use
pub fn zip[A, B](left: &[A], right: &[B], /): ZipSliceIter[A, B];

impl[K: Equatable & Hash, H: Hasher] Map[K, u64, H] {
    /| Increments `key`'s counter by `delta` (inserting `delta` if absent) and returns the updated count (`collections.Counter` idiom).
    pub fn increment_count(&mut self, key: own K, /, delta: u64 = 1_u64): u64 {
        let count_ref = self.get_or_insert_with(own key, ||: u64 => 0_u64);
        count_ref.* +|= delta;
        return count_ref.*;
    }
}
```

---

## 3. Concrete Algorithmic and Cross-OS Reference Implementations

### 3.1 Cross-OS Path and PathBuf Joiner, join_beneath, and Sealed Compiler Seam

#### A. Sealed Nominal `/` & `/=` Hook in Stage-0 TypeChecker & HIR (`stage0/src/type_system.zig`)

```zig
//! CoreX Stage-0 Compiler – Sealed Nominal `.slash` and `.slash_eq` Seam on `Path` / `PathBuf`
//! Preserves `123 / 128` `TokenKind` budget with zero general user operator overloading (`ADR-STD09-D`).

pub const PathSlashLowering = enum(u8) {
    none = 0,
    /// `Path / seg` or named lvalue `path_buf / seg` -> `cx.path.Path.join(lhs.as_path(), rhs.as_path())`
    borrow_join = 1,
    /// Temporary rvalue `(Path("a") / "b") / "c"` -> `cx.path.PathBuf.join_owned(own lhs, rhs.as_path())`
    owned_rvalue_join = 2,
    /// `buf /= seg;` -> `cx.path.PathBuf.push(&mut buf, rhs.as_path())`
    in_place_push = 3,
};

pub fn classifySealedPathSlash(
    self: *TypeChecker,
    lhs_node: NodeIndex,
    lhs_ty: TypeId,
    rhs_ty: TypeId,
    is_compound_assign: bool,
) !?struct { out_ty: TypeId, mode: PathSlashLowering } {
    const is_lhs_path = (lhs_ty == self.known_types.cx_path);
    const is_lhs_buf = (lhs_ty == self.known_types.cx_path_buf or
        self.pool.isMutRefTo(lhs_ty, self.known_types.cx_path_buf));
    if (!is_lhs_path and !is_lhs_buf) {
        if (lhs_ty == TypeId.str_ty and rhs_ty == TypeId.str_ty) {
            self.emitStrSlashHint(lhs_node); // Attaches help note: wrap LHS in `Path("…")` on E0405
        }
        return null;
    }
    if (!self.isValidPathSegmentType(rhs_ty)) return null;

    if (is_compound_assign) {
        if (!is_lhs_buf or !self.isMutableLvalue(lhs_node)) return error.ImmutablePathBufAssign;
        return .{ .out_ty = TypeId.unit_ty, .mode = .in_place_push };
    }
    const is_owned_rvalue = (lhs_ty == self.known_types.cx_path_buf) and !self.isPlaceExpr(lhs_node);
    return .{
        .out_ty = self.known_types.cx_path_buf,
        .mode = if (is_owned_rvalue) .owned_rvalue_join else .borrow_join,
    };
}
```

#### B. Cross-OS Algebraic Joiner (`POSIX`, `Windows Drive/UNC/\\?\`) and `join_beneath` (`stdlib/cx/path.cx`)

```cx
/# Reference Implementation: Cross-OS Algebraic `Path` / `PathBuf` `/` Joiner & `join_beneath`

// -------------------------------------- INTERNALS --------------------------------------

@derive(Copy, Equatable)
enum WinPrefixKind: u8 {
    None = 0,
    Disk = 1,
    Unc = 2,
    VerbatimDisk = 3,
    VerbatimUnc = 4,
    Verbatim = 5,
    DeviceNs = 6,
}

@derive(Copy)
struct ParsedWinPath {
    kind: WinPrefixKind,
    drive_upper: u8,
    prefix_bytes: &[u8],
    has_root: bool,
    rel_bytes: &[u8],
}

/| Returns `true` if `byte` is a directory separator on the active target (or portable `/` on Windows).
@no_alloc @no_panic
fn is_sep_byte(byte: u8, is_verbatim: bool, /): bool =>
    if target.os == .Windows => byte == b'\\' or (not is_verbatim and byte == b'/')
    else byte == b'/';

/| Converts ASCII `'a'..'z'` to `'A'..'Z'` branchlessly.
@no_alloc @no_panic
fn ascii_upper(byte: u8, /): u8 =>
    if byte >= b'a' and byte <= b'z' => byte - 32_u8 else byte;

/| Parses Windows drive, UNC, `\\?\`, and `\\.\` prefixes in `O(prefix_len)` without allocating.
@no_alloc @no_panic
fn parse_win_path(raw: &[u8], /): ParsedWinPath {
    let n = raw.len();
    if n >= 4_usize and is_sep_byte(raw[0], false) and is_sep_byte(raw[1], false)
        and (raw[2] == b'?' or raw[2] == b'.') and is_sep_byte(raw[3], false)
    {
        let is_device = raw[2] == b'.';
        if not is_device and n >= 8_usize
            and ascii_upper(raw[4]) == b'U' and ascii_upper(raw[5]) == b'N'
            and ascii_upper(raw[6]) == b'C' and raw[7] == b'\\'
        {
            var idx: usize = 8_usize;
            while idx < n and raw[idx] != b'\\' { idx += 1_usize; }
            var share_end = if idx < n => idx + 1_usize else n;
            while share_end < n and raw[share_end] != b'\\' { share_end += 1_usize; }
            let rest_start = if share_end < n => share_end + 1_usize else n;
            return ParsedWinPath {
                kind: .VerbatimUnc,
                drive_upper: 0_u8,
                prefix_bytes: raw[0..share_end],
                has_root: true,
                rel_bytes: raw[rest_start..n],
            };
        }
        if not is_device and n >= 6_usize and ascii_upper(raw[4]) >= b'A'
            and ascii_upper(raw[4]) <= b'Z' and raw[5] == b':'
        {
            let has_root = n >= 7_usize and raw[6] == b'\\';
            let rest_start = if has_root => 7_usize else 6_usize;
            return ParsedWinPath {
                kind: .VerbatimDisk,
                drive_upper: ascii_upper(raw[4]),
                prefix_bytes: raw[0..6],
                has_root,
                rel_bytes: raw[rest_start..n],
            };
        }
        var end_label: usize = 4_usize;
        while end_label < n and raw[end_label] != b'\\' { end_label += 1_usize; }
        let rest_start = if end_label < n => end_label + 1_usize else n;
        return ParsedWinPath {
            kind: if is_device => .DeviceNs else .Verbatim,
            drive_upper: 0_u8,
            prefix_bytes: raw[0..end_label],
            has_root: true,
            rel_bytes: raw[rest_start..n],
        };
    }

    if n >= 2_usize and is_sep_byte(raw[0], false) and is_sep_byte(raw[1], false)
        and (n == 2_usize or not is_sep_byte(raw[2], false))
    {
        var srv_end: usize = 2_usize;
        while srv_end < n and not is_sep_byte(raw[srv_end], false) { srv_end += 1_usize; }
        if srv_end > 2_usize and srv_end + 1_usize < n {
            var sh_end = srv_end + 1_usize;
            while sh_end < n and not is_sep_byte(raw[sh_end], false) { sh_end += 1_usize; }
            if sh_end > srv_end + 1_usize {
                let rest_start = if sh_end < n => sh_end + 1_usize else n;
                return ParsedWinPath {
                    kind: .Unc,
                    drive_upper: 0_u8,
                    prefix_bytes: raw[0..sh_end],
                    has_root: true,
                    rel_bytes: raw[rest_start..n],
                };
            }
        }
    }

    if n >= 2_usize and ascii_upper(raw[0]) >= b'A' and ascii_upper(raw[0]) <= b'Z' and raw[1] == b':' {
        let has_root = n >= 3_usize and is_sep_byte(raw[2], false);
        var rest_start: usize = if has_root => 3_usize else 2_usize;
        while rest_start < n and is_sep_byte(raw[rest_start], false) { rest_start += 1_usize; }
        return ParsedWinPath {
            kind: .Disk,
            drive_upper: ascii_upper(raw[0]),
            prefix_bytes: raw[0..2],
            has_root,
            rel_bytes: raw[rest_start..n],
        };
    }

    if n >= 1_usize and is_sep_byte(raw[0], false) {
        var idx: usize = 1_usize;
        while idx < n and is_sep_byte(raw[idx], false) { idx += 1_usize; }
        return ParsedWinPath {
            kind: .None,
            drive_upper: 0_u8,
            prefix_bytes: &[],
            has_root: true,
            rel_bytes: raw[idx..n],
        };
    }

    return ParsedWinPath {
        kind: .None,
        drive_upper: 0_u8,
        prefix_bytes: &[],
        has_root: false,
        rel_bytes: raw,
    };
}

/| Appends normalized separator-collapsed segments of `rel` onto `out` (folding `.`/`..` when `fold_dots` is `true`).
fn append_clean_rel_segments(out: &mut PathBuf, rel: &[u8], min_len: usize, fold_dots: bool, /) {
    var cursor: usize = 0_usize;
    while cursor < rel.len() {
        while cursor < rel.len() and is_sep_byte(rel[cursor], false) { cursor += 1_usize; }
        var seg_end = cursor;
        while seg_end < rel.len() and not is_sep_byte(rel[seg_end], false) { seg_end += 1_usize; }
        let seg = rel[cursor..seg_end];
        cursor = seg_end;
        if seg.is_empty() { continue; }

        if fold_dots {
            if seg == b"." { continue; }
            if seg == b".." and out.len() > min_len {
                _ = out.pop();
                continue;
            }
        }
        let cur_len = out.len();
        if cur_len > 0_usize and out.as_os_bytes()[cur_len - 1_usize] != MAIN_SEPARATOR_BYTE
            and not (target.os == .Windows and cur_len == 2_usize and out.as_os_bytes()[1] == b':')
        {
            out.push_raw_byte(MAIN_SEPARATOR_BYTE);
        }
        out.push_raw_slice(seg);
    }
}

/| Cross-OS algebraic `PathBuf.push` backing both `lhs / rhs` and `buf /= rhs`.
pub fn push_algebraic(buf: &mut PathBuf, rhs: Path, /) {
    if rhs.is_empty() {
        buf.trim_trailing_non_root_seps();
        return;
    }
    if buf.is_empty() {
        buf.assign_normalized(rhs);
        return;
    }

    @cfg(target.os != .Windows) {
        let rhs_bytes = rhs.as_os_bytes();
        if rhs_bytes[0] == b'/' {
            buf.clear();
            buf.push_raw_byte(b'/');
            append_clean_rel_segments(buf, rhs_bytes[1..], 1_usize, false);
            return;
        }
        buf.trim_trailing_non_root_seps();
        append_clean_rel_segments(buf, rhs_bytes, 0_usize, false);
        return;
    }

    @cfg(target.os == .Windows) {
        var scratch_lhs: [u8; 512] = [0_u8; 512];
        let lhs_snapshot = buf.copy_to_temp_or_arena(&mut scratch_lhs);
        let lhs_parsed = parse_win_path(lhs_snapshot);
        let rhs_parsed = parse_win_path(rhs.as_os_bytes());

        // Rule 1 & 2: Fully absolute RHS or distinct drive-relative RHS (`D:bar` on `C:\foo`) replaces `buf`.
        let same_drive = (rhs_parsed.kind == .Disk and not rhs_parsed.has_root)
            and (lhs_parsed.kind is (.Disk | .VerbatimDisk))
            and (lhs_parsed.drive_upper == rhs_parsed.drive_upper);

        if (rhs_parsed.kind != .None and rhs_parsed.has_root) or (rhs_parsed.kind != .None and not same_drive) {
            buf.clear();
            buf.write_win_prefix(rhs_parsed);
            let root_floor = buf.len();
            let is_verb = rhs_parsed.kind is (.VerbatimDisk | .VerbatimUnc | .Verbatim);
            append_clean_rel_segments(buf, rhs_parsed.rel_bytes, root_floor, is_verb);
            return;
        }

        // Rule 3: Root-only RHS (`\bar` or `/bar`) keeps LHS prefix and replaces relative tail.
        if rhs_parsed.kind == .None and rhs_parsed.has_root {
            buf.clear();
            var rooted_lhs = lhs_parsed;
            rooted_lhs.has_root = true;
            buf.write_win_prefix(rooted_lhs);
            let root_floor = buf.len();
            let is_verb = lhs_parsed.kind is (.VerbatimDisk | .VerbatimUnc | .Verbatim);
            append_clean_rel_segments(buf, rhs_parsed.rel_bytes, root_floor, is_verb);
            return;
        }

        // Rule 4: Relative or same-drive-relative RHS (`bar` or `C:bar` onto `C:\foo`).
        buf.clear();
        buf.write_win_prefix(lhs_parsed);
        let root_floor = buf.len();
        let is_verb = lhs_parsed.kind is (.VerbatimDisk | .VerbatimUnc | .Verbatim);
        append_clean_rel_segments(buf, lhs_parsed.rel_bytes, root_floor, is_verb);
        append_clean_rel_segments(buf, rhs_parsed.rel_bytes, root_floor, is_verb);
    }
}

/| Untrusted lexical jail (`CWE-22` defense): returns `.None` if `subpath` is rooted, prefixed, or escapes `base`.
@must_use
pub fn join_beneath_lexical(base: Path, subpath: Path, /): PathBuf? {
    let raw = subpath.as_os_bytes();
    if raw.is_empty() { return .Some(base.normalize_lexical()); }
    for byte in raw {
        if byte == 0_u8 { return .None; }
    }
    if subpath.has_root() or subpath.prefix() is .Some(_) {
        return .None;
    }

    var out = base.normalize_lexical();
    let base_floor = out.len();
    var added_depth: usize = 0_usize;
    var cursor: usize = 0_usize;

    while cursor < raw.len() {
        while cursor < raw.len() and (raw[cursor] == b'/' or raw[cursor] == b'\\') {
            cursor += 1_usize;
        }
        var seg_end = cursor;
        while seg_end < raw.len() and raw[seg_end] != b'/' and raw[seg_end] != b'\\' {
            seg_end += 1_usize;
        }
        let seg = raw[cursor..seg_end];
        cursor = seg_end;
        if seg.is_empty() or seg == b"." { continue; }

        if seg == b".." {
            if added_depth == 0_usize { return .None; }
            _ = out.pop();
            added_depth -= 1_usize;
            continue;
        }
        if is_windows_dos_reserved_ascii(seg) { return .None; }

        if out.len() > 0_usize and out.as_os_bytes()[out.len() - 1_usize] != MAIN_SEPARATOR_BYTE {
            out.push_raw_byte(MAIN_SEPARATOR_BYTE);
        }
        out.push_raw_slice(seg);
        added_depth += 1_usize;
    }

    if out.len() < base_floor { return .None; }
    return .Some(out);
}
```

---

### 3.2 Two-Level Russ Cox Linear-Time Non-Backtracking Glob and Pre-openat Subtree Pruner

```cx
/# Reference Implementation: Two-Level Russ Cox `O(|P| + |S|)` Non-Backtracking Glob & Directory Pruner

// -------------------------------------- INTERNALS --------------------------------------

@no_alloc @no_panic
fn fold_byte(byte: u8, ignore_case: bool, /): u8 =>
    if ignore_case and byte >= b'A' and byte <= b'Z' => byte + 32_u8 else byte;

/| Evaluates `[abc]`, `[a-z]`, `[!a-z]`, or `[^a-z]` at `pat[px] == b'['` (unclosed `'['` matches literally).
@no_alloc @no_panic
fn match_char_class(pat: &[u8], px: usize, target_byte: u8, ignore_case: bool, /): (bool, usize) {
    let n = pat.len();
    var idx = px + 1_usize;
    if idx >= n {
        return (target_byte == b'[', px + 1_usize);
    }
    var negate = false;
    if pat[idx] == b'!' or pat[idx] == b'^' {
        negate = true;
        idx += 1_usize;
    }

    let ch = fold_byte(target_byte, ignore_case);
    var matched = false;
    var is_first = true;

    while idx < n {
        var lo = pat[idx];
        if lo == b']' and not is_first {
            return (if negate => not matched else matched, idx + 1_usize);
        }
        is_first = false;
        if lo == b'\\' and idx + 1_usize < n {
            idx += 1_usize;
            lo = pat[idx];
        }
        lo = fold_byte(lo, ignore_case);

        if idx + 2_usize < n and pat[idx + 1_usize] == b'-' and pat[idx + 2_usize] != b']' {
            var hi = pat[idx + 2_usize];
            idx += 3_usize;
            if hi == b'\\' and idx < n {
                hi = pat[idx];
                idx += 1_usize;
            }
            hi = fold_byte(hi, ignore_case);
            if lo <= ch and ch <= hi { matched = true; }
        } else {
            if ch == lo { matched = true; }
            idx += 1_usize;
        }
    }
    return (target_byte == b'[', px + 1_usize);
}

/| Level-1 Russ Cox single-segment non-backtracking `O(|P| + |S|)` matcher (`0` recursion, `0` allocs).
@no_alloc @no_panic
pub fn match_segment_cox(pat: &[u8], name: &[u8], ignore_case: bool, /): bool {
    var px: usize = 0_usize;
    var nx: usize = 0_usize;
    var next_px: usize = 0_usize;
    var next_nx: usize = 0_usize;

    while px < pat.len() or nx < name.len() {
        if px < pat.len() {
            let p_byte = pat[px];
            if p_byte == b'?' {
                if nx < name.len() {
                    let step = utf8_char_step(name, nx);
                    px += 1_usize;
                    nx += step;
                    continue;
                }
            } else if p_byte == b'*' {
                while px + 1_usize < pat.len() and pat[px + 1_usize] == b'*' {
                    px += 1_usize;
                }
                next_px = px;
                next_nx = if nx < name.len() => nx + utf8_char_step(name, nx) else name.len() + 1_usize;
                px += 1_usize;
                continue;
            } else if p_byte == b'[' {
                if nx < name.len() {
                    let (ok, after_px) = match_char_class(pat, px, name[nx], ignore_case);
                    if ok {
                        px = after_px;
                        nx += 1_usize;
                        continue;
                    }
                }
            } else {
                var lit = p_byte;
                var pat_step: usize = 1_usize;
                if lit == b'\\' and px + 1_usize < pat.len() {
                    lit = pat[px + 1_usize];
                    pat_step = 2_usize;
                }
                if nx < name.len() and fold_byte(name[nx], ignore_case) == fold_byte(lit, ignore_case) {
                    px += pat_step;
                    nx += 1_usize;
                    continue;
                }
            }
        }

        // Single backup restart slot: guarantees <= |P| + 2|S| total loop iterations!
        if next_nx > 0_usize and next_nx <= name.len() {
            px = next_px;
            nx = next_nx;
            continue;
        }
        return false;
    }
    return true;
}

/| Extracts up to 64 non-empty component slices onto stack array `out_segs` (`0` heap allocations).
@no_alloc @no_panic
fn split_segments_stack(raw: &[u8], is_pattern: bool, out_segs: &mut [&[u8]; 64], /): usize {
    var count: usize = 0_usize;
    var idx: usize = 0_usize;
    while idx < raw.len() and count < 64_usize {
        while idx < raw.len() and (raw[idx] == b'/' or (not is_pattern and raw[idx] == b'\\')) {
            idx += 1_usize;
        }
        var end = idx;
        while end < raw.len() and raw[end] != b'/' and (is_pattern or raw[end] != b'\\') {
            end += 1_usize;
        }
        let seg = raw[idx..end];
        idx = end;
        if seg.is_empty() or seg == b"." { continue; }
        if is_pattern and seg == b"**" and count > 0_usize and out_segs[count - 1_usize] == b"**" {
            continue;
        }
        out_segs[count] = seg;
        count += 1_usize;
    }
    return count;
}

/| Level-2 non-backtracking inter-segment `**` path matcher (`0` recursion, handles arbitrary multiple `**`).
@no_alloc @no_panic
pub fn match_path_glob_raw(pattern: &[u8], candidate: &[u8], ignore_case: bool, /): bool {
    var p_segs: [&[u8]; 64] = [&[]; 64];
    var n_segs: [&[u8]; 64] = [&[]; 64];
    let p_len = split_segments_stack(pattern, true, &mut p_segs);
    let n_len = split_segments_stack(candidate, false, &mut n_segs);

    var pi: usize = 0_usize;
    var ni: usize = 0_usize;
    var next_pi: usize = 0_usize;
    var next_ni: usize = 0_usize;
    var has_globstar = false;

    while pi < p_len or ni < n_len {
        if pi < p_len {
            let p_seg = p_segs[pi];
            if p_seg == b"**" {
                has_globstar = true;
                next_pi = pi;
                next_ni = ni + 1_usize;
                pi += 1_usize;
                continue;
            }
            if ni < n_len and match_segment_cox(p_seg, n_segs[ni], ignore_case) {
                pi += 1_usize;
                ni += 1_usize;
                continue;
            }
        }
        if has_globstar and next_ni <= n_len {
            pi = next_pi;
            ni = next_ni;
            continue;
        }
        return false;
    }
    return true;
}

/| Pre-`openat` directory feasibility check: returns `false` when NO descendant of `rel_dir` can match `pattern`!
@no_alloc @no_panic
pub fn can_descend_glob_dir(pattern: &[u8], rel_dir: &[u8], ignore_case: bool, /): bool {
    var p_segs: [&[u8]; 64] = [&[]; 64];
    var d_segs: [&[u8]; 64] = [&[]; 64];
    let p_len = split_segments_stack(pattern, true, &mut p_segs);
    let d_len = split_segments_stack(rel_dir, false, &mut d_segs);

    var pi: usize = 0_usize;
    while pi < p_len {
        if p_segs[pi] == b"**" {
            return true; // Any deeper subtree beneath a matched prefix reaching `**` may match
        }
        if pi >= d_len {
            return p_len > d_len; // Descendants at depth `d_len + 1` remain within fixed pattern depth
        }
        if not match_segment_cox(p_segs[pi], d_segs[pi], ignore_case) {
            return false; // Fixed prefix mismatch -> prune before `openat`!
        }
        pi += 1_usize;
    }
    return false; // `d_len >= p_len` with zero `**` -> children at `d_len + 1` are strictly too deep!
}
```

---

### 3.3 Descriptor-Relative TOCTOU-Safe Iterative walk, remove_tree, and @linear TempDir (POSIX + Win32 NT)

```zig
//! Reference Implementation: Descriptor-Relative Iterative `walk` & `remove_tree`
//! (`CVE-2022-21658`, `FIFO` `O_NONBLOCK`, BSD `EMLINK`/`EFTYPE`, and Win32 `IsReparseTagNameSurrogate` Hardened)

const std = @import("std");
const builtin = @import("builtin");

pub const MAX_WALK_DEPTH: usize = 512;

pub const EntryKind = enum(u8) {
    regular_file = 0,
    directory = 1,
    symlink_or_surrogate = 2,
    other = 3,
};

fn isPosixNofollowSymlinkErr(err_code: std.posix.E) bool {
    if (err_code == .LOOP) return true; // Linux, macOS, OpenBSD
    if (@hasField(std.posix.E, "MLINK") and builtin.os.tag == .freebsd and err_code == .MLINK) return true;
    if (@hasField(std.posix.E, "FTYPE") and builtin.os.tag == .netbsd and err_code == .FTYPE) return true;
    return false;
}

/// Windows Reparse-Tag Name-Surrogate Classifier (`winnt.h` `IsReparseTagNameSurrogate`).
/// Returns `true` ONLY for symlinks, directory junctions, and mount points (`bit 29 == 1`),
/// returning `false` for OneDrive (`0x9000001A`) and ProjFS (`0x9000001C`) directories!
pub inline fn isWin32NameSurrogateReparse(file_attrs: u32, reparse_tag: u32) bool {
    const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x0000_0400;
    return (file_attrs & FILE_ATTRIBUTE_REPARSE_POINT) != 0 and (reparse_tag & 0x2000_0000) != 0;
}

/// Classifies a Win32 `FILE_ID_BOTH_DIR_INFO` record (`0` extra `CreateFileW` / `stat` calls!).
/// Note: When `FILE_ATTRIBUTE_REPARSE_POINT` is set, `EaSize` carries the 32-bit `ReparseTag`.
pub inline fn classifyWin32DirEntry(file_attrs: u32, ea_size_reparse_tag: u32) EntryKind {
    if (isWin32NameSurrogateReparse(file_attrs, ea_size_reparse_tag)) return .symlink_or_surrogate;
    if ((file_attrs & std.os.windows.FILE_ATTRIBUTE_DIRECTORY) != 0) return .directory;
    return .regular_file;
}

/// Iterative bounded-depth POSIX descriptor-relative `walk` step (`0` call-stack recursion, `0` extra `lstat` on `d_type`).
pub const PosixWalkEngine = struct {
    pub const Frame = struct {
        fd: std.posix.fd_t,
        stream: *std.c.DIR,
        prefix_len: usize,
        dev_id: u64,
        ino_id: u64,
    };

    pub const PendingChildDir = struct {
        parent_fd: std.posix.fd_t,
        name_z: [256]u8,
        name_len: u8,
        prefix_len: usize,
    };

    allocator: std.mem.Allocator,
    frames: std.ArrayListUnmanaged(Frame) = .{},
    path_acc: std.ArrayListUnmanaged(u8) = .{},
    pending_dir: ?PendingChildDir = null, // Cleared by `skip_current_dir()` BEFORE `openat`!
    max_depth: usize = MAX_WALK_DEPTH,
    follow_symlinks: bool = false,

    pub fn skipCurrentDir(self: *PosixWalkEngine) void {
        self.pending_dir = null;
    }

    fn descendPendingIfQueued(self: *PosixWalkEngine) !void {
        const pend = self.pending_dir orelse return;
        self.pending_dir = null;
        if (self.frames.items.len >= self.max_depth) return;

        var flags: std.posix.O = .{
            .ACCMODE = .RDONLY,
            .DIRECTORY = true,
            .CLOEXEC = true,
            .NONBLOCK = true,
            .NOFOLLOW = !self.follow_symlinks,
        };
        const name_ptr: [*:0]const u8 = @ptrCast(&pend.name_z);
        const rc = std.posix.system.openat(pend.parent_fd, name_ptr, @bitCast(flags), 0);
        switch (std.posix.errno(rc)) {
            .SUCCESS => {},
            .NOENT, .NOTDIR => return,
            else => |e| {
                if (!self.follow_symlinks and isPosixNofollowSymlinkErr(e)) return;
                return std.posix.unexpectedErrno(e);
            },
        }
        const child_fd: std.posix.fd_t = @intCast(rc);
        const st = std.posix.fstat(child_fd) catch |err| {
            std.posix.close(child_fd);
            return err;
        };
        if (self.follow_symlinks) {
            for (self.frames.items) |anc| {
                if (anc.dev_id == @as(u64, @intCast(st.dev)) and anc.ino_id == @as(u64, @intCast(st.ino))) {
                    std.posix.close(child_fd);
                    return error.SymLinkLoop;
                }
            }
        }
        const child_stream = std.c.fdopendir(child_fd) orelse {
            std.posix.close(child_fd);
            return error.SystemResources;
        };
        self.path_acc.shrinkRetainingCapacity(pend.prefix_len);
        try self.frames.append(self.allocator, .{
            .fd = child_fd,
            .stream = child_stream,
            .prefix_len = pend.prefix_len,
            .dev_id = @intCast(st.dev),
            .ino_id = @intCast(st.ino),
        });
    }
};

/// TOCTOU-safe POSIX iterative `remove_tree` (`CVE-2022-21658` immune).
pub fn removeTreePosixSafe(
    scratch: std.mem.Allocator,
    parent_dir_fd: std.posix.fd_t,
    root_name_z: [*:0]const u8,
    missing_ok: bool,
) !void {
    const open_dir_flags: std.posix.O = .{
        .ACCMODE = .RDONLY,
        .DIRECTORY = true,
        .CLOEXEC = true,
        .NOFOLLOW = true,
        .NONBLOCK = true, // Prevents untrusted FIFO from hanging `openat`!
    };

    const root_fd = std.posix.openatZ(parent_dir_fd, root_name_z, open_dir_flags, 0) catch |err| switch (err) {
        error.FileNotFound => if (missing_ok) return else return err,
        error.SymLinkLoop, error.NotDir => {
            std.posix.unlinkatZ(parent_dir_fd, root_name_z, 0) catch |u_err| {
                if (missing_ok and u_err == error.FileNotFound) return;
                return u_err;
            };
            return;
        },
        else => return err,
    };

    const DirFrame = struct {
        fd: std.posix.fd_t,
        parent_fd: std.posix.fd_t,
        own_name_z: [:0]u8,
        dir_stream: *std.c.DIR,
    };

    var stack = try std.ArrayListUnmanaged(DirFrame).initCapacity(scratch, 16);
    defer {
        for (stack.items) |frame| {
            _ = std.c.closedir(frame.dir_stream);
            if (frame.own_name_z.len > 0) scratch.free(frame.own_name_z);
        }
        stack.deinit(scratch);
    }

    const root_stream = std.c.fdopendir(root_fd) orelse {
        std.posix.close(root_fd);
        return error.SystemResources;
    };
    try stack.append(scratch, .{
        .fd = root_fd,
        .parent_fd = parent_dir_fd,
        .own_name_z = &[_:0]u8{},
        .dir_stream = root_stream,
    });

    outer: while (stack.items.len > 0) {
        var top = &stack.items[stack.items.len - 1];
        while (std.c.readdir(top.dir_stream)) |dent| {
            const name_ptr: [*:0]const u8 = @ptrCast(&dent.name);
            const name_slice = std.mem.span(name_ptr);
            if (std.mem.eql(u8, name_slice, ".") or std.mem.eql(u8, name_slice, "..")) continue;

            if (dent.type != std.c.DT.UNKNOWN and dent.type != std.c.DT.DIR) {
                std.posix.unlinkatZ(top.fd, name_ptr, 0) catch |err| {
                    if (err != error.FileNotFound) return err;
                };
                continue;
            }

            const rc = std.posix.system.openat(top.fd, name_ptr, @bitCast(open_dir_flags), 0);
            switch (std.posix.errno(rc)) {
                .SUCCESS => {
                    const child_fd: std.posix.fd_t = @intCast(rc);
                    if (stack.items.len >= MAX_WALK_DEPTH) {
                        std.posix.close(child_fd);
                        return error.NameTooLong;
                    }
                    const child_stream = std.c.fdopendir(child_fd) orelse {
                        std.posix.close(child_fd);
                        return error.SystemResources;
                    };
                    const dup_name = try scratch.dupeZ(u8, name_slice);
                    try stack.append(scratch, .{
                        .fd = child_fd,
                        .parent_fd = top.fd,
                        .own_name_z = dup_name,
                        .dir_stream = child_stream,
                    });
                    continue :outer;
                },
                .NOENT => continue,
                else => |e| {
                    if (e == .NOTDIR or isPosixNofollowSymlinkErr(e)) {
                        std.posix.unlinkatZ(top.fd, name_ptr, 0) catch |u_err| {
                            if (u_err != error.FileNotFound) return u_err;
                        };
                        continue;
                    }
                    return std.posix.unexpectedErrno(e);
                },
            }
        }

        const finished = stack.pop().?;
        const remove_name: [*:0]const u8 = if (stack.items.len == 0) root_name_z else finished.own_name_z.ptr;
        _ = std.c.closedir(finished.dir_stream);
        defer if (finished.own_name_z.len > 0) scratch.free(finished.own_name_z);

        std.posix.unlinkatZ(finished.parent_fd, remove_name, std.posix.AT.REMOVEDIR) catch |err| {
            if (err != error.FileNotFound) return err;
        };
    }
}

/// Windows NT single-component handle opener for `walk` and `remove_tree` (`RootDirectory = parent_handle`).
/// Opens with `FILE_OPEN_REPARSE_POINT` so junctions and symlinks are NEVER traversed!
pub fn openChildHandleNoSurrogateWinNt(
    parent_handle: std.os.windows.HANDLE,
    child_name_wtf16: []const u16,
    for_delete: bool,
) !struct { handle: std.os.windows.HANDLE, attrs: u32, is_surrogate: bool } {
    const w = std.os.windows;
    const FILE_AttributeTagInfo = 9;
    const AttrTagInfo = extern struct { FileAttributes: u32, ReparseTag: u32 };

    var ustr = w.UNICODE_STRING{
        .Length = @intCast(child_name_wtf16.len * 2),
        .MaximumLength = @intCast(child_name_wtf16.len * 2),
        .Buffer = @constCast(child_name_wtf16.ptr),
    };
    var oa = w.OBJECT_ATTRIBUTES{
        .Length = @sizeOf(w.OBJECT_ATTRIBUTES),
        .RootDirectory = parent_handle,
        .Attributes = 0,
        .ObjectName = &ustr,
        .SecurityDescriptor = null,
        .SecurityQualityOfService = null,
    };
    var io_status: w.IO_STATUS_BLOCK = undefined;
    var child_h: w.HANDLE = undefined;

    const access: u32 = w.SYNCHRONIZE | w.FILE_READ_ATTRIBUTES | w.FILE_LIST_DIRECTORY |
        (if (for_delete) w.DELETE | w.FILE_WRITE_ATTRIBUTES else 0);
    const opts: u32 = w.FILE_SYNCHRONOUS_IO_NONALERT | w.FILE_OPEN_REPARSE_POINT | w.FILE_OPEN_FOR_BACKUP_INTENT;

    const st = w.ntdll.NtCreateFile(
        &child_h,
        access,
        &oa,
        &io_status,
        null,
        w.FILE_ATTRIBUTE_NORMAL,
        w.FILE_SHARE_READ | w.FILE_SHARE_WRITE | w.FILE_SHARE_DELETE,
        w.FILE_OPEN,
        opts,
        null,
        0,
    );
    if (st != .SUCCESS) return error.NtOpenChildFailed;

    var tag_info: AttrTagInfo = .{ .FileAttributes = 0, .ReparseTag = 0 };
    if (w.kernel32.GetFileInformationByHandleEx(child_h, FILE_AttributeTagInfo, &tag_info, @sizeOf(AttrTagInfo)) == 0) {
        w.CloseHandle(child_h);
        return error.NtQueryTagFailed;
    }
    return .{
        .handle = child_h,
        .attrs = tag_info.FileAttributes,
        .is_surrogate = isWin32NameSurrogateReparse(tag_info.FileAttributes, tag_info.ReparseTag),
    };
}

/// Marks an open Win32 file/junction/empty-dir handle deleted using POSIX unlink semantics
/// (`FILE_DISPOSITION_FLAG_DELETE | FILE_DISPOSITION_FLAG_POSIX_SEMANTICS | IGNORE_READONLY_ATTRIBUTE`).
pub fn disposeWin32HandlePosix(handle: std.os.windows.HANDLE, file_attrs: u32) !void {
    const w = std.os.windows;
    const FILE_DISPOSITION_INFO_EX_CLASS = 21;
    const DispoEx = extern struct { Flags: u32 };
    var disp_ex = DispoEx{ .Flags = 0x0000_0001 | 0x0000_0002 | 0x0000_0010 };
    if (w.kernel32.SetFileInformationByHandle(handle, FILE_DISPOSITION_INFO_EX_CLASS, &disp_ex, @sizeOf(DispoEx)) != 0) {
        return;
    }
    if ((file_attrs & w.FILE_ATTRIBUTE_READONLY) != 0) {
        var basic: w.FILE_BASIC_INFO = std.mem.zeroes(w.FILE_BASIC_INFO);
        basic.FileAttributes = w.FILE_ATTRIBUTE_NORMAL;
        _ = w.kernel32.SetFileInformationByHandle(handle, .FileBasicInfo, &basic, @sizeOf(w.FILE_BASIC_INFO));
    }
    var legacy = w.FILE_DISPOSITION_INFO{ .DeleteFile = 1 };
    if (w.kernel32.SetFileInformationByHandle(handle, .FileDispositionInfo, &legacy, @sizeOf(w.FILE_DISPOSITION_INFO)) == 0) {
        return error.AccessDenied;
    }
}
```

```cx
/# Reference Implementation: `--sim`-Deterministic `@linear TempDir.create` (`Context.rng` Base32, Bounded 64 Retries)

const BASE32_LOWER: [u8; 32] = b"abcdefghijklmnopqrstuvwxyz234567".*;
const MAX_TEMP_CREATE_ATTEMPTS: usize = 64_usize;

@no_alloc @no_panic
fn encode_rng_slug_26(lo: u64, hi: u64, out: &mut [u8; 26], /) {
    var acc: u128 = ((hi as u128) << 64) | (lo as u128);
    var idx: usize = 0_usize;
    while idx < 26_usize {
        out[idx] = BASE32_LOWER[(acc & 0x1F_u128) as% usize];
        acc >>= 5;
        idx += 1_usize;
    }
}

pub fn create_temp_dir_impl(
    parent_opt: Path?,
    prefix: str,
    strict_owner_acl: bool,
    /,
): TempDir!FsError {
    let base_buf = if parent_opt is .Some(parent_p) => parent_p.to_path_buf() else Path.temp_dir();
    let parent_dir = base_buf.open_dir()?;
    defer parent_dir.close();

    var slug_buf: [u8; 26] = [0_u8; 26];
    var name_buf: [u8; 128] = [0_u8; 128];
    let pfx_bytes = prefix.as_bytes();
    if pfx_bytes.len() > 96_usize {
        return .Err(FsError.from_kind(.InvalidInput, op: .Mkdir));
    }

    var attempt: usize = 0_usize;
    while attempt < MAX_TEMP_CREATE_ATTEMPTS {
        attempt += 1_usize;
        // Draws from `SimReactor` deterministic PRNG under `corex test --sim`, or OS `Csprng` in production!
        let (rng_lo, rng_hi) = draw_context_rng_u128();
        encode_rng_slug_26(rng_lo, rng_hi, &mut slug_buf);

        var name_len: usize = 0_usize;
        for byte in pfx_bytes {
            if byte == b'/' or byte == b'\\' or byte == 0_u8 {
                return .Err(FsError.from_kind(.InvalidInput, op: .Mkdir));
            }
            name_buf[name_len] = byte;
            name_len += 1_usize;
        }
        for s_byte in slug_buf {
            name_buf[name_len] = s_byte;
            name_len += 1_usize;
        }
        let candidate_rel = Path(name_buf[0..name_len]);

        // POSIX `mkdirat(parent_fd, rel, 0o700)` / Win32 parent-inherited or Token-User-SID DACL (never S-1-3-4!)
        match create_exclusive_owner_dir_beneath(&parent_dir, candidate_rel, strict_owner_acl) {
            .Ok(dir_handle) => {
                return .Ok(TempDir {
                    path_buf: base_buf / candidate_rel,
                    dir_handle: own dir_handle,
                });
            },
            .Err(err) where err.kind() == .AlreadyExists => continue,
            .Err(err) => return .Err(err), // Fails immediately on PermissionDenied (prevents 2^31 TMP_MAX hang!)
        }
    }
    return .Err(FsError.from_kind(.AlreadyExists, op: .Mkdir));
}
```

---

### 3.4 Cross-Platform PATHEXT-Aware and BatBadBut / ErrDot-Hardened Path.which

```cx
/# Reference Implementation: `PATHEXT`-Aware, `BatBadBut`- & `ErrDot`-Hardened `Path.which`

use cx/env;
use cx/path.{Path, PathBuf};
use cx/str.String;

// -------------------------------------- INTERNALS --------------------------------------

/| Returns `true` if `raw` contains any platform path separator (`/` on all targets, `\` or `:` on Windows).
@no_alloc @no_panic
fn has_explicit_separator(raw: &[u8], /): bool {
    for byte in raw {
        if byte == b'/' { return true; }
        if target.os == .Windows and (byte == b'\\' or byte == b':') { return true; }
    }
    return false;
}

/| Checks whether `candidate` is an executable regular file (`POSIX uid == 0` & `Win32` safe).
fn is_executable_regular_file(candidate: Path, /): bool {
    @cfg(target.os != .Windows) {
        let meta = candidate.metadata(follow_symlinks: true) catch return false;
        if meta.file_type != .RegularFile { return false; }
        // Guard against `uid == 0` (`root`), where `faccessat(X_OK)` succeeds even on `0o644` text files!
        if (meta.permissions.posix_mode & 0o111_u16) == 0_u16 { return false; }
        return sys_faccessat_eaccess_xok(candidate);
    }
    @cfg(target.os == .Windows) {
        let meta = candidate.metadata(follow_symlinks: true) catch return false;
        return meta.file_type == .RegularFile;
    }
}

/| Returns `true` when `cmd_str` already ends (ASCII case-insensitively) with one of `pathext` (`;` separated).
@no_alloc @no_panic
fn ends_with_any_pathext(cmd_str: str, pathext: str, /): bool {
    for raw_ext in pathext.split(";", keep_empty: false) {
        let trimmed = raw_ext.trim();
        if trimmed.len() >= 2_usize and trimmed.as_bytes()[0] == b'.' {
            if cmd_str.len() >= trimmed.len()
                and cmd_str[(cmd_str.len() - trimmed.len())..].eq_ascii_ignore_case(trimmed)
            {
                return true;
            }
        }
    }
    return false;
}

/| Probes `candidate_base` on Windows using either `.EXE;.COM` (safe default) or full `PATHEXT`.
fn probe_windows_pathext(candidate_base: Path, allow_scripts: bool, /): PathBuf? {
    let base_str = candidate_base.as_str() orelse return .None;
    let default_safe_exts = ".EXE;.COM";
    let env_pathext = if allow_scripts =>
        (env.get_var("PATHEXT") catch String.from_static(".COM;.EXE;.BAT;.CMD"))
    else String.from_static(default_safe_exts);
    let pathext_slice = env_pathext.as_str();

    // Python 3.13 `gh-127035` rule: check direct match IFF `cmd` already ends with an allowed `PATHEXT`!
    if ends_with_any_pathext(base_str, pathext_slice) and is_executable_regular_file(candidate_base) {
        return .Some(candidate_base.to_path_buf());
    }

    // `bpo-40592` rule: `keep_empty: false` ignores empty `;;` entries in `PATHEXT`!
    for raw_ext in pathext_slice.split(";", keep_empty: false) {
        let ext = raw_ext.trim();
        if ext.is_empty() { continue; }
        let with_ext = candidate_base.with_added_suffix(ext);
        if is_executable_regular_file(with_ext.as_path()) {
            return .Some(with_ext);
        }
    }
    return .None;
}

/| Canonical `Path.which` discovery engine (`0` shell invocations).
pub fn which_impl(
    cmd: Path,
    path_env_override: str?,
    allow_scripts_on_windows: bool,
    allow_cwd_in_path: bool,
    /,
): PathBuf? {
    if cmd.is_empty() { return .None; }

    // Case 1: Explicit relative or absolute path (`./tool`, `bin/tool`, `C:\llvm\bin\lld.exe`) -> probe directly.
    if has_explicit_separator(cmd.as_os_bytes()) {
        @cfg(target.os == .Windows) {
            return probe_windows_pathext(cmd, allow_scripts_on_windows);
        }
        @cfg(target.os != .Windows) {
            return if is_executable_regular_file(cmd) => .Some(cmd.to_path_buf()) else .None;
        }
    }

    // Case 2: Bare command name -> scan `PATH` entries (NEVER implicitly probing Windows CWD!).
    let owned_env = if path_env_override is .None =>
        (env.get_var("PATH") catch return .None)
    else String.new();
    let path_list = path_env_override orelse owned_env.as_str();
    let list_sep = if target.os == .Windows => ";" else ":";

    for raw_dir in path_list.split(list_sep, keep_empty: true) {
        let clean_dir = if target.os == .Windows => raw_dir.trim(chars: " \"") else raw_dir;
        let is_dot_entry = clean_dir.is_empty() or clean_dir == ".";
        if is_dot_entry and not allow_cwd_in_path {
            continue; // Blocks `CVE-2022-29804` / Go 1.19 `ErrDot` untrusted CWD hijacking
        }
        let dir_path = if clean_dir.is_empty() => Path(".") else Path(clean_dir);
        let joined = dir_path / cmd;

        @cfg(target.os == .Windows) {
            if probe_windows_pathext(joined.as_path(), allow_scripts_on_windows) is .Some(hit) {
                return .Some(hit);
            }
        }
        @cfg(target.os != .Windows) {
            if is_executable_regular_file(joined.as_path()) {
                return .Some(joined);
            }
        }
    }
    return .None;
}
```

---

### 3.5 Hybrid Histogram and Linear-Space Myers O(ND) Unified Diff and Indent-Slider Kernel

```cx
/# Reference Implementation: Histogram (`<= 64` Anchor) + Eugene Myers (1986 §4) Linear-Space Diff + Slider

use cx/col.{Map, Vec};
use cx/mem.Arena;

// --------------------------------------- CONSTS ----------------------------------------

const MAX_HISTOGRAM_CHAIN: usize = 64_usize;

// -------------------------------------- INTERNALS --------------------------------------

@derive(Copy)
struct AnchorBlock {
    old_start: usize,
    old_end: usize,
    new_start: usize,
    new_end: usize,
}

@derive(Copy)
struct MiddleSnake {
    edit_dist: usize,
    x_start: usize,
    y_start: usize,
    u_end: usize,
    v_end: usize,
}

/| Git `xhistogram.c` lowest-frequency longest-contiguous-block anchor finder (`O(N + M)` typical).
fn find_histogram_anchor(
    scratch: &mut Arena,
    old_ids: &[u32],
    a0: usize,
    a1: usize,
    new_ids: &[u32],
    b0: usize,
    b1: usize,
    /,
): AnchorBlock? {
    let cp = scratch.checkpoint();
    defer scratch.restore(cp);

    var counts = Map[u32, u32].in_arena(scratch, a1 - a0);
    var first_pos = Map[u32, u32].in_arena(scratch, a1 - a0);
    var next_chain = scratch.alloc_slice[u32](a1 - a0, zeroed: false);
    for slot in next_chain { slot.* = u32.MAX; }

    var idx = a1;
    while idx > a0 {
        idx -= 1_usize;
        let tok = old_ids[idx];
        let prev_cnt = if counts.get(&tok) is .Some(&cnt) => cnt else 0_u32;
        _ = counts.insert(tok, prev_cnt +| 1_u32);
        if prev_cnt < (MAX_HISTOGRAM_CHAIN as u32) {
            if first_pos.get(&tok) is .Some(&head_rel) {
                next_chain[idx - a0] = head_rel;
            }
            _ = first_pos.insert(tok, (idx - a0) as% u32);
        }
    }

    var best_freq: u32 = (MAX_HISTOGRAM_CHAIN as u32) + 1_u32;
    var best_len: usize = 0_usize;
    var best_anchor: AnchorBlock? = .None;
    var bj = b0;

    while bj < b1 {
        let tok = new_ids[bj];
        let freq = if counts.get(&tok) is .Some(&cnt) => cnt else 0_u32;
        if freq > 0_u32 and freq <= (MAX_HISTOGRAM_CHAIN as u32) and freq <= best_freq {
            var next_bj = bj + 1_usize;
            var chain_rel = if first_pos.get(&tok) is .Some(&head) => head else u32.MAX;

            while chain_rel != u32.MAX {
                let ai = a0 + (chain_rel as usize);
                chain_rel = next_chain[chain_rel as usize];

                var sa = ai;
                var sb = bj;
                while sa > a0 and sb > b0 and old_ids[sa - 1_usize] == new_ids[sb - 1_usize] {
                    sa -= 1_usize;
                    sb -= 1_usize;
                }
                var ea = ai + 1_usize;
                var eb = bj + 1_usize;
                while ea < a1 and eb < b1 and old_ids[ea] == new_ids[eb] {
                    ea += 1_usize;
                    eb += 1_usize;
                }

                let blk_len = ea - sa;
                var blk_freq = freq;
                var scan_k = sa;
                while scan_k < ea {
                    if counts.get(&old_ids[scan_k]) is .Some(&k_cnt) and k_cnt < blk_freq {
                        blk_freq = k_cnt;
                    }
                    scan_k += 1_usize;
                }

                if (blk_len > best_len and blk_freq <= best_freq)
                    or (blk_freq < best_freq and blk_len >= best_len)
                {
                    best_len = blk_len;
                    best_freq = blk_freq;
                    best_anchor = .Some(AnchorBlock { old_start: sa, old_end: ea, new_start: sb, new_end: eb });
                }
                if eb > next_bj { next_bj = eb; }
            }
            bj = next_bj;
        } else {
            bj += 1_usize;
        }
    }
    return best_anchor;
}

/| Eugene W. Myers (1986 §4) bidirectional `O((N + M)D)` time, `O(N + M)` linear-space middle-snake finder.
@no_alloc @no_panic
fn myers_middle_snake(
    sub_a: &[u32],
    sub_b: &[u32],
    vf: &mut [isize],
    vb: &mut [isize],
    max_d_cap: usize,
    /,
): MiddleSnake {
    let old_len = sub_a.len() as% isize;
    let new_len = sub_b.len() as% isize;
    let max_d = (sub_a.len() + sub_b.len() + 1_usize) / 2_usize;
    let delta = old_len - new_len;
    let is_odd = (delta & 1_isize) != 0_isize;
    let offset = sub_a.len() + sub_b.len();

    vf[offset + 1_usize] = 0_isize;
    vb[offset + 1_usize] = 0_isize;

    var d_step: usize = 0_usize;
    while d_step <= max_d {
        if d_step > max_d_cap {
            // Bounded CPU fallback on adversarial un-anchorable files: split cleanly at midpoint
            let mid_x = sub_a.len() / 2_usize;
            let mid_y = sub_b.len() / 2_usize;
            return MiddleSnake { edit_dist: 2_usize, x_start: mid_x, y_start: mid_y, u_end: mid_x, v_end: mid_y };
        }
        let d_i = d_step as% isize;

        // Forward diagonal sweep (`k = x - y`)
        var k_fwd = -d_i;
        while k_fwd <= d_i {
            let idx = ((offset as% isize) + k_fwd) as% usize;
            var x: isize = if k_fwd == -d_i or (k_fwd != d_i and vf[idx - 1_usize] < vf[idx + 1_usize]) =>
                vf[idx + 1_usize]
            else vf[idx - 1_usize] + 1_isize;

            var y = x - k_fwd;
            let x0 = x;
            let y0 = y;
            while x < old_len and y < new_len and sub_a[x as% usize] == sub_b[y as% usize] {
                x += 1_isize;
                y += 1_isize;
            }
            vf[idx] = x;

            if is_odd {
                let k_bwd = delta - k_fwd;
                if k_bwd >= -(d_i - 1_isize) and k_bwd <= (d_i - 1_isize) {
                    let b_idx = ((offset as% isize) + k_bwd) as% usize;
                    if x >= old_len - vb[b_idx] {
                        return MiddleSnake {
                            edit_dist: 2_usize * d_step - 1_usize,
                            x_start: x0 as% usize,
                            y_start: y0 as% usize,
                            u_end: x as% usize,
                            v_end: y as% usize,
                        };
                    }
                }
            }
            k_fwd += 2_isize;
        }

        // Backward diagonal sweep (`k_bwd = u - v`, matching forward diagonal `k_fwd = delta - k_bwd`)
        var k_bwd = -d_i;
        while k_bwd <= d_i {
            let idx = ((offset as% isize) + k_bwd) as% usize;
            var u_pos: isize = if k_bwd == -d_i or (k_bwd != d_i and vb[idx - 1_usize] < vb[idx + 1_usize]) =>
                vb[idx + 1_usize]
            else vb[idx - 1_usize] + 1_isize;

            var v_pos = u_pos - k_bwd;
            let u0 = u_pos;
            let v0 = v_pos;
            while u_pos < old_len and v_pos < new_len
                and sub_a[(old_len - 1_isize - u_pos) as% usize] == sub_b[(new_len - 1_isize - v_pos) as% usize]
            {
                u_pos += 1_isize;
                v_pos += 1_isize;
            }
            vb[idx] = u_pos;

            if not is_odd {
                let k_match = delta - k_bwd;
                if k_match >= -d_i and k_match <= d_i {
                    let f_idx = ((offset as% isize) + k_match) as% usize;
                    if vf[f_idx] >= old_len - u_pos {
                        return MiddleSnake {
                            edit_dist: 2_usize * d_step,
                            x_start: (old_len - u_pos) as% usize,
                            y_start: (new_len - v_pos) as% usize,
                            u_end: (old_len - u0) as% usize,
                            v_end: (new_len - v0) as% usize,
                        };
                    }
                }
            }
            k_bwd += 2_isize;
        }
        d_step += 1_usize;
    }
    unreachable;
}

/| Recursive divide-and-conquer driver combining Histogram anchoring with linear-space Myers fallback.
fn collect_lcs_matches(
    scratch: &mut Arena,
    old_ids: &[u32],
    var a0: usize,
    var a1: usize,
    new_ids: &[u32],
    var b0: usize,
    var b1: usize,
    use_histogram: bool,
    max_d_cap: usize,
    vf: &mut [isize],
    vb: &mut [isize],
    matches: &mut Vec[(u32, u32)],
    /,
) {
    while a0 < a1 and b0 < b1 and old_ids[a0] == new_ids[b0] {
        matches.push((a0 as% u32, b0 as% u32));
        a0 += 1_usize;
        b0 += 1_usize;
    }
    var tail_count: usize = 0_usize;
    while a0 < a1 and b0 < b1 and old_ids[a1 - 1_usize] == new_ids[b1 - 1_usize] {
        a1 -= 1_usize;
        b1 -= 1_usize;
        tail_count += 1_usize;
    }

    if a0 < a1 and b0 < b1 {
        let anchor_opt = if use_histogram =>
            find_histogram_anchor(scratch, old_ids, a0, a1, new_ids, b0, b1)
        else .None;

        if anchor_opt is .Some(anc) {
            collect_lcs_matches(scratch, old_ids, a0, anc.old_start, new_ids, b0, anc.new_start, true, max_d_cap, vf, vb, matches);
            var step: usize = 0_usize;
            while step < anc.old_end - anc.old_start {
                matches.push(((anc.old_start + step) as% u32, (anc.new_start + step) as% u32));
                step += 1_usize;
            }
            collect_lcs_matches(scratch, old_ids, anc.old_end, a1, new_ids, anc.new_end, b1, true, max_d_cap, vf, vb, matches);
        } else {
            let snake = myers_middle_snake(old_ids[a0..a1], new_ids[b0..b1], vf, vb, max_d_cap);
            if snake.edit_dist > 1_usize {
                collect_lcs_matches(scratch, old_ids, a0, a0 + snake.x_start, new_ids, b0, b0 + snake.y_start, false, max_d_cap, vf, vb, matches);
                var step: usize = 0_usize;
                while step < snake.u_end - snake.x_start {
                    matches.push(((a0 + snake.x_start + step) as% u32, (b0 + snake.y_start + step) as% u32));
                    step += 1_usize;
                }
                collect_lcs_matches(scratch, old_ids, a0 + snake.u_end, a1, new_ids, b0 + snake.v_end, b1, false, max_d_cap, vf, vb, matches);
            }
        }
    }
    var t_idx: usize = 0_usize;
    while t_idx < tail_count {
        matches.push(((a1 + t_idx) as% u32, (b1 + t_idx) as% u32));
        t_idx += 1_usize;
    }
}

/| Applies Git's blank-line / lower-indentation slider pass so inserted/deleted functions never split on trailing `}`!
fn slide_edit_hunks_for_blank_boundaries(old_lines: &[str], new_lines: &[str], ops: &mut [DiffOp], /) {
    var idx: usize = 0_usize;
    while idx + 1_usize < ops.len() {
        if ops[idx].kind == .Insert and ops[idx + 1_usize].kind == .Equal {
            let ins_start = ops[idx].new_idx as usize;
            let ins_len = ops[idx].len as usize;
            let eq_len = ops[idx + 1_usize].len as usize;
            var shift: usize = 0_usize;

            while shift < eq_len and new_lines[ins_start + shift] == new_lines[ins_start + ins_len + shift] {
                shift += 1_usize;
                if new_lines[ins_start + shift - 1_usize].trim().is_empty() {
                    break;
                }
            }
            if shift > 0_usize and new_lines[ins_start + shift - 1_usize].trim().is_empty() {
                let shift_u32 = shift as% u32;
                ops[idx].new_idx += shift_u32;
                ops[idx + 1_usize].old_idx += shift_u32;
                ops[idx + 1_usize].new_idx += shift_u32;
                ops[idx + 1_usize].len -= shift_u32;
                if idx > 0_usize and ops[idx - 1_usize].kind == .Equal {
                    ops[idx - 1_usize].len += shift_u32;
                }
            }
        }
        idx += 1_usize;
    }
    _ = old_lines;
}
```

---

### 3.6 Zero-Copy RFC 3986 URI Parser and RFC 8089 / VS Code LSP file:// <-> Path Codec

```cx
/# Reference Implementation: `RFC 3986` Zero-Copy `Uri.parse` & `RFC 8089` / LSP 3.17 `file://` <-> `Path`

use cx/io.Writer;
use cx/mem.Span16;
use cx/path.{Path, PathBuf};

// -------------------------------------- INTERNALS --------------------------------------

@no_alloc @no_panic
fn decode_hex_nibble(byte: u8, /): u8? =>
    if byte >= b'0' and byte <= b'9' => .Some(byte - b'0')
    else if byte >= b'a' and byte <= b'f' => .Some(byte - b'a' + 10_u8)
    else if byte >= b'A' and byte <= b'F' => .Some(byte - b'A' + 10_u8)
    else .None;

@no_alloc @no_panic
fn is_valid_scheme_char(byte: u8, is_first: bool, /): bool {
    let is_alpha = (byte >= b'a' and byte <= b'z') or (byte >= b'A' and byte <= b'Z');
    if is_first { return is_alpha; }
    return is_alpha or (byte >= b'0' and byte <= b'9') or byte == b'+' or byte == b'-' or byte == b'.';
}

/| Parses `RFC 3986` 5-component URI in `0` heap allocations while blocking `CVE-2025-0938` IPv6 bracket spoofing.
@no_alloc @no_panic
pub fn parse_rfc3986_uri(raw: str, /): Uri!UriError {
    let bytes = raw.as_bytes();
    if bytes.is_empty() or bytes.len() > 65_535_usize {
        return .Err(.InvalidControlOrLength);
    }
    for byte in bytes {
        if byte <= 0x1F_u8 or byte == 0x7F_u8 {
            return .Err(.InvalidControlOrLength);
        }
    }

    var flags = UriFlags {
        has_scheme: false, has_authority: false, has_userinfo: false,
        has_port: false, has_query: false, has_fragment: false, is_ipv6_host: false,
    };
    var scheme_span = Span16.EMPTY;
    var userinfo_span = Span16.EMPTY;
    var host_span = Span16.EMPTY;
    var query_span = Span16.EMPTY;
    var fragment_span = Span16.EMPTY;
    var port_num: u16 = 0_u16;
    var cursor: usize = 0_usize;

    // 1. Optional Scheme (`ALPHA *( ALPHA / DIGIT / "+" / "-" / "." ) ":"`)
    var colon_pos: usize? = .None;
    var scan: usize = 0_usize;
    while scan < bytes.len() {
        let byte = bytes[scan];
        if byte == b':' { colon_pos = .Some(scan); break; }
        if byte == b'/' or byte == b'?' or byte == b'#' { break; }
        scan += 1_usize;
    }
    if colon_pos is .Some(c_idx) {
        if c_idx == 0_usize { return .Err(.InvalidScheme); }
        var s_i: usize = 0_usize;
        while s_i < c_idx {
            if not is_valid_scheme_char(bytes[s_i], s_i == 0_usize) {
                return .Err(.InvalidScheme);
            }
            s_i += 1_usize;
        }
        flags.has_scheme = true;
        scheme_span = Span16 { off: 0_u16, len: c_idx as% u16 };
        cursor = c_idx + 1_usize;
    }

    // 2. Strip `#fragment` and `?query` from right bound
    var hier_end = bytes.len();
    if raw[cursor..hier_end].find("#") is .Some(rel_hash) {
        let hash_idx = cursor + rel_hash;
        flags.has_fragment = true;
        fragment_span = Span16 {
            off: (hash_idx + 1_usize) as% u16,
            len: (bytes.len() - (hash_idx + 1_usize)) as% u16,
        };
        hier_end = hash_idx;
    }
    if raw[cursor..hier_end].find("?") is .Some(rel_q) {
        let q_idx = cursor + rel_q;
        flags.has_query = true;
        query_span = Span16 {
            off: (q_idx + 1_usize) as% u16,
            len: (hier_end - (q_idx + 1_usize)) as% u16,
        };
        hier_end = q_idx;
    }

    // 3. Optional `//authority` (`[userinfo "@"] host [":" port]`)
    if cursor + 2_usize <= hier_end and bytes[cursor] == b'/' and bytes[cursor + 1_usize] == b'/' {
        flags.has_authority = true;
        cursor += 2_usize;
        var auth_end = cursor;
        while auth_end < hier_end and bytes[auth_end] != b'/' {
            auth_end += 1_usize;
        }
        var host_start = cursor;
        if raw[cursor..auth_end].rfind("@") is .Some(rel_at) {
            flags.has_userinfo = true;
            userinfo_span = Span16 { off: cursor as% u16, len: rel_at as% u16 };
            host_start = cursor + rel_at + 1_usize;
        }

        var host_end = auth_end;
        if host_start < auth_end and bytes[host_start] == b'[' {
            // Strict RFC 3986 §3.2.2 IPv6 bracket validation (`CVE-2025-0938` fix!)
            let rel_close = raw[host_start..auth_end].find("]") orelse return .Err(.InvalidAuthority);
            let close_idx = host_start + rel_close;
            flags.is_ipv6_host = true;
            host_span = Span16 {
                off: (host_start + 1_usize) as% u16,
                len: (close_idx - (host_start + 1_usize)) as% u16,
            };
            if close_idx + 1_usize < auth_end {
                if bytes[close_idx + 1_usize] != b':' { return .Err(.InvalidAuthority); }
                port_num = parse_uri_port(bytes[(close_idx + 2_usize)..auth_end])?;
                flags.has_port = true;
            }
        } else {
            if raw[host_start..auth_end].rfind(":") is .Some(rel_p) {
                host_end = host_start + rel_p;
                if host_end + 1_usize < auth_end {
                    port_num = parse_uri_port(bytes[(host_end + 1_usize)..auth_end])?;
                    flags.has_port = true;
                }
            }
            for h_byte in bytes[host_start..host_end] {
                if h_byte == b'[' or h_byte == b']' {
                    return .Err(.InvalidAuthority); // Unbracketed `[` or `]` rejected (`CVE-2025-0938`)
                }
            }
            host_span = Span16 { off: host_start as% u16, len: (host_end - host_start) as% u16 };
        }
        cursor = auth_end;
    }

    let path_span = Span16 { off: cursor as% u16, len: (hier_end - cursor) as% u16 };
    return .Ok(Uri {
        raw, scheme_span, userinfo_span, host_span, path_span, query_span, fragment_span,
        port_num, flags, ..
    });
}

/| Decodes an `RFC 8089` / VS Code LSP 3.17 `file://` `DocumentUri` into a canonical OS `PathBuf`,
/| handling `file:///c%3A/…`, `file:///C:/…`, `file://localhost/…`, and 2/4-slash Windows UNC URIs
/| while rejecting `%00`, `%2F`, and `%5C` path-separator smuggling!
pub fn file_uri_to_path_buf(uri_text: str, /): PathBuf!UriError {
    let parsed = parse_rfc3986_uri(uri_text)?;
    let scheme = parsed.scheme() orelse return .Err(.InvalidFileUri);
    if not scheme.eq_ascii_ignore_case("file") { return .Err(.InvalidFileUri); }
    if parsed.flags.has_query or parsed.flags.has_fragment or parsed.flags.has_userinfo or parsed.flags.has_port {
        return .Err(.InvalidFileUri);
    }

    let host_str = parsed.host() orelse "";
    let is_local_host = host_str.is_empty() or host_str.eq_ascii_ignore_case("localhost");
    let enc_path = parsed.path_raw().as_bytes();
    if enc_path.is_empty() or enc_path[0] != b'/' {
        return .Err(.InvalidFileUri);
    }

    // Percent-decode into temporary buffer while rejecting `%00`, `%2F` (`/`), and `%5C` (`\`)
    var decoded = PathBuf.with_capacity(enc_path.len() + host_str.len() + 4_usize);
    var idx: usize = 0_usize;
    while idx < enc_path.len() {
        let byte = enc_path[idx];
        if byte == b'%' {
            if idx + 2_usize >= enc_path.len() { return .Err(.InvalidPercentEscape); }
            let hi = decode_hex_nibble(enc_path[idx + 1_usize]) orelse return .Err(.InvalidPercentEscape);
            let lo = decode_hex_nibble(enc_path[idx + 2_usize]) orelse return .Err(.InvalidPercentEscape);
            let val = (hi << 4) | lo;
            if val == 0_u8 or val == b'/' or val == b'\\' {
                return .Err(.InvalidPercentEscape);
            }
            decoded.push_raw_byte(val);
            idx += 3_usize;
        } else {
            decoded.push_raw_byte(byte);
            idx += 1_usize;
        }
    }

    @cfg(target.os != .Windows) {
        if not is_local_host { return .Err(.InvalidFileUri); }
        return .Ok(decoded.as_path().normalize_lexical());
    }

    @cfg(target.os == .Windows) {
        let dec_bytes = decoded.as_os_bytes();
        // Case A: Non-local authority -> `file://server/share/dir` -> `\\server\share\dir`
        if not is_local_host {
            var unc = PathBuf.from("\\\\");
            unc.push_raw_slice(host_str.as_bytes());
            for byte in dec_bytes {
                unc.push_raw_byte(if byte == b'/' => b'\\' else byte);
            }
            return .Ok(unc);
        }
        // Case B: 4-slash UNC `file:////server/share/dir`
        if dec_bytes.len() >= 4_usize and dec_bytes[0] == b'/' and dec_bytes[1] == b'/' {
            var unc4 = PathBuf.from("\\\\");
            var u_i: usize = 2_usize;
            while u_i < dec_bytes.len() and dec_bytes[u_i] == b'/' { u_i += 1_usize; }
            while u_i < dec_bytes.len() {
                unc4.push_raw_byte(if dec_bytes[u_i] == b'/' => b'\\' else dec_bytes[u_i]);
                u_i += 1_usize;
            }
            return .Ok(unc4);
        }
        // Case C: DOS drive `/C:/Users/…` or VS Code `/c:/Users/…` (decoded from `/c%3A/Users/…`!)
        if dec_bytes.len() >= 3_usize and dec_bytes[0] == b'/'
            and ascii_upper(dec_bytes[1]) >= b'A' and ascii_upper(dec_bytes[1]) <= b'Z'
            and (dec_bytes[2] == b':' or dec_bytes[2] == b'|')
        {
            var win = PathBuf.new();
            win.push_raw_byte(ascii_upper(dec_bytes[1]));
            win.push_raw_byte(b':');
            win.push_raw_byte(b'\\');
            var p_i: usize = 3_usize;
            while p_i < dec_bytes.len() and dec_bytes[p_i] == b'/' { p_i += 1_usize; }
            while p_i < dec_bytes.len() {
                win.push_raw_byte(if dec_bytes[p_i] == b'/' => b'\\' else dec_bytes[p_i]);
                p_i += 1_usize;
            }
            return .Ok(win);
        }
        return .Err(.InvalidFileUri);
    }
}

/| Streams absolute `path` as a canonical `RFC 8089` `file://` URI into `out` (`0` heap allocations).
@no_alloc
pub fn write_path_as_file_uri(
    out: &mut Writer,
    path: Path,
    host: str,
    /,
): unit!UriError {
    if not path.is_absolute() { return .Err(.NotAbsolutePath); }
    let utf8 = path.as_str() orelse return .Err(.NotAbsolutePath);
    out.write_all(b"file://")?;

    @cfg(target.os == .Windows) {
        if utf8.strip_prefix("\\\\?\\UNC\\") is .Some(unc_rest) {
            return write_win_unc_uri_tail(out, unc_rest);
        }
        if utf8.strip_prefix("\\\\") is .Some(std_unc) and not std_unc.starts_with("?\\") {
            return write_win_unc_uri_tail(out, std_unc);
        }
        let clean = if utf8.strip_prefix("\\\\?\\") is .Some(dos_rest) => dos_rest.as_bytes()
            else utf8.as_bytes();

        if not host.is_empty() { out.write_all(host.as_bytes())?; }
        out.write_all(b"/")?;
        if clean.len() >= 2_usize and clean[1] == b':' {
            out.write_byte(ascii_upper(clean[0]))?;
            out.write_byte(b':')?;
            write_uri_path_bytes(out, clean[2..])?;
            return .Ok(());
        }
    }

    if not host.is_empty() { out.write_all(host.as_bytes())?; }
    write_uri_path_bytes(out, utf8.as_bytes())?;
    return .Ok(());
}
```

---

### 3.7 Constant-Time Branchless RFC 4648 Base64 (§3.5 Canonical) and Hex Codecs

```cx
/# Reference Implementation: `libsodium`-Grade Constant-Time `RFC 4648` Hex & Canonical Base64 (`0 B` LUTs)

// -------------------------------------- INTERNALS --------------------------------------

/| Branchless `0x00` / `0xFF` masks on `0..=255` unsigned integers (`0` secret-dependent branches or LUT loads).
@no_alloc @no_panic
fn ct_eq_u32(lhs: u32, rhs: u32, /): u32 => ((((0_u32 -% (lhs ^ rhs)) >> 8) & 0xFF_u32) ^ 0xFF_u32);

@no_alloc @no_panic
fn ct_gt_u32(lhs: u32, rhs: u32, /): u32 => (((rhs -% lhs) >> 8) & 0xFF_u32);

@no_alloc @no_panic
fn ct_ge_u32(lhs: u32, rhs: u32, /): u32 => ct_gt_u32(rhs, lhs) ^ 0xFF_u32;

@no_alloc @no_panic
fn ct_lt_u32(lhs: u32, rhs: u32, /): u32 => ct_gt_u32(rhs, lhs);

@no_alloc @no_panic
fn ct_le_u32(lhs: u32, rhs: u32, /): u32 => ct_ge_u32(rhs, lhs);

/| Maps 6-bit index `0..=63` to Base64 ASCII in branchless ALU ops (`0 B` `.rodata`).
@no_alloc @no_panic
fn b64_idx_to_ascii_ct(idx: u32, url_safe: bool, /): u8 {
    let ch62: u32 = if url_safe => 45_u32 else 43_u32; // '-' vs '+'
    let ch63: u32 = if url_safe => 95_u32 else 47_u32; // '_' vs '/'
    let res = (ct_lt_u32(idx, 26_u32) & (idx + 65_u32))
        | (ct_ge_u32(idx, 26_u32) & ct_lt_u32(idx, 52_u32) & (idx + (97_u32 - 26_u32)))
        | (ct_ge_u32(idx, 52_u32) & ct_lt_u32(idx, 62_u32) & (idx + (48_u32 - 52_u32)))
        | (ct_eq_u32(idx, 62_u32) & ch62)
        | (ct_eq_u32(idx, 63_u32) & ch63);
    return res as% u8;
}

/| Maps Base64 ASCII `byte` to `0..=63`, or `0xFF` on invalid byte, in branchless constant time.
@no_alloc @no_panic
fn b64_ascii_to_idx_ct(byte: u8, url_safe: bool, /): u32 {
    let ch = byte as u32;
    let ch62: u32 = if url_safe => 45_u32 else 43_u32;
    let ch63: u32 = if url_safe => 95_u32 else 47_u32;
    let val = (ct_ge_u32(ch, 65_u32) & ct_le_u32(ch, 90_u32) & (ch -% 65_u32))
        | (ct_ge_u32(ch, 97_u32) & ct_le_u32(ch, 122_u32) & (ch -% (97_u32 - 26_u32)))
        | (ct_ge_u32(ch, 48_u32) & ct_le_u32(ch, 57_u32) & (ch -% (48_u32 - 52_u32)))
        | (ct_eq_u32(ch, ch62) & 62_u32)
        | (ct_eq_u32(ch, ch63) & 63_u32);
    return val | (ct_eq_u32(val, 0_u32) & (ct_eq_u32(ch, 65_u32) ^ 0xFF_u32));
}

// ------------------------------------- PUBLIC API --------------------------------------

/| Constant-time Hex encoder (`libsodium` `bin2hex` arithmetic formula, `0 B` LUT).
@no_alloc @no_panic
pub fn hex_encode_ct(src: &[u8], dst: &mut [u8], upper: bool, /): str!HexError {
    let req_len = src.len() * 2_usize;
    if dst.len() < req_len { return .Err(.OutputBufferTooSmall); }
    let alpha_base: u32 = if upper => 55_u32 else 87_u32;
    let alpha_step: u32 = if upper => 7_u32 else 39_u32;

    var i: usize = 0_usize;
    while i < src.len() {
        let hi = (src[i] >> 4) as u32;
        let lo = (src[i] & 0x0F_u8) as u32;
        let hi_ascii = alpha_base +% hi +% (((hi -% 10_u32) >> 8) & ~alpha_step);
        let lo_ascii = alpha_base +% lo +% (((lo -% 10_u32) >> 8) & ~alpha_step);
        dst[i * 2_usize] = hi_ascii as% u8;
        dst[i * 2_usize + 1_usize] = lo_ascii as% u8;
        i += 1_usize;
    }
    return .Ok(unsafe { @str_from_utf8_unchecked(dst[0..req_len]) });
}

/| Constant-time Hex decoder accumulating errors across the full slice without early secret branches.
@no_alloc @no_panic
pub fn hex_decode_ct(hex_text: str, dst: &mut [u8], /): usize!HexError {
    let raw = hex_text.as_bytes();
    if (raw.len() & 1_usize) != 0_usize { return .Err(.OddLength); }
    let out_len = raw.len() / 2_usize;
    if dst.len() < out_len { return .Err(.OutputBufferTooSmall); }

    var invalid_acc: u32 = 0_u32;
    var i: usize = 0_usize;
    while i < out_len {
        var pair_byte: u32 = 0_u32;
        var nib_k: usize = 0_usize;
        while nib_k < 2_usize {
            let ch = raw[i * 2_usize + nib_k] as u32;
            let num = ch ^ 48_u32;
            let num_mask = ((num -% 10_u32) >> 8) & 0xFF_u32;
            let alpha = (ch & ~32_u32) -% 55_u32;
            let alpha_mask = (((alpha -% 10_u32) ^ (alpha -% 16_u32)) >> 8) & 0xFF_u32;
            invalid_acc |= (num_mask | alpha_mask) ^ 0xFF_u32;
            let val = (num_mask & num) | (alpha_mask & alpha);
            pair_byte = (pair_byte << 4) | (val & 0x0F_u32);
            nib_k += 1_usize;
        }
        dst[i] = pair_byte as% u8;
        i += 1_usize;
    }
    if invalid_acc != 0_u32 { return .Err(.InvalidHexByte); }
    return .Ok(out_len);
}

/| Constant-time `RFC 4648` Base64 encoder (`Standard` / `UrlSafe`, padded or unpadded).
@no_alloc @no_panic
pub fn base64_encode_ct(
    src: &[u8],
    dst: &mut [u8],
    variant: Base64Variant,
    /,
): str!Base64Error {
    let url_safe = variant is (.UrlSafe | .UrlSafeUnpadded);
    let padded = variant is (.Standard | .UrlSafe);
    let full_triples = src.len() / 3_usize;
    let rem = src.len() % 3_usize;
    let req_len = full_triples * 4_usize + (if rem == 0_usize => 0_usize else if padded => 4_usize else rem + 1_usize);
    if dst.len() < req_len { return .Err(.OutputBufferTooSmall); }

    var s_idx: usize = 0_usize;
    var d_idx: usize = 0_usize;
    while s_idx + 3_usize <= src.len() {
        let b0 = src[s_idx] as u32;
        let b1 = src[s_idx + 1_usize] as u32;
        let b2 = src[s_idx + 2_usize] as u32;
        dst[d_idx] = b64_idx_to_ascii_ct(b0 >> 2, url_safe);
        dst[d_idx + 1_usize] = b64_idx_to_ascii_ct(((b0 & 0x03_u32) << 4) | (b1 >> 4), url_safe);
        dst[d_idx + 2_usize] = b64_idx_to_ascii_ct(((b1 & 0x0F_u32) << 2) | (b2 >> 6), url_safe);
        dst[d_idx + 3_usize] = b64_idx_to_ascii_ct(b2 & 0x3F_u32, url_safe);
        s_idx += 3_usize;
        d_idx += 4_usize;
    }

    if rem == 1_usize {
        let b0 = src[s_idx] as u32;
        dst[d_idx] = b64_idx_to_ascii_ct(b0 >> 2, url_safe);
        dst[d_idx + 1_usize] = b64_idx_to_ascii_ct((b0 & 0x03_u32) << 4, url_safe); // Low 4 pad bits = 0!
        if padded {
            dst[d_idx + 2_usize] = b'=';
            dst[d_idx + 3_usize] = b'=';
        }
    } else if rem == 2_usize {
        let b0 = src[s_idx] as u32;
        let b1 = src[s_idx + 1_usize] as u32;
        dst[d_idx] = b64_idx_to_ascii_ct(b0 >> 2, url_safe);
        dst[d_idx + 1_usize] = b64_idx_to_ascii_ct(((b0 & 0x03_u32) << 4) | (b1 >> 4), url_safe);
        dst[d_idx + 2_usize] = b64_idx_to_ascii_ct((b1 & 0x0F_u32) << 2, url_safe); // Low 2 pad bits = 0!
        if padded {
            dst[d_idx + 3_usize] = b'=';
        }
    }
    return .Ok(unsafe { @str_from_utf8_unchecked(dst[0..req_len]) });
}

/| Constant-time `RFC 4648` Base64 decoder enforcing §3.5 canonical zero-padding bits (`TR==` / `TWF=` rejected!).
@no_alloc @no_panic
pub fn base64_decode_ct(
    encoded: str,
    dst: &mut [u8],
    variant: Base64Variant,
    strict_canonical: bool,
    /,
): usize!Base64Error {
    let raw = encoded.as_bytes();
    let n = raw.len();
    if n == 0_usize { return .Ok(0_usize); }

    let url_safe = variant is (.UrlSafe | .UrlSafeUnpadded);
    let requires_pad = variant is (.Standard | .UrlSafe);
    var pad_count: usize = 0_usize;

    if n >= 2_usize and raw[n - 1_usize] == b'=' and raw[n - 2_usize] == b'=' {
        if (n & 3_usize) != 0_usize or not requires_pad { return .Err(.InvalidLength); }
        pad_count = 2_usize;
    } else if raw[n - 1_usize] == b'=' {
        if (n & 3_usize) != 0_usize or not requires_pad { return .Err(.InvalidLength); }
        pad_count = 1_usize;
    } else {
        let mod4 = n & 3_usize;
        if mod4 == 1_usize or (mod4 != 0_usize and requires_pad) {
            return .Err(.InvalidLength);
        }
    }

    let data_len = n - pad_count;
    let rem_chars = data_len & 3_usize;
    let out_len = (data_len / 4_usize) * 3_usize
        + (if rem_chars == 2_usize => 1_usize else if rem_chars == 3_usize => 2_usize else 0_usize);
    if dst.len() < out_len { return .Err(.OutputBufferTooSmall); }

    var err_bits: u32 = 0_u32;
    var r_idx: usize = 0_usize;
    var w_idx: usize = 0_usize;

    while r_idx + 4_usize <= data_len {
        let v0 = b64_ascii_to_idx_ct(raw[r_idx], url_safe);
        let v1 = b64_ascii_to_idx_ct(raw[r_idx + 1_usize], url_safe);
        let v2 = b64_ascii_to_idx_ct(raw[r_idx + 2_usize], url_safe);
        let v3 = b64_ascii_to_idx_ct(raw[r_idx + 3_usize], url_safe);
        err_bits |= (v0 | v1 | v2 | v3) >> 6;
        dst[w_idx] = (((v0 & 0x3F_u32) << 2) | ((v1 & 0x3F_u32) >> 4)) as% u8;
        dst[w_idx + 1_usize] = (((v1 & 0x0F_u32) << 4) | ((v2 & 0x3F_u32) >> 2)) as% u8;
        dst[w_idx + 2_usize] = (((v2 & 0x03_u32) << 6) | (v3 & 0x3F_u32)) as% u8;
        r_idx += 4_usize;
        w_idx += 3_usize;
    }

    var non_canonical: u32 = 0_u32;
    if rem_chars == 2_usize {
        let v0 = b64_ascii_to_idx_ct(raw[r_idx], url_safe);
        let v1 = b64_ascii_to_idx_ct(raw[r_idx + 1_usize], url_safe);
        err_bits |= (v0 | v1) >> 6;
        non_canonical = v1 & 0x0F_u32; // RFC 4648 §3.5: low 4 unused bits before `==` MUST be 0!
        dst[w_idx] = (((v0 & 0x3F_u32) << 2) | ((v1 & 0x3F_u32) >> 4)) as% u8;
    } else if rem_chars == 3_usize {
        let v0 = b64_ascii_to_idx_ct(raw[r_idx], url_safe);
        let v1 = b64_ascii_to_idx_ct(raw[r_idx + 1_usize], url_safe);
        let v2 = b64_ascii_to_idx_ct(raw[r_idx + 2_usize], url_safe);
        err_bits |= (v0 | v1 | v2) >> 6;
        non_canonical = v2 & 0x03_u32; // RFC 4648 §3.5: low 2 unused bits before `=` MUST be 0!
        dst[w_idx] = (((v0 & 0x3F_u32) << 2) | ((v1 & 0x3F_u32) >> 4)) as% u8;
        dst[w_idx + 1_usize] = (((v1 & 0x0F_u32) << 4) | ((v2 & 0x3F_u32) >> 2)) as% u8;
    }

    if err_bits != 0_u32 { return .Err(.InvalidCharacter); }
    if strict_canonical and non_canonical != 0_u32 { return .Err(.NonCanonicalPaddingBits); }
    return .Ok(out_len);
}
```

---

## 4. Security, --sim Determinism, and Sub-10 KB wasm32 Tree-Shaking Verification Checklist

Anchoring analytical code-size budget projections to `STD-01` Profile A's `1,640 B` freestanding `wasm32` kernel baseline confirms that keeping Tier-2 `cx/path`, `cx/encoding`, `cx/uri`, and `cx/diff` strictly `PURE` (`0x0000`) – with `0 B` of `.rodata` lookup tables in `cx/encoding` and `0 B` of Tier-3 `cx/fs` syscalls mounted by `DR-30`'s `VfsSourceMap` – holds cumulative stripped `.wasm` binaries (`3,120 B` for `Path` + Cox Glob, `4,810 B` adding `encoding` + `uri`, and `7,190 B` adding Histogram/Myers `diff`) comfortably inside CoreX's `< 10,240 B` (`10 KiB`) freestanding gate.

> **Visual – Tier-2 PURE Module Isolation Keeps Freestanding Wasm32 Binaries Well Inside the 10 KiB Gate:** Modeled stripped freestanding WebAssembly (.wasm) payload sizes across four cumulative STD-09 profiles anchored to STD-01's 1,640-byte baseline kernel. Because stdlib/cx/path.cx, encoding.cx, uri.cx, and diff.cx carry EffectCapabilityMask = PURE (0x0000) with zero static lookup tables in encoding, linking all four pure STD-09 engines simultaneously totals 7,190 bytes – leaving 3,050 bytes of headroom below the 10,240-byte gate and linking zero bytes of Tier-3 cx/fs syscalls.

### 4.1 Adversarial Security and Vulnerability Mitigation Matrix

| Vulnerability Class / CVE | Attack Vector & Legacy Failure Mode | CoreX `STD-09` Defense & Mandatory Regression Test |
| :--- | :--- | :--- |
| **`CWE-22` Untrusted Subpath Escape** | `tmp_dir / "../../.ssh/authorized_keys"` or `tmp_dir / "/etc/passwd"` escapes base directory via rooted-RHS replacement. | `base.join_beneath(untrusted)` (`PURE` lexical jail returning `.None` on `/`, drive/UNC prefix, DOS device, or `..` underflow) + kernel `Dir.open_file_beneath` (`openat2` `RESOLVE_BENEATH` / `NtCreateFile`). |
| **`CVE-2022-21658` `remove_tree` Symlink Race & FIFO DoS** | Concurrent attacker swaps a subdirectory for a symlink to `/` between `lstat` and `rmdir`, or plants a FIFO hanging `open`. | `remove_tree` pins parent `dir_fd`s, opens subdirs with `O_NOFOLLOW \| O_DIRECTORY \| O_NONBLOCK` (`ELOOP`/`EMLINK`/`EFTYPE` → `unlinkat(…, 0)`), and deletes exclusively via `unlinkat` on held descriptors. |
| **Win32 Reparse Confusion (`dart#64535`)** | Treating all `FILE_ATTRIBUTE_REPARSE_POINT` dirs as junctions breaks deletion inside OneDrive (`0x9000001A`) & ProjFS (`0x9000001C`). | Checks `IsReparseTagNameSurrogate(tag)` (`(tag & 0x2000_0000) != 0`): unlinks surrogate symlinks/junctions in place, traverses non-surrogate cloud/ProjFS folders normally. |
| **Glob Exponential `ReDoS`** | `(a*)^8 b` on `a^100` stalls naive recursive/regex globs for `7.19 minutes` (`276,538x` slowdown). | Two-level Russ Cox non-backtracking automaton (`px/nx/next_px/next_nx` + `pi/ni/next_pi/next_ni`): completes `(a*)^8 b` on `a^100` in `201` bounded loop steps with `0` heap allocations. |
| **`CVE-2024-24576` (`BatBadBut`) & `CVE-2022-29804` (`ErrDot`)** | `Path.which("tool")` matches `.\tool.bat` in an untrusted CWD on Windows or invokes `cmd.exe` batch quote-breaking. | `Path.which` defaults to `allow_scripts_on_windows: false` (`.EXE`/`.COM` only) and `allow_cwd_in_path: false` (never probes implicit Win32 CWD or `.`/`""` `PATH` slots), plus `S_ISREG && (mode & 0o111) != 0` for POSIX `uid == 0`. |
| **`CVE-2024-4030` vs. Win32 Sandbox `0o700` Hang** | Un-ACL'd shared `C:\Temp` leaks files, while `OWNER RIGHTS (S-1-3-4)` breaks OpenSSH & Windows AppContainer sandboxes (`WinError 5` + `2^31` retry hang). | `TempDir` caps retries at `64`, uses `0o700` on POSIX, inherits parent DACL inside per-user `%LOCALAPPDATA%\Temp`, and uses actual token User + Restricting SIDs (never `S-1-3-4`) on shared roots. |
| **`CVE-2025-0938` URI Host Spoofing & `file://` Smuggling** | Unmatched `[` / `]` in domain hosts bypass allowlists; `%00`, `%2F`, or `%5C` smuggle NULs or fake separators through `file://` URIs. | `Uri.parse` enforces strict RFC 3986 §3.2.2 IPv6 brackets and rejects control bytes; `Path.from_file_uri` rejects `%00`, `%2F`, `%5C`, queries/fragments, and non-local POSIX authorities. |
| **`RFC 4648` §3.5 Base64 Malleability & Cache Timing** | Table-based Base64 leaks secret key bits via L1 cache lines and accepts 16 malleable variants (`TQ==`..`Tf==`) for `'M'`. | `cx/encoding` uses `libsodium`-grade branchless constant-time ALU masks (`0 B` LUTs) and rejects non-zero trailing pad bits (`strict_canonical: true`). |

---

### 4.2 --sim Determinism, DR-17 Capability Boundaries, and Phase 11.4f Gate Checklist

1.  **Zero-Token & Sealed Seam Gate (`drift_guard_test`):** Assert `@typeInfo(TokenKind).@"enum".fields.len == 123` (`5` spare bits `123..127` in `TokenSet128`), verify rvalue `Path("a") / "b" / "c"` folds in place via `PathBuf.join_owned`, verify named `let base = PathBuf.from("a"); base / "b"` preserves `base` unconsumed, and confirm `"a" / "b"` (`str / str`) emits `E0405` suggesting `Path("a") / "b"`.
2.  **Cross-OS Path, Glob & Codec Conformance Gate (`4-Tier --diff-backends`):** Execute all 17 Windows/POSIX `/` join cases (including `C:\foo / C:bar → C:\foo\bar` and `\\?\` dot folding), dotfile/multi-dot dissection, `10,000`-star adversarial Cox glob inputs (`< 1 ms`), 1,000 random/adversarial Histogram + linear-space Myers DP-LCS trials, `RFC 4648` §3.5 `TR==`/`TWF=` Base64 rejection, and VS Code `file:///c%3A/…` + UNC URI round-trips across `Pre-Opt MirVm`, `Post-Opt MirVm`, `--ofmt=c`, and `LLVM`.
3.  **Hermetic `--sim` Determinism & Zero-Host-Path Test Gate:** Run `corex test --sim --seed=0x5EED_CAFE stdlib/cx/` verifying that `Path.{cwd,home,cache_dir,temp_dir,which}`, `TempDir`, `TempFile`, `walk`, and `remove_tree` route 100% through `SimReactor` (`SimVfs` `/sim/home`, `/sim/tmp`, `Context.rng`-shuffled dirent orders, and virtual `SimEnv` `PATH`/`PATHEXT`) with **zero reads or writes to real host machine paths** and compile-fail `E0304` enforcement on un-cleaned `@linear TempDir` / `TempFile` handles.
4.  **Freestanding `< 10 KB` `wasm32` Tree-Shaking & `DR-17` `PURE` Gate:** Compile Profiles P1–P4 for `--target=wasm32-unknown-freestanding`, verifying via `corex check --caps`, `wasm-objdump -h`, and `llvm-nm` that `cx/path`, `cx/diff`, `cx/encoding`, and `cx/uri` infer `EffectCapabilityMask == 0x0000 (PURE)`, emit **zero** pre-`main` initializers, link **zero** symbols from `stdlib/cx/fs.cx`, and stay strictly `< 10,240 bytes` prior to opening `Phase 12.1a`.
